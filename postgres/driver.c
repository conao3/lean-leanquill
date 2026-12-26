#include <lean/lean.h>
#include <libpq-fe.h>
#include <pthread.h>
#include <stdlib.h>

static lean_external_class *connection;

static void finish(void *data) { PQfinish(data); }
static void visit(void *data, b_lean_obj_arg fn) {}

static pthread_once_t registered = PTHREAD_ONCE_INIT;
static void register_connection(void) {
  connection = lean_register_external_class(finish, visit);
}

static lean_obj_res failure(const char *message) {
  return lean_io_result_mk_error(
      lean_mk_io_user_error(lean_mk_string(message)));
}

lean_obj_res lq_pg_open(b_lean_obj_arg url) {
  pthread_once(&registered, register_connection);
  PGconn *db = PQconnectdb(lean_string_cstr(url));
  if (!db)
    return failure("PostgreSQL connection allocation failed");
  if (PQstatus(db) != CONNECTION_OK || PQsetClientEncoding(db, "UTF8") != 0) {
    PQfinish(db);
    // Connection errors can contain parts of the connection string.
    return failure("PostgreSQL connection or UTF-8 setup failed");
  }
  return lean_io_result_mk_ok(lean_alloc_external(connection, db));
}

static lean_obj_res wrap(unsigned tag, lean_obj_arg value) {
  lean_object *obj = lean_alloc_ctor(tag, 1, 0);
  lean_ctor_set(obj, 0, value);
  return obj;
}

static lean_obj_res pair(lean_obj_arg a, lean_obj_arg b) {
  lean_object *obj = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(obj, 0, a);
  lean_ctor_set(obj, 1, b);
  return obj;
}

// Array (Nat × Option String) with the type OID retained for NULLs.
lean_obj_res lq_pg_run(b_lean_obj_arg conn, b_lean_obj_arg sql,
                       b_lean_obj_arg params) {
  PGconn *db = lean_get_external_data(conn);
  size_t n = lean_array_size(params);
  if (n > 65535)
    return failure("PostgreSQL parameter limit exceeded");
  const char **values = calloc(n, sizeof(*values));
  Oid *types = calloc(n, sizeof(*types));
  if (n && (!values || !types)) {
    free(values);
    free(types);
    return failure("PostgreSQL parameter allocation failed");
  }
  for (size_t i = 0; i < n; ++i) {
    lean_object *p = lean_array_uget(params, i);
    types[i] = lean_unbox(lean_ctor_get(p, 0));
    lean_object *v = lean_ctor_get(p, 1);
    if (!lean_is_scalar(v))
      values[i] = lean_string_cstr(lean_ctor_get(v, 0));
  }
  PGresult *res = PQexecParams(db, lean_string_cstr(sql), (int)n, types, values,
                               NULL, NULL, 0);
  free(values);
  free(types);
  if (!res)
    return failure("PostgreSQL execution failed");

  lean_object *result;
  ExecStatusType status = PQresultStatus(res);
  if (status == PGRES_COMMAND_OK || status == PGRES_TUPLES_OK) {
    int count = PQntuples(res), width = PQnfields(res);
    lean_object *rows = lean_alloc_array(0, count);
    for (int i = 0; i < count; ++i) {
      lean_object *row = lean_alloc_array(0, width);
      for (int j = 0; j < width; ++j) {
        lean_object *cell =
            PQgetisnull(res, i, j)
                ? lean_box(0)
                : wrap(1, lean_mk_string(PQgetvalue(res, i, j)));
        row = lean_array_push(row, cell);
      }
      rows = lean_array_push(rows, row);
    }
    result = wrap(1, pair(lean_mk_string(PQcmdStatus(res)), rows));
  } else {
    const char *state = PQresultErrorField(res, PG_DIAG_SQLSTATE);
    result = wrap(0, pair(lean_mk_string(state ? state : ""),
                          lean_mk_string(PQresultErrorMessage(res))));
  }
  PQclear(res);
  return lean_io_result_mk_ok(result);
}
