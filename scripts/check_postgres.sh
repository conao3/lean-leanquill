#!/usr/bin/env bash
# Run compiled PostgreSQL statements against a temporary server and compare the actual output.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
cleanup() {
  if [ -f "$work/data/postmaster.pid" ]; then
    pg_ctl -D "$work/data" -m immediate stop >/dev/null 2>&1 || true
  fi
  rm -rf "$work"
}
trap cleanup EXIT

lake build --wfail Leanquill
lake env lean -DwarningAsError=true --run scripts/EmitPostgres.lean "$work/check.sql" "$work/expected.txt"

export LC_ALL=C
initdb -D "$work/data" -U leanquill --auth=trust --encoding=UTF8 --no-locale --no-sync >"$work/initdb.log" 2>&1 || {
  cat "$work/initdb.log" >&2
  exit 1
}
mkdir "$work/socket"
pg_ctl -D "$work/data" -l "$work/server.log" -w -t 60 \
  -o "-c listen_addresses='' -c port=5432 -c unix_socket_directories='$work/socket' -c fsync=off" start >/dev/null || {
  cat "$work/server.log" >&2
  exit 1
}

if ! env -u PGOPTIONS -u PGSERVICE PGCLIENTENCODING=UTF8 \
  psql -X -h "$work/socket" -p 5432 -U leanquill -d postgres -A -t -P 'null=<NULL>' \
  -v ON_ERROR_STOP=1 -f "$work/check.sql" >"$work/actual.txt" 2>"$work/stderr.txt"; then
  cat "$work/actual.txt" "$work/stderr.txt" >&2
  exit 1
fi
if ! diff -u "$work/expected.txt" "$work/actual.txt"; then
  cat "$work/stderr.txt" >&2
  exit 1
fi
env -u PGOPTIONS -u PGSERVICE DATABASE_URL="host=$work/socket port=5432 user=leanquill dbname=postgres" lake -d postgres test
echo "PostgreSQL $(cat "$work/data/PG_VERSION"): $(grep -c '^-- ' "$work/expected.txt") checks passed."
