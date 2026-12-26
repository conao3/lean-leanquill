import Lake
open Lake DSL System

package leanquill_postgres

require leanquill from ".."

private def pgConfig (flag : String) : IO String := do
  return (← IO.Process.run { cmd := "pg_config", args := #[flag] }).trimAscii.toString

target driver.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "driver.c")
  buildO (pkg.buildDir / "driver.o") src
    #["-I", (← getLeanIncludeDir).toString, "-I", ← pgConfig "--includedir"]
    (traceArgs := #["-fPIC", "-Wall", "-Werror"]) (extraDepTrace := getLeanTrace)

target libpq : Dynlib := do
  let path := FilePath.mk (← pgConfig "--libdir") / nameToSharedLib "pq"
  return Job.pure { path, name := "pq" }

@[default_target]
lean_lib LeanquillPostgres where
  needs := #[driver.o]
  moreLinkObjs := #[driver.o]
  moreLinkLibs := #[libpq]

@[test_driver]
lean_exe postgres_test where
  root := `PostgresTest
