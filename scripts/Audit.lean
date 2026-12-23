import Lean
import Leanquill
import LeanquillSqlite

open Lean

run_cmd do
  let header := (← getEnv).header
  let mut coreCount : Nat := 0
  let mut sqliteCount : Nat := 0
  for modName in header.moduleNames, data in header.moduleData do
    let isCore := (`Leanquill).isPrefixOf modName
    let isSqlite := (`LeanquillSqlite).isPrefixOf modName
    unless isCore || isSqlite do continue
    for name in data.constNames do
      if isCore then coreCount := coreCount + 1 else sqliteCount := sqliteCount + 1
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} in {modName} depends on unexpected axiom {ax}"
  if coreCount == 0 then throwError "No Leanquill declarations found"
  if sqliteCount == 0 then throwError "No LeanquillSqlite declarations found"
  logInfo m!"Audited {coreCount} Leanquill declarations and {sqliteCount} LeanquillSqlite declarations"
