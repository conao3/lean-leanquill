# Stage 1 audit at 6253abac47c1a21c889e449570a9be9a8633dee0

Ten native runs passed all 15 groups each. The median was 378 ms. See
baseline.json for individual times and coverage. The API snapshot covers
the core, SQLite and optional PostgreSQL modules. Live PostgreSQL and Nix
checks were outside this native test measurement.

## Findings for independent verification

The following SQLite observations came from a separate native Lean probe
linked with the test executable's Lake objects and bundled SQLite. Exact
fixtures, source locations and verification steps are in audit.json.

- **F1, high.** Moving a foreign key from a to b shifted the offending row
  from 1 to 2. The migration accepted the new orphan because the count
  stayed at one. Check this first because the transaction commits.
- **F2, medium.** Reordering two columns dropped a connection-local trigger
  on the main table. The number of matching TEMP triggers fell from 1 to 0.
- **F4, medium.** Migration returned an empty plan for a non-STRICT table
  that verification rejected. Clarify whether such input should be refused.
- **F3, medium, static test review.** The rollback check accepts an earlier
  insert failure. Keep the test and require evidence of the intended write
  and exception. The suggested negative control has not been run.

## Review scope

Reviewed compiler and rendering paths, SQLite execution and migrations,
PostgreSQL driver and test code, TestMain and the shell checks. A private
declaration reference scan and manual review yielded no substantiated
dead-code removal. Repeated migration calls check idempotence and repeated
cache queries check recency. Neither warrants deletion. No unnecessary
sleep was found in the Lean or shell tests. No victim sleep was flagged.

See ci-wins.md for execution costs and 10wh.md for paired renderer timings.
All recommendations await independent review. No production or test edits.
