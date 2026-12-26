# CI execution time

One measured opportunity in .github/workflows/ci.yml. Local wall times
exclude runner queueing. They are estimates for a similar warm workspace,
not hosted-runner measurements.

## Skip the repeated core build during make check

The serial make check path runs keel, whose build prerequisite already
runs lake build --wfail Leanquill LeanquillSqlite leanquill-demo leanquill_test.
Then scripts/check_postgres.sh line 14 calls lake build --wfail Leanquill
before running the emitter. Keep this setup for standalone script calls.
Let the Make target depend on build and pass a flag to skip only the second
Lake invocation when the prerequisite succeeded.

Seven warm invocations of that exact command in this VM took 1.695503172,
1.016718606, 0.823863090, 0.976011844, 1.197149801, 0.817691276 and
0.887529366 seconds (Python perf_counter_ns, captured output, all exit 0).
The estimated saving is **0.976 seconds per check** at the median. This
removes Lake startup and dependency checks. No compile time is counted.

## Other checks

- PR supersession already cancels old runs. The job has a 60-minute timeout.
  No single-job build flag is present.
- No explicit Nix store or Lake cache restore is configured. No cold versus
  restored CI measurements were available, so no savings are credited.
- The offline nix build repeats compilation and tests in a separate
  derivation (flake.nix lines 61-65). It verifies offline packaging.
  Keep that coverage. No time is credited for removing it.
- No workflow actions changed. The proposed Make and shell adjustment
  would leave actions.lock unchanged.
