# CI execution time

One measured opportunity in .github/workflows/ci.yml. Local wall times
exclude runner queueing. They are estimates for a similar warm workspace,
with no hosted-runner measurements available.

## Skip the repeated core build during make check

The serial make check path runs keel, whose build prerequisite already
runs lake build --wfail Leanquill LeanquillSqlite leanquill-demo leanquill_test.
Then scripts/check_postgres.sh line 14 calls lake build --wfail Leanquill
before running the emitter. Keep this setup for standalone script calls.
Let the Make target depend on build and pass a flag to skip only the second
Lake invocation when the prerequisite succeeded.

Seven warm invocations of that exact command in this VM took 0.484923289,
0.446927332, 0.488090174, 0.464108645, 0.453107900, 0.430831075 and
0.548420758 seconds (Python perf_counter_ns, captured output, all exit 0).
The estimated saving is **0.464 seconds per check** at the median. This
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
