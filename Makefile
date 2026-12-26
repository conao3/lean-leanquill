.PHONY: check
check: check-stack check-toolchain check-imports format-check keel test check-postgres
	lake env lean -DwarningAsError=true scripts/Audit.lean
	bash scripts/check_readme.sh

.PHONY: check-postgres
check-postgres:
	bash scripts/check_postgres.sh

.PHONY: build
build:
	lake build --wfail Leanquill LeanquillSqlite leanquill-demo leanquill_test

.PHONY: test
test:
	lake test

.PHONY: format-check
format-check:
	treefmt --ci

.PHONY: keel
keel: build
	leankeel --output text source check-source --config leankeel.toml --paths Leanquill.lean Leanquill LeanquillSqlite.lean LeanquillSqlite Main.lean TestMain.lean

.PHONY: audit
audit:
	lake -d audit build --wfail

.PHONY: check-imports
check-imports:
	lake -J query +Leanquill:transImports | jq -e 'all(.[]; (startswith("SQLite") | not) and (startswith("Lean.") | not) and . != "Lean")' >/dev/null
	lake -J query +LeanquillSqlite:transImports | jq -e 'all(.[]; (startswith("Lean.") | not) and . != "Lean")' >/dev/null

.PHONY: check-toolchain
check-toolchain:
	expected="$$(sed 's|^leanprover/lean4:v||' lean-toolchain)" && \
		actual="$$(lean --version | sed -n 's/^Lean (version \([^,)]*\).*/\1/p' | head -n 1)" && \
		test "$$actual" = "$$expected"

.PHONY: check-stack
check-stack:
	git ls-files --error-unmatch AGENTS.md README.md LICENSE flake.nix flake.lock \
		lakefile.toml lake-manifest.json lean-toolchain leankeel.toml lefthook.yml \
		audit/lakefile.toml audit/lake-manifest.json audit/lean-toolchain \
		docs/assets/banner.png scripts/Audit.lean scripts/check_readme.sh \
		scripts/check_postgres.sh scripts/EmitPostgres.lean \
		.github/workflows/ci.yml .github/workflows/actions.lock >/dev/null
	cmp lean-toolchain audit/lean-toolchain
	cmp lean-toolchain postgres/lean-toolchain
