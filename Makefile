# LeanSymbolEmergence: build and verification harness.
# LAKE may be overridden, e.g. to run the build under a resource limit.
LAKE ?= lake

.PHONY: build verify audit audit-regen

# Build the library, the examples and the axiom audit.
build:
	$(LAKE) build

# The axiom audit: Axioms.lean records `#print axioms` for every ledger theorem and
# fails the build if anything changes; check_ledger.py checks the recorded axioms are
# the three standard ones and that ledger and audit list the same theorems.
audit: build
	python3 scripts/check_ledger.py

# Everything: build (library, non-vacuity examples, exact rational checks,
# counterexamples, axiom audit), then the source and ledger checks.
verify: audit
	@echo "verify: ok"

# Regenerate Axioms.lean after changing the ledger.
audit-regen:
	$(LAKE) build LeanSymbolEmergence
	python3 scripts/gen_axioms.py
