# The historical project in archive/ has no role in this build.
export PATH := $(PATH):$(HOME)/.elan/bin:$(HOME)/.cargo/bin
export CARGO_TARGET_DIR := $(abspath $(or $(CARGO_TARGET_DIR),target))
PRODUCER := $(CARGO_TARGET_DIR)/debug/canon
CHECKER := lean/.lake/build/bin/canon-check
REFERENCE := lean/.lake/build/bin/canon-reference

.PHONY: check build rust lean rust-test audit replay roundtrip network-check demo book

check: rust-test audit roundtrip network-check

build: rust lean

book:
	python3 tools/book.py

rust:
	cargo build --locked --bin canon

lean:
	cd lean && lake build

rust-test:
	cargo fmt --all -- --check
	cargo clippy --locked --all-targets -- -D warnings
	cargo test --locked
	RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps

audit: lean
	cd lean && lake env lean Audit.lean
	cd lean && lake env leanchecker Canon

# Rebuild the kernel environment from scratch, including the Lean standard library.
replay: lean
	cd lean && lake env leanchecker --fresh Canon

roundtrip: build
	python3 tests/roundtrip.py "$(PRODUCER)" "$(CHECKER)"
	python3 tests/roundtrip.py "$(REFERENCE)" "$(CHECKER)"

network-check: build
	@mkdir -p "$(CARGO_TARGET_DIR)/demo"
	@set -e; base="$(CARGO_TARGET_DIR)/demo/network"; \
		cargo run --quiet --locked --example network -- --action > "$$base.action"; \
		"$(PRODUCER)" "$$base.action" 192 > "$$base.orbit"; \
		result=$$("$(CHECKER)" "$$base.action" "$$base.orbit"); \
		printf '%-17s %s\n' 'network' "$$result"; \
		test "$$result" = 'verified + [4, 5, 6, 8, 0, 1, 2, 9] (192 signed states)'

demo: build
	@mkdir -p "$(CARGO_TARGET_DIR)/demo"
	@set -e; for name in sunset antisymmetric negative; do \
		input="examples/$$name.action"; \
		proof="$(CARGO_TARGET_DIR)/demo/$$name.orbit"; \
		"$(PRODUCER)" "$$input" 12 > "$$proof"; \
		printf '%-17s ' "$$name"; \
		"$(CHECKER)" "$$input" "$$proof"; \
	done
	@$(MAKE) --no-print-directory network-check
	@cargo run --quiet --locked --example network
	@cargo run --quiet --locked --example paired
