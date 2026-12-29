# The historical project in archive/ has no role in this build.
export PATH := $(PATH):$(HOME)/.elan/bin:$(HOME)/.cargo/bin
export CARGO_TARGET_DIR := $(abspath $(or $(CARGO_TARGET_DIR),target))
PRODUCER := $(CARGO_TARGET_DIR)/debug/canon
COSET_PRODUCER := $(CARGO_TARGET_DIR)/debug/canon-coset
BLOCK_PRODUCER := $(CARGO_TARGET_DIR)/debug/canon-blocks
CHECKER := lean/.lake/build/bin/canon-check
REFERENCE := lean/.lake/build/bin/canon-reference
BLOCK_REFERENCE := lean/.lake/build/bin/canon-block-reference
GLUING_CHECKER := lean/.lake/build/bin/canon-gluing-check
POWER_CHECKER := lean/.lake/build/bin/canon-power-check
TENSOR_CHECKER := lean/.lake/build/bin/canon-tensor-check
VECTOR_CHECKER := lean/.lake/build/bin/canon-vector-check
TENSOR_PRODUCER := $(CARGO_TARGET_DIR)/debug/canon-tensor
VECTOR_PRODUCER := $(CARGO_TARGET_DIR)/debug/canon-vector

.PHONY: check build rust lean rust-test audit replay roundtrip coset-check block-check open-check power-check tensor-check vector-check components-check network-check demo book

check: rust-test audit roundtrip coset-check block-check open-check power-check tensor-check vector-check components-check network-check

build: rust lean

book:
	python3 tools/book.py

rust:
	cargo build --locked --bin canon --bin canon-coset --bin canon-blocks --bin canon-tensor --bin canon-vector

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

coset-check: build
	python3 tests/coset_replay.py "$(COSET_PRODUCER)" "$(CHECKER)"

block-check: build
	python3 tests/block_replay.py "$(BLOCK_PRODUCER)" "$(BLOCK_REFERENCE)"

open-check: build
	cargo build --locked --example gluing
	python3 tests/open_replay.py "$(CARGO_TARGET_DIR)/debug/examples/gluing" "$(COSET_PRODUCER)" "$(CHECKER)" "$(GLUING_CHECKER)"

power-check: build
	cargo build --locked --example power
	python3 tests/power_replay.py "$(CARGO_TARGET_DIR)/debug/examples/power" "$(POWER_CHECKER)"

tensor-check: build
	python3 tests/tensor_replay.py "$(COSET_PRODUCER)" "$(TENSOR_CHECKER)" "$(TENSOR_PRODUCER)"

vector-check: build
	python3 tests/vector_replay.py "$(VECTOR_PRODUCER)" "$(VECTOR_CHECKER)" "$(TENSOR_PRODUCER)" "$(TENSOR_CHECKER)"

components-check: build
	cargo build --locked --example components
	python3 tests/components_replay.py "$(CARGO_TARGET_DIR)/debug/examples/components" "$(CHECKER)"
	python3 tests/component_check.py "$(CARGO_TARGET_DIR)/debug/examples/components" "lean/.lake/build/bin/canon-components-check"

network-check: build
	@mkdir -p "$(CARGO_TARGET_DIR)/demo"
	@set -e; base="$(CARGO_TARGET_DIR)/demo/network"; \
		cargo run --quiet --locked --example network -- --action > "$$base.action"; \
		"$(PRODUCER)" "$$base.action" 192 > "$$base.orbit"; \
		result=$$("$(CHECKER)" "$$base.action" "$$base.orbit"); \
		printf '%-17s %s\n' 'network' "$$result"; \
		test "$$result" = 'verified + [4, 5, 6, 8, 0, 1, 2, 9] (192 signed states)'; \
		"$(COSET_PRODUCER)" "$$base.action" 10000 > "$$base.coset"; \
		result=$$("$(CHECKER)" "$$base.action" "$$base.coset"); \
		printf '%-17s %s\n' 'network cosets' "$$result"; \
		test "$$result" = 'verified + [4, 5, 6, 8, 0, 1, 2, 9] (group 1152, stabiliser 6, 192 unsigned states)'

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
