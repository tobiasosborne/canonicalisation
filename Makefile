# The historical project in archive/ has no role in this build.
export PATH := $(PATH):$(HOME)/.elan/bin:$(HOME)/.cargo/bin
export CARGO_TARGET_DIR := $(abspath $(or $(CARGO_TARGET_DIR),target))
PRODUCER := $(CARGO_TARGET_DIR)/debug/canon
COSET_PRODUCER := $(CARGO_TARGET_DIR)/debug/canon-coset
BLOCK_PRODUCER := $(CARGO_TARGET_DIR)/debug/canon-blocks
PAIRED_PRODUCER := $(CARGO_TARGET_DIR)/debug/canon-paired
CHECKER := lean/.lake/build/bin/canon-check
REFERENCE := lean/.lake/build/bin/canon-reference
BLOCK_REFERENCE := lean/.lake/build/bin/canon-block-reference
GLUING_CHECKER := lean/.lake/build/bin/canon-gluing-check
POWER_CHECKER := lean/.lake/build/bin/canon-power-check
TENSOR_CHECKER := lean/.lake/build/bin/canon-tensor-check
VECTOR_CHECKER := lean/.lake/build/bin/canon-vector-check
TENSOR_PRODUCER := $(CARGO_TARGET_DIR)/debug/canon-tensor
VECTOR_PRODUCER := $(CARGO_TARGET_DIR)/debug/canon-vector

.PHONY: check build rust lean rust-test audit replay roundtrip coset-check block-check paired-check power-check tensor-check vector-check components-check sparse-check linear-check invar-check lines-check open-check network-check fusion-check pointed-check defect-check qed-check primitive-check quartic-check atlas-check tables-check frontier-check qed-full-check invar-full-check deep-check demo book

check: rust-test audit roundtrip coset-check block-check paired-check power-check tensor-check vector-check components-check sparse-check linear-check invar-check lines-check open-check network-check fusion-check pointed-check defect-check qed-check primitive-check quartic-check

build: rust lean

book:
	python3 tools/book.py

rust:
	cargo build --locked --bins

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

.PHONY: answer-check
check: answer-check
answer-check:
	cargo build --locked --example answer
	cd lean && lake build Canon.AnswerExamples canon-answer-check
	python3 tests/answer_replay.py "$(CARGO_TARGET_DIR)/debug/examples/answer" lean/.lake/build/bin/canon-answer-check

block-check: build
	python3 tests/block_replay.py "$(BLOCK_PRODUCER)" "$(BLOCK_REFERENCE)"

paired-check: build
	python3 tests/paired_replay.py "$(PAIRED_PRODUCER)" "$(CHECKER)"

fusion-check:
	@mkdir -p "$(CARGO_TARGET_DIR)/demo"
	cargo run --quiet --locked --example fusion -- --tables > "$(CARGO_TARGET_DIR)/demo/fusion.tables"
	python3 tests/fusion_oracle.py < "$(CARGO_TARGET_DIR)/demo/fusion.tables"
	cargo run --quiet --locked --example fibonacci -- --tables > "$(CARGO_TARGET_DIR)/demo/fibonacci.tables"
	python3 tests/fibonacci_oracle.py < "$(CARGO_TARGET_DIR)/demo/fibonacci.tables"

pointed-check: lean
	python3 tests/pointed_replay.py

defect-check: lean
	cargo build --locked --example defect
	python3 tests/defect_oracle.py "$(CARGO_TARGET_DIR)/debug/examples/defect"
	python3 tests/defect_replay.py --producer "$(CARGO_TARGET_DIR)/debug/examples/defect" $(if $(filter 1,$(MILLION)),--million)

sparse-check: build
	python3 tests/sparse_replay.py "$(CARGO_TARGET_DIR)/debug/canon-sparse" lean/.lake/build/bin/canon-sparse-check
	python3 tests/sparse_coverage.py "$(CARGO_TARGET_DIR)/debug/canon-sparse-cover" lean/.lake/build/bin/canon-sparse-cover-check
	python3 tests/sparse_tensor_written.py "$(CARGO_TARGET_DIR)/debug/canon-sparse-cover" lean/.lake/build/bin/canon-sparse-cover-check

.PHONY: flag-check
check: flag-check
flag-check:
	cargo build --locked --example glued --bin canon-sparse-cover
	cd lean && lake build canon-flag-check canon-sparse-cover-check canon-glued-check
	python3 tests/flag_replay.py "$(CARGO_TARGET_DIR)/debug/examples/glued" \
		"$(CARGO_TARGET_DIR)/debug/canon-sparse-cover" lean/.lake/build/bin/canon-flag-check \
		lean/.lake/build/bin/canon-sparse-cover-check lean/.lake/build/bin/canon-glued-check

linear-check: build
	python3 tests/linear_replay.py "$(CARGO_TARGET_DIR)/debug/canon-linear" lean/.lake/build/bin/canon-linear-check
	python3 tests/linear_oracle.py "$(CARGO_TARGET_DIR)/debug/canon-linear"

invar-check: build
	cargo build --locked --example invar_replay
	python3 tests/invar_replay.py "$(CARGO_TARGET_DIR)/debug/examples/invar_replay" lean/.lake/build/bin/canon-invar-check

invar-full-check: lean
	cargo build --release --locked --example invar_replay --bin canon-linear
	python3 tests/invar_replay.py "$(CARGO_TARGET_DIR)/release/examples/invar_replay" lean/.lake/build/bin/canon-invar-check --full

lines-check: build
	cargo build --locked --example coefficients
	python3 tests/line_replay.py "$(CARGO_TARGET_DIR)/debug/canon-lines" lean/.lake/build/bin/canon-lines-check \
		"$(CARGO_TARGET_DIR)/debug/examples/coefficients"

qed-check: lean
	cargo build --locked --example qed --example qed_counts --example qed_chords
	cd lean && lake build canon-qed-chords-check
	python3 tests/qed_replay.py "$(CARGO_TARGET_DIR)/debug/examples/qed" lean/.lake/build/bin/canon-qed-check
	python3 tests/qed_chord_oracle.py "$(CARGO_TARGET_DIR)/debug/examples/qed" \
		--direct "$(CARGO_TARGET_DIR)/debug/examples/qed_chords" --checker lean/.lake/build/bin/canon-qed-chords-check
	python3 tests/qed_series.py "$(CARGO_TARGET_DIR)/debug/examples/qed_counts"

# Replay every four-loop diagram for electron-positron annihilation into two photons.
qed-full-check:
	cargo build --locked --release --example qed --example qed_chords
	cd lean && lake build canon-qed-check canon-qed-chords-check
	python3 tests/qed_replay.py "$(CARGO_TARGET_DIR)/release/examples/qed" lean/.lake/build/bin/canon-qed-check --coverage
	python3 tests/qed_chord_oracle.py "$(CARGO_TARGET_DIR)/release/examples/qed" \
		--direct "$(CARGO_TARGET_DIR)/release/examples/qed_chords" --checker lean/.lake/build/bin/canon-qed-chords-check --full

primitive-check: lean
	cargo build --locked --example primitive
	python3 tests/primitive_replay.py "$(CARGO_TARGET_DIR)/debug/examples/primitive" lean/.lake/build/bin/canon-primitive-check

.PHONY: glued-check
check: glued-check
glued-check:
	cargo build --locked --example glued --example quartic
	cd lean && lake build canon-glued-check
	python3 tests/glued_replay.py "$(CARGO_TARGET_DIR)/debug/examples/glued" \
		"$(CARGO_TARGET_DIR)/debug/examples/quartic" lean/.lake/build/bin/canon-glued-check

quartic-check:
	cargo build --locked --example quartic_counts --example glued --example quartic
	python3 tests/quartic_counts.py "$(CARGO_TARGET_DIR)/debug/examples/quartic_counts"
	python3 tests/glued_reference.py --glued "$(CARGO_TARGET_DIR)/debug/examples/glued" \
		--quartic "$(CARGO_TARGET_DIR)/debug/examples/quartic"

tables-check:
	cargo build --locked --release --example quartic_counts
	python3 tools/quartic_tables.py "$(CARGO_TARGET_DIR)/release/examples/quartic_counts" \
		--proof "$(CARGO_TARGET_DIR)/QuarticTables.lean"
	cd lean && lake build Canon.Connected && lake env lean "$(CARGO_TARGET_DIR)/QuarticTables.lean"

# Optional larger independent checks. The residue oracle uses NumPy.
deep-check: MILLION = 1
deep-check: check atlas-check tables-check frontier-check qed-full-check invar-full-check
	python3 tests/quartic_check.py lean/.lake/build/bin/quartic-check \
		"$(CARGO_TARGET_DIR)/release/examples/quartic" --degree "$(ATLAS_DEGREE)"
	python3 tests/quartic_residues.py "$(CARGO_TARGET_DIR)/release/examples/quartic_counts" --degree 100

# No network access or external graph program is required for these cases.
frontier-check:
	cargo build --locked --release --bin canon-tensor --bin canon-sparse
	python3 tests/frontier_replay.py "$(CARGO_TARGET_DIR)/release/canon-tensor"
	python3 tests/sparse_reference.py "$(CARGO_TARGET_DIR)/release/canon-sparse"

# Compare the two bases with independent coverage and mass checks on the same rows.
ATLAS_DEGREE ?= 7
atlas-check:
	cargo build --locked --release --example quartic --example quartic_index
	cd lean && lake build quartic-basis quartic-check quartic-compact quartic-ordinary quartic-index
	python3 tests/quartic_basis.py "$(CARGO_TARGET_DIR)/release/examples/quartic" \
		lean/.lake/build/bin/quartic-basis lean/.lake/build/bin/quartic-check "$(ATLAS_DEGREE)"
	python3 tests/quartic_compact.py lean/.lake/build/bin/quartic-compact \
		"$(CARGO_TARGET_DIR)/release/examples/quartic" --degree "$(ATLAS_DEGREE)"
	python3 tests/quartic_ordinary.py lean/.lake/build/bin/quartic-ordinary \
		"$(CARGO_TARGET_DIR)/release/examples/quartic" --degree "$(ATLAS_DEGREE)"
	python3 tests/quartic_index.py "$(CARGO_TARGET_DIR)/release/examples/quartic_index" \
		"$(CARGO_TARGET_DIR)/release/examples/quartic" lean/.lake/build/bin/quartic-index "$(ATLAS_DEGREE)"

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
	@"$(PAIRED_PRODUCER)" examples/square.wiring > "$(CARGO_TARGET_DIR)/demo/square.paired"
	@"$(CHECKER)" examples/square.wiring "$(CARGO_TARGET_DIR)/demo/square.paired"
	@$(MAKE) --no-print-directory network-check
	@cargo run --quiet --locked --example network
	@cargo run --quiet --locked --example paired
	@cargo run --quiet --locked --example glued
