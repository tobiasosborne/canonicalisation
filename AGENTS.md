# Getting oriented

The long-term goal is a compiler for mathematical physics. The central
question is how much work symmetry lets us avoid while preserving the
observable and giving a proof a caller can check.

- [README](README.md) shows what runs today. [Vision](docs/vision.md)
  explains the five research programmes and how they fit together.
- [Handoff](docs/handoff.md) gives the current status, the agreed
  sequence of work and the next discussion. The
  [algorithm roadmap](docs/plan.md) describes the underlying methods.
- [Analytic QED](research/qed/README.md) is research with its own checks
  (`bash research/qed/check.sh --quick`). The library must never depend
  on it.
- [Contributing](CONTRIBUTING.md) explains the proof and measurement
  standards. The [proof index](docs/proofs/README.md) states what Lean
  covers and which assumptions remain.
