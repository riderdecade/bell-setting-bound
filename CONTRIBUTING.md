# Contributing

## Useful tasks

1. Review [`QuantumBellModel.lean`](BellSettingBound/QuantumBellModel.lean),
   [`Results.lean`](BellSettingBound/Results.lean) and
   [docs/problem.md](docs/problem.md) against the source question
   (arXiv:2611.37893, Sections 2.2 and 11) and the Left to Solve entry.
2. Check the mathematical proof in [`paper/paper.pdf`](paper/paper.pdf) independently.
3. Report whether `scripts/verify.sh` works on your system.
4. Extend the construction, for example to other quantum models.

## Rules

- No `sorry`, no new axioms, no `native_decide`.
- Run `scripts/verify.sh` before proposing a change.
- A change in `QuantumBellModel.lean` or `Results.lean` changes what is
  claimed. Propose it separately and explain why.
- Keep claims in the documentation to what lean checks. Mark written but
  unformalized arguments as such.

Contributions are accepted under the Apache License 2.0, as in [LICENSE](LICENSE).
