# The problem and the conventions fixed here

## Source

Emmanuel Zambrini Cruzeiro and Nicolas Gisin, *How many settings can a tight
Bell inequality require?*, arXiv:2611.37893v1 (27 November 2026)
(<https://arxiv.org/abs/2611.37893>). For Alice with `X` settings and `A`
outcomes, and `K = A^X − X(A − 1)`, they prove:

1. every facet of the local polytope in any scenario with Bob's number of
   settings arbitrary is an input lifting of a facet involving at most `K` Bob
   settings;
2. in the scenario with exactly `K` Bob settings there is a facet in which every
   Bob setting is indispensable;
3. a nonsignalling behavior is local if and only if its restriction to every set
   of at most `K` Bob settings is local, and `K` cannot be lowered: there is a
   nonlocal nonsignalling behavior with `K` Bob settings whose restriction to any
   `K − 1` settings is local.

The example in point 3 lives in the nonsignalling set. Section 11 of the paper
(<https://arxiv.org/html/2611.37893v1#S11>) asks:

> For each fixed `X, A, B ≥ 2`, does the `(X, K, A, B)` scenario admit a
> nonlocal quantum behavior that becomes local whenever any one of Bob's
> settings is removed?

Section 2.2 poses the same question. It is listed as an open problem on
[Left to Solve](https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound),
whose statement reads: *for every `X, A, B ≥ 2`, does there exist a
finite-dimensional quantum behavior that is nonlocal on `S = [K]` and local on
`S = [K] ∖ {y₀}` for every `y₀ ∈ [K]`; the local weights may depend on the
omitted setting `y₀`.*

## Conventions

The question leaves several points open. They are fixed as follows; the lean
names are in the namespace `QuantumBell`, in
[`QuantumBellModel.lean`](../BellSettingBound/QuantumBellModel.lean).

| Point | Choice | lean |
| --- | --- | --- |
| Scenario | Alice: `Fin X` settings, `Fin A` outcomes. Bob: `Fin K` settings with `K = A ^ X - X * (A - 1)`, `Fin B` outcomes | `Behavior X A K B` |
| Behavior | a real array `p x a y b`, standing for `p(a, b \| x, y)` | `Behavior` |
| Quantum | finite complex matrices: dimensions `dA, dB > 0`; `ρ` positive semidefinite of trace one on `Fin dA × Fin dB`; `M x a`, `N y b` positive semidefinite with `∑ a, M x a = 1`, `∑ b, N y b = 1`; Born rule `p x a y b = Tr (ρ (M x a ⊗ N y b))` (Kronecker product, equality in `ℂ`) | `IsQuantum` |
| Local on a set `S` of Bob settings | weights `w f g ≥ 0`, `∑ f g, w f g = 1`, over all `f : Fin X → Fin A` and `g : S → Fin B`; `p x a y b = ∑ f g, w f g · 1[f x = a ∧ g y = b]` for `y ∈ S` | `LocalOn p S` |
| Local | local on all of `Fin K` | `IsLocal` |
| The property | there is a quantum `p` that is not local and is local on `univ.erase y` for every `y` | `SharpBobSettingBound X A B` |
| Theorem | `SharpBobSettingBound X A B` for all `X, A, B ≥ 2` | `sharp_bob_setting_bound_all` |

[`Results.lean`](../BellSettingBound/Results.lean) restates the theorem with these
definitions unfolded: `main_sharp_bob_setting_bound`.

## What the formal statement says

For all natural numbers `X, A, B ≥ 2` there exist `dA, dB`, a state `ρ`, POVMs
`M, N` as above, such that the real array `p` defined by the Born rule

- is **nonlocal**: no single family of nonnegative weights over pairs
  `(f, g)` of Alice and Bob response functions, with `g` defined on all `K`
  Bob settings, reproduces `p`; and
- becomes **local after deleting any one Bob setting `y`**: for each such `y`
  there is a family of weights over `(f, g)` with `g` defined on the remaining
  `K − 1` settings that reproduces `p` on the remaining settings. The family may
  depend on `y`.

## Differences from the source text

- **Indexing.** Settings and outcomes are numbered from `0` (`Fin n`) instead of `1`.
- **Real and complex.** The behavior is a real array. The Born rule is required
  to hold in `ℂ`, after casting the real number, so the trace is real.
- **Subtraction.** `K = A ^ X - X * (A - 1)` uses natural-number subtraction.
  It is exact because `A ^ X ≥ X (A − 1) + 1` for `X, A ≥ 2`.
- **Deletions of one setting.** The theorem asserts locality after deleting one
  setting. Locality after deleting several settings follows (the restriction of
  a local model to fewer settings is a local model), and is not stated separately.
- **Nonempty `S`.** The source requires `S` nonempty. For `K ≥ 2` the set
  `univ.erase y` is nonempty.
- **Dimensions.** `dA` and `dB` are existentially quantified and may depend on
  `X, A, B`. The construction mixes a two-qubit strategy with a classical
  register over the saturating deterministic strategies, so the dimensions grow
  with the number of such strategies; no bound is claimed.
- **Nothing about optimality.** The statement only asks for existence.

## What the formal statement does not say

- Nothing about infinite-dimensional Hilbert spaces or the commuting-operator model.
- Nothing about the upper bound `K`, which is the source's Theorem 1.
- It does not say that the Bell violation is large or optimal.
- It does not assert that its definitions agree with the formal statement kept by
  Left to Solve; that comparison is a matter for human review.
