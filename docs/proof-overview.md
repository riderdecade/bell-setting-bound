# How the proof works

Names are relative to the namespace `QuantumBell`; files are under
[`BellSettingBound/`](../BellSettingBound/). The written proof, with all
details, is in [`paper/paper.pdf`](../paper/paper.pdf).

## 1. Strategy

Write `K = A^X − X(A − 1)`. We first treat binary Bob outcomes.

1. Find a **Bell functional** `F` on behaviors that is nonnegative on local
   behaviors, whose zero set among deterministic behaviors is rich enough that,
   *after deleting any one Bob setting, those deterministic behaviors still
   affinely span the whole reduced space*. Concretely `F` is built from additive
   functions of Alice's response string and satisfies three algebraic
   conditions (C1 to C3 below).
2. Find a finite-dimensional **quantum behavior `Q` with `F(Q) < 0`**.
3. **Transfer.** Let `P₀` be the average of the deterministic behaviors with
   `F = 0` and set `P = (1 − ε) P₀ + ε Q` for a small explicit `ε`. Then `F(P) < 0`,
   so `P` is nonlocal. After deleting `y`, `Q` restricted to the remaining
   settings is an *affine* combination of the saturating deterministic behaviors
   (spanning), and the weights of `P` are `(1 − ε)/N + ε a_{y,t} ≥ 1/(2N) > 0`: a
   convex combination, hence a local model.
4. Pass from two Bob outcomes to `B` outcomes by giving the extra outcomes zero
   effects.

## 2. Formal structure

### Model

[`QuantumBellModel.lean`](../BellSettingBound/QuantumBellModel.lean) defines
`Behavior`, `IsQuantum`, `LocalOn`, `IsLocal`, `SharpBobSettingBound`.

### Quantum behaviors are closed under mixtures

- Deterministic behaviors are local (`deterministic_localOn`, `QuantumBellLocal`)
  and quantum (`deterministic_quantum`).
- A finite classical mixture of deterministic behaviors, stored on the diagonal
  of a bipartite state, is quantum (`finite_classical_quantum`,
  `QuantumBellClassical`).
- Finite-dimensional quantum behaviors are closed under convex combination
  (`quantum_convex`, `binaryMix_quantum`, `QuantumBellConvex`), by taking direct
  sums of the local Hilbert spaces and a state supported on matching sectors
  (`QuantumBellBlocks`: block-diagonal positive semidefiniteness and traces;
  `QuantumBellFiniteModel`: conversion from arbitrary finite index types to
  `Fin d`).
- Quantum behaviors are normalized and nonsignalling
  (`quantum_nonsignaling`, `QuantumBellAffine`).

### Affine geometry (the transfer theorem)

- `QuantumBellAffine`: real coordinates (`BinaryCoord`: Alice marginals, Bob
  marginals, joint probabilities with outputs `≠ 0` and Bob output `1`) and the
  fact that deterministic behaviors affinely span them
  (`deterministicCoords_span_top`).
- `QuantumBellFacet`: additive functions (`IsAdditive`), the score
  `BellScore g ell f β = g f + ∑ y, β y * ell y f`, its nonnegativity
  (`bellScore_nonneg`), the saturating Bob responses (`minimizingBob`), and the
  annihilator lemma: an affine function vanishing on all saturating strategies
  is a multiple of the Bell function (`affine_facet_annihilator`,
  `abstract_facet_annihilator`). The hypotheses `hbase`, `hzero`, `hrank` are
  the conditions C1, C2, C3.
- `QuantumBellDeletion`: coordinates after deleting one Bob setting
  (`projectCoord`, surjective), and the spanning statement
  (`saturating_projection_affineSpan_top`,
  `saturating_projection_affine_combination`).
- `QuantumBellProbability`: mixtures of behaviors, the uniform average of
  saturating strategies (`saturatingCentroidBehavior`, with
  `saturating_centroid_score_zero`), the mixture `binaryMix`, and the strict
  violation `binaryMix_strict_Bell_violation`.
- `QuantumBellMixing`: from an affine representation with possibly negative
  coefficients to a positive one by adding a uniform positive background
  (`positive_affine_regularization`, `all_deletions_positive_affine_models`).
- `QuantumBellPushforward`: weights over strategy indices, possibly with
  repeats, become weights over pairs `(f, g)` (`localOn_of_finite_strategy_model`).
- `QuantumBellTransfer`: the assembled transfer
  (`facet_witness_to_all_local_deletions_explicit`), and
  `quantum_facet_witness_to_all_local_deletions` in `QuantumBellConvex` with
  the conclusion in the quantum model.

### The two families

Both give additive `g` and `ell y` over Alice's strings, with `K` Bob settings.

- **`X ≥ 3`: coordinate lines** (`QuantumBellLineGeometry`, `QuantumBellLineFamily`,
  `QuantumBellLineExplicit`). Indices are cyclic (`cyclicSucc`). For each
  coordinate `i` the line `L_i` has coordinate `i` free, its successor fixed to
  `1`, all others fixed to `0`. The lines are disjoint
  (`cyclicSucc_twice_ne_self` uses `X ≥ 3`), and together with the singletons
  of the uncovered strings they partition `Fin A ^ Fin X` into `K` cells
  (`lineCell_partition`, `lineSetting_card`). For a cell with fixed coordinates
  `J` and values `c`, `ell = (number of mismatches among J) − 1`, and `g = 1`.
  The conditions: C1 is `lineEll_base_negativePart`, `lineEllFin_nonzero`;
  C2 is `lineEllFin_zero_proportional`; C3 is `lineEllFin_weight_rank`
  (summary: `line_ready_for_strict_witness`).
- **`X = 2`: pairs** (`QuantumBellTwoFamily`, `QuantumBellTwoExplicit`).
  Bob's settings are the pairs of nonzero outcomes and one extra setting. The
  functionals are `ell(i,j) = −r_i + c_j`, `ell(*) = r + c − 1`, with
  `g = 1 + (A − 2) r − c`. C2 is `twoSetting_zero_proportional_fin`, C3 is
  `twoSetting_weight_rank_fin` (summary:
  `twoSetting_ready_for_strict_witness`).
- `QuantumBellFamilyAffine` (`additive_bell_affine_representation`) shows that
  any such additive family is one affine functional on the coordinates.

### The quantum witness

`QuantumBellQubitModel` and `QuantumBellQubitPSD` define the Bell pair, Alice's
effects (`Z`-projector and `X`-projector at her first two settings, output `0`
afterwards), Bob's effects `I/2 + (sZ + tX)/3` and their positive semidefiniteness.
`QuantumBellLineWitness`, `QuantumBellLineCoeffs` and `QuantumBellTwoWitness`
evaluate the Bell functional on the resulting behavior: three Bob settings
contribute and the value is `1 − 1/2 − 1/3 − 1/3 = −1/6`
(`lineQubit_strict_value`, `twoQubit_strict_value`).
`line_explicit_transfer` and `twoSetting_explicit_transfer` combine the
transfer with the witness, giving `X ≥ 3` and `X = 2` respectively for `B = 2`
(`line_sharp_quantum_witness`, `twoSetting_sharp_quantum_witness`).

### More Bob outcomes

`QuantumBellOutputs` pushes a behavior along a map of Bob outputs
(`mapBobBehavior`): quantum, locality on subsets, and nonlocality via a left
inverse (`mapBobBehavior_leftInverse`, `mapBobBehavior_nonlocal`). With the
embedding `Fin 2 → Fin B` and the collapse `Fin B → Fin 2` this gives
`binaryBobExtension_quantum`, `binaryBobExtension_localOn`,
`binaryBobExtension_nonlocal`.

### The main theorem

[`QuantumBellMain.lean`](../BellSettingBound/QuantumBellMain.lean) proves
`line_sharp_all_bob_outputs` (`X ≥ 3`) from the line witness and the output
extension, and `sharp_bob_setting_bound_all` by splitting `X = 2` (using
`twoSetting_sharp_all_bob_outputs`) and `X ≥ 3`.
[`Results.lean`](../BellSettingBound/Results.lean) restates the theorems with
unfolded types.

## 3. The three conditions

For additive `g` and `ell y` write `m_y = min(0, ell y)`.

- **C1.** Each `ell y` is not identically zero, and `g = −∑ y, m_y`.
- **C2.** If an additive `h` vanishes wherever `ell y = 0`, then `h` is a scalar
  multiple of `ell y`.
- **C3.** If `∑ y, λ_y m_y` is additive, then all `λ_y` are equal.

C1 gives `F ≥ 0` on deterministic pairs with equality attainable for every Alice
string. C2 and C3 show that every affine function vanishing on the saturating
set is a multiple of `F`; this is used to prove the spanning after deletion,
because `ell y` is not identically zero.
