# Quantum sharpness of the Bell setting bound

**Open problem from Zambrini Cruzeiro and Gisin (arXiv:2611.37893)** · formalized in lean 4 with Mathlib

[中文说明](README.zh-CN.md)

| Link | Where it goes |
| --- | --- |
| **Source paper** | [How many settings can a tight Bell inequality require?](https://arxiv.org/abs/2611.37893) (arXiv:2611.37893v1) |
| **The question in the paper** | [Section 11 (and Section 2.2)](https://arxiv.org/html/2611.37893v1#S11) |
| **This problem on the web** | [Left to Solve: Is the Bell locality setting bound sharp for quantum correlations?](https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound) |
| **Paper accompanying this repository** | [`paper/paper.pdf`](paper/paper.pdf) |

> **The question.** Alice has $`X`$ settings with $`A`$ outcomes, Bob has $`B`$
> outcomes, and $`K=A^X-X(A-1)`$. Cruzeiro and Gisin prove that a
> nonsignalling behavior that is nonlocal already has a nonlocal restriction to
> at most $`K`$ Bob settings, and that $`K`$ is attained by nonsignalling behaviors.
> *For every $`X,A,B\ge 2`$, is there a finite-dimensional quantum behavior with
> $`K`$ Bob settings that is nonlocal, but becomes local whenever any one Bob
> setting is removed?* The local model for each deletion may depend on the
> deleted setting.

| | Answer proved here | lean theorem |
| --- | --- | --- |
| Does such a quantum behavior exist for every $`X,A,B\ge 2`$? | **Yes** | [`QuantumBell.main_sharp_bob_setting_bound`](BellSettingBound/Results.lean) |

So the bound $`K`$ of Cruzeiro and Gisin is sharp for quantum correlations, in the
finite-dimensional model fixed below, for **all** parameters $`X,A,B\ge 2`$ and
all $`K`$ Bob settings at once.

> [!IMPORTANT]
> **What is checked, and what is not.**
>
> - **Checked by computer:** the theorems in
>   [`BellSettingBound/Results.lean`](BellSettingBound/Results.lean) are proved from the
>   definitions in [`QuantumBellModel.lean`](BellSettingBound/QuantumBellModel.lean). lean
>   verifies this mechanically, and the axiom audit shows only `propext`,
>   `Classical.choice` and `Quot.sound`.
> - **Not checked by anyone yet:** that these definitions (finite complex
>   matrices for the state and the measurements; common-weight local models;
>   deletion of one Bob setting) mean the question that Cruzeiro and Gisin asked,
>   or the formal statement used by Left to Solve. No human expert has reviewed
>   them, and we have not compared them with the Left to Solve statement file.
> - **Not part of this repository:** the upper bound $`K`$ and the sharpness for
>   nonsignalling behaviors are results of the source paper and are not
>   reproved or formalized here.
> - **No claim to be first:** we have not established priority, and the entry on
>   Left to Solve has not been reviewed by its maintainers.

## The problem

### In words

Two parties, Alice and Bob, each choose a measurement setting and record an
outcome. The table of probabilities $`p(a,b\mid x,y)`$ is a *behavior*. It is
*local* if one probability distribution over pairs of deterministic response
functions (one for Alice, one for Bob) explains all of it. A behavior is
*quantum* if it comes from a quantum state and quantum measurements.
Nonlocality is detected by Bell inequalities. The source paper shows that,
with Alice's scenario fixed, a nonlocal behavior is already nonlocal on some
at most $`K`$ of Bob's settings, however many settings Bob has. The question is
whether quantum behaviors can need all $`K`$.

### Precisely

For $`X,A,B\ge 2`$ let $`K=A^X-X(A-1)`$.

| Object | Definition |
| --- | --- |
| Behavior | a real array `p x a y b`, with `x : Fin X`, `a : Fin A`, `y : Fin K`, `b : Fin B` |
| Finite-dimensional quantum | there are $`d_A,d_B>0`$, a positive semidefinite trace-one matrix $`\rho`$ on $`\mathbb{C}^{d_A}\otimes\mathbb{C}^{d_B}`$, and positive semidefinite matrices $`M_{x,a}`$, $`N_{y,b}`$ with $`\sum_a M_{x,a}=I`$ and $`\sum_b N_{y,b}=I`$, such that $`p(a,b\mid x,y)=\mathrm{Tr}\bigl[\rho(M_{x,a}\otimes N_{y,b})\bigr]`$ |
| Local on `S ⊆ Fin K` | there are weights $`w_{f,g}\ge 0`$ summing to $`1`$ over all `f : Fin X → Fin A` and `g : S → Fin B` with $`p(a,b\mid x,y)=\sum_{f,g} w_{f,g}\,\mathbf{1}[f(x)=a\land g(y)=b]`$ for all $`x,a,b`$ and $`y\in S`$ |
| Goal | a quantum $`p`$ that is not local on `Fin K`, but local on `Fin K ∖ {y}` for every $`y`$ |

The natural-number subtraction in $`K`$ is harmless: $`A^X\ge X(A-1)`$ for
$`X,A\ge 2`$. Indices start at $`0`$ here and at $`1`$ on the Left to Solve page;
this does not change the statement.

## Verify it yourself

You need [elan](https://github.com/leanprover/elan) (it installs the pinned lean
version automatically), `git`, `bash`, and about 10 GB of free disk space.

```sh
git clone https://github.com/riderdecade/bell-setting-bound.git bell-setting-bound
cd bell-setting-bound
bash scripts/verify.sh
```

The script downloads prebuilt Mathlib, then

1. checks that the sources contain no `sorry`, new axiom or `native_decide`;
2. builds every module;
3. checks the statements of the main theorems and that they use only the
   standard axioms `propext`, `Classical.choice` and `Quot.sound`;
4. replays the proofs in the lean kernel, starting from an empty environment.

It ends with `verification PASSED`.

Without `bash`, run the same steps 2 to 4 directly:

```sh
lake exe cache get
lake build
lake env lean scripts/CheckTheorems.lean
lake env lean scripts/KernelReplay.lean
```

## What you need to read to trust the result

lean checks the proofs. What it cannot check is that the statements say what you
think they say. Everything needed for that is in two short files:

| File | Contents |
| --- | --- |
| [`QuantumBellModel.lean`](BellSettingBound/QuantumBellModel.lean) | `Behavior`, `IsQuantum`, `LocalOn`, `IsLocal` and `SharpBobSettingBound` |
| [`Results.lean`](BellSettingBound/Results.lean) | the headline theorems with their statements written out in full, without reference to the definitions above |

Both import only Mathlib (and, for `Results.lean`, the proofs). In
`Results.lean` the types are fully expanded, so the statement can be read
without following any definition.

## All main theorems

Names are in the namespace `QuantumBell`.

| Theorem | What it says | File |
| --- | --- | --- |
| `main_sharp_bob_setting_bound` | for all $`X,A,B\ge 2`$: a quantum behavior with $`K`$ Bob settings, nonlocal, local after every single deletion | [Results](BellSettingBound/Results.lean) |
| `main_line_sharp_all_bob_outputs` | the same for $`X\ge 3`$, from the coordinate-line family | [Results](BellSettingBound/Results.lean) |
| `main_line_sharp_quantum_witness` | the binary-Bob case ($`B = 2`$) for $`X\ge 3`$ | [Results](BellSettingBound/Results.lean) |
| `sharp_bob_setting_bound_all` | the main theorem stated with `SharpBobSettingBound X A B` | [QuantumBellMain](BellSettingBound/QuantumBellMain.lean) |
| `line_sharp_all_bob_outputs`, `line_sharp_quantum_witness` | the $`X\ge 3`$ cases, stated with the definitions of the model | [QuantumBellMain](BellSettingBound/QuantumBellMain.lean) |
| `twoSetting_sharp_all_bob_outputs`, `twoSetting_sharp_quantum_witness` | the case $`X = 2`$ | [QuantumBellTwoWitness](BellSettingBound/QuantumBellTwoWitness.lean) |
| `facet_witness_to_all_local_deletions_explicit` | the transfer: a strict violation of an admissible Bell functional gives a behavior violating it and local after each deletion | [QuantumBellTransfer](BellSettingBound/QuantumBellTransfer.lean) |
| `quantum_facet_witness_to_all_local_deletions` | the transfer, with the result in the finite-dimensional quantum model | [QuantumBellConvex](BellSettingBound/QuantumBellConvex.lean) |
| `lineQubit_strict_value`, `twoQubit_strict_value` | the two-qubit strategies have Bell value $`-1/6`$ | [LineCoeffs](BellSettingBound/QuantumBellLineCoeffs.lean), [TwoWitness](BellSettingBound/QuantumBellTwoWitness.lean) |
| `binaryBobExtension_quantum`, `binaryBobExtension_localOn`, `binaryBobExtension_nonlocal` | padding Bob's outputs from two to $`B`$ | [QuantumBellOutputs](BellSettingBound/QuantumBellOutputs.lean) |

The theorems `main_*` in `Results.lean` follow from the internal ones by
unfolding definitions (and, for the nonlocality part, a reindexing of Bob's
response functions from `{y // y ∈ univ} → Fin B` to `Fin K → Fin B`).

How the proofs work: [docs/proof-overview.md](docs/proof-overview.md). A
precise statement of the problem and the conventions: [docs/problem.md](docs/problem.md).
A written mathematical proof is in [`paper/paper.pdf`](paper/paper.pdf).

## Relation to the source problem

| | Cruzeiro and Gisin, Section 2.2 and Section 11 / Left to Solve | This repository |
| --- | --- | --- |
| Scenario | $`X,A,B\ge 2`$, Alice $`X`$ settings with $`A`$ outcomes, Bob $`K`$ settings with $`B`$ outcomes | the same |
| Behavior | finite-dimensional quantum: $`p(a,b\mid x,y)=\mathrm{Tr}[\rho(M\otimes N)]`$ with PSD matrices and POVMs | the same, over complex matrices |
| Locality after deletion | one distribution over Alice's response functions and the retained Bob response functions; may depend on the deleted setting | the same (`LocalOn p (univ.erase y)`) |
| Question | does such a behavior exist for every $`X,A,B\ge 2`$? | yes, for every $`X,A,B\ge 2`$ |

The Left to Solve entry notes that $`X = A = B = 2`$ ($`K = 2`$) is covered by CHSH.
Here it is covered by the pair family ($`X = 2`$) like every other parameter.

## What is not established

- Expert review of the definitions against the source question.
- Priority over other work.
- Anything about infinite-dimensional or commuting-operator quantum models.
- The upper bound $`K`$ and the nonsignalling sharpness (taken from the source paper).
- Optimality of the Bell violation `1/6` of the strategies used.

## Repository layout

```text
BellSettingBound/
  Results.lean              the headline theorems, fully expanded
  QuantumBellModel.lean     definitions of the model (read this)
  QuantumBellMain.lean      the main theorem and the X >= 3 case
  QuantumBellLocal, Classical, FiniteModel, Blocks, Convex
                            local behaviors, and quantum realizations
                            of deterministic behaviors and of mixtures
  QuantumBellAffine, Facet, FamilyAffine, Deletion, Probability,
  Mixing, Pushforward, Transfer
                            the affine-geometric transfer theorem
  QuantumBellOutputs        from two Bob outputs to any number
  QuantumBellLine*          the family for X >= 3 and its qubit witness
  QuantumBellTwo*           the family for X = 2 and its qubit witness
  QuantumBellQubit*         qubit states and effects used by both
  QuantumBellCertificate    a standalone check of the rational qubit
                            values; not imported by the rest
scripts/                    verification
docs/                       problem statement, proof overview
paper/                      the accompanying paper (PDF)
```

## References

- E. Zambrini Cruzeiro, N. Gisin, *How many settings can a tight Bell
  inequality require?*, arXiv:2611.37893v1 (27 November 2026).
  <https://arxiv.org/abs/2611.37893>
- Left to Solve, *Is the Bell locality setting bound sharp for quantum
  correlations?* <https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound>
- J. F. Clauser, M. A. Horne, A. Shimony, R. A. Holt, *Proposed experiment to
  test local hidden-variable theories*, Phys. Rev. Lett. 23, 880 (1969).
- N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani, S. Wehner, *Bell
  nonlocality*, Rev. Mod. Phys. 86, 419 (2014).

## About

This formalization and the accompanying paper were developed with AI assistance.
Corrections and reviews are welcome; see [CONTRIBUTING.md](CONTRIBUTING.md).
Citation data: [CITATION.cff](CITATION.cff). License: [Apache 2.0](LICENSE).

The paper in [`paper/paper.pdf`](paper/paper.pdf) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
