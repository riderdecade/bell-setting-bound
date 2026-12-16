import BellSettingBound.QuantumBellMain

/-!
# Headline results

This file restates the main theorems with their statements written out in full, so that the
exact claim can be read in one place without following the definitions
`IsQuantum`, `LocalOn`, `IsLocal` and `SharpBobSettingBound` of
`BellSettingBound.QuantumBellModel`.

Throughout, `X` is the number of Alice's settings, `A` the number of her outcomes, `B` the number
of Bob's outcomes, and `K = A ^ X - X * (A - 1)` the number of Bob's settings.  A behavior is a
real array `p x a y b`, standing for the probability `p(a, b | x, y)`; the index types are
`Fin X`, `Fin A`, `Fin K`, `Fin B`, so settings and outcomes are numbered from `0`.

The statement of each theorem has three parts, for one behavior `p`:

1. **Quantum.**  There are positive dimensions `dA`, `dB`, a positive semidefinite trace-one
   matrix `ρ` on `ℂ^dA ⊗ ℂ^dB`, and positive semidefinite matrices `M x a` (Alice) and `N y b`
   (Bob) with `∑ a, M x a = 1` for every `x` and `∑ b, N y b = 1` for every `y`, such that
   `p x a y b = Tr (ρ (M x a ⊗ N y b))` for all indices.
2. **Nonlocal.**  There is no family of weights `w f g ≥ 0` summing to `1`, over all
   functions `f : Fin X → Fin A` and `g : Fin K → Fin B`, with
   `p x a y b = ∑ f g, w f g * 1[f x = a ∧ g y = b]`.
3. **Local after every deletion.**  For every Bob setting `y₀`, there is such a family of
   weights over `f : Fin X → Fin A` and `g : {y // y ∈ univ.erase y₀} → Fin B`, reproducing
   `p x a y b` for all `x a b` and all `y ≠ y₀`.  The weights may depend on `y₀`.
-/

namespace QuantumBell

open scoped ComplexOrder

/-- Auxiliary: local models over all of `Fin K` as a plain function space.  Bob's response
functions `g : Fin K → Fin B` correspond to `g : {y // y ∈ univ} → Fin B`, the form used in
`BellSettingBound.QuantumBellModel` for a general retained set of Bob settings. -/
private def univArrowEquiv (K B : ℕ) :
    ({y : Fin K // y ∈ Finset.univ} → Fin B) ≃ (Fin K → Fin B) where
  toFun g y := g ⟨y, Finset.mem_univ y⟩
  invFun g y := g y.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Auxiliary: a local model over `Fin K → Fin B` yields one in the form used by `IsLocal`. -/
private theorem isLocal_of_fin {X A K B : ℕ} {p : Behavior X A K B}
    (h : ∃ w : (Fin X → Fin A) → (Fin K → Fin B) → ℝ,
          (∀ f g, 0 ≤ w f g) ∧
          (∑ f, ∑ g, w f g) = 1 ∧
          ∀ x a y b,
            p x a y b =
              ∑ f, ∑ g, w f g *
                (if f x = a ∧ g y = b then (1 : ℝ) else 0)) :
    IsLocal p := by
  obtain ⟨w, hw0, hw1, hw⟩ := h
  refine ⟨fun f g => w f (univArrowEquiv K B g), fun f g => hw0 _ _, ?_, ?_⟩
  · rw [← hw1]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact Equiv.sum_comp (univArrowEquiv K B) (fun g => w f g)
  · intro x a y hy b
    rw [hw x a y b]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact (Equiv.sum_comp (univArrowEquiv K B)
      (fun g => w f g * (if f x = a ∧ g y = b then (1 : ℝ) else 0))).symm

/-- **Main theorem.**  For all `X, A, B ≥ 2`, with `K = A ^ X - X * (A - 1)`, there is a
finite-dimensional quantum behavior with `K` Bob settings that is nonlocal, although the behavior
obtained by deleting any single Bob setting is local (with a common-weight local model that may
depend on the deleted setting).  This is the universal existence statement asked by Zambrini
Cruzeiro and Gisin (arXiv:2611.37893, Sections 2.2 and 11). -/
theorem main_sharp_bob_setting_bound {X A B : ℕ}
    (hX : 2 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    ∃ p : Fin X → Fin A → Fin (A ^ X - X * (A - 1)) → Fin B → ℝ,
      -- `p` is a finite-dimensional quantum behavior
      (∃ dA dB : ℕ, 0 < dA ∧ 0 < dB ∧
        ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
          (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
          (N : Fin (A ^ X - X * (A - 1)) → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
          ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
          (∀ x a, (M x a).PosSemidef) ∧
          (∀ y b, (N y b).PosSemidef) ∧
          (∀ x, (∑ a, M x a) = 1) ∧
          (∀ y, (∑ b, N y b) = 1) ∧
          ∀ x a y b,
            (p x a y b : ℂ) =
              Matrix.trace (ρ * Matrix.kronecker (M x a) (N y b))) ∧
      -- `p` is not local with all `K` Bob settings
      ¬ (∃ w : (Fin X → Fin A) → (Fin (A ^ X - X * (A - 1)) → Fin B) → ℝ,
          (∀ f g, 0 ≤ w f g) ∧
          (∑ f, ∑ g, w f g) = 1 ∧
          ∀ x a y b,
            p x a y b =
              ∑ f, ∑ g, w f g *
                (if f x = a ∧ g y = b then (1 : ℝ) else 0)) ∧
      -- `p` is local after deleting any single Bob setting
      (∀ y₀ : Fin (A ^ X - X * (A - 1)),
        ∃ w : (Fin X → Fin A) →
            ({y : Fin (A ^ X - X * (A - 1)) // y ∈ Finset.univ.erase y₀} → Fin B) → ℝ,
          (∀ f g, 0 ≤ w f g) ∧
          (∑ f, ∑ g, w f g) = 1 ∧
          ∀ x a y (hy : y ∈ Finset.univ.erase y₀) b,
            p x a y b =
              ∑ f, ∑ g, w f g *
                (if f x = a ∧ g ⟨y, hy⟩ = b then (1 : ℝ) else 0)) := by
  obtain ⟨p, hq, hnl, hd⟩ := sharp_bob_setting_bound_all hX hA hB
  exact ⟨p, hq, fun h => hnl (isLocal_of_fin h), fun y₀ => by
    have h := hd y₀
    unfold LocalOn at h
    convert h⟩

/-- **Case `X ≥ 3`, all Bob output numbers.**  The same statement as `main_sharp_bob_setting_bound`,
proved for `X ≥ 3` by the coordinate-line family of Bell inequalities. -/
theorem main_line_sharp_all_bob_outputs {X A B : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    ∃ p : Fin X → Fin A → Fin (A ^ X - X * (A - 1)) → Fin B → ℝ,
      (∃ dA dB : ℕ, 0 < dA ∧ 0 < dB ∧
        ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
          (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
          (N : Fin (A ^ X - X * (A - 1)) → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
          ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
          (∀ x a, (M x a).PosSemidef) ∧
          (∀ y b, (N y b).PosSemidef) ∧
          (∀ x, (∑ a, M x a) = 1) ∧
          (∀ y, (∑ b, N y b) = 1) ∧
          ∀ x a y b,
            (p x a y b : ℂ) =
              Matrix.trace (ρ * Matrix.kronecker (M x a) (N y b))) ∧
      ¬ (∃ w : (Fin X → Fin A) → (Fin (A ^ X - X * (A - 1)) → Fin B) → ℝ,
          (∀ f g, 0 ≤ w f g) ∧
          (∑ f, ∑ g, w f g) = 1 ∧
          ∀ x a y b,
            p x a y b =
              ∑ f, ∑ g, w f g *
                (if f x = a ∧ g y = b then (1 : ℝ) else 0)) ∧
      (∀ y₀ : Fin (A ^ X - X * (A - 1)),
        ∃ w : (Fin X → Fin A) →
            ({y : Fin (A ^ X - X * (A - 1)) // y ∈ Finset.univ.erase y₀} → Fin B) → ℝ,
          (∀ f g, 0 ≤ w f g) ∧
          (∑ f, ∑ g, w f g) = 1 ∧
          ∀ x a y (hy : y ∈ Finset.univ.erase y₀) b,
            p x a y b =
              ∑ f, ∑ g, w f g *
                (if f x = a ∧ g ⟨y, hy⟩ = b then (1 : ℝ) else 0)) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  obtain ⟨p, hq, hnl, hd⟩ := line_sharp_all_bob_outputs (a := a) hX (by omega) hB
  exact ⟨p, hq, fun h => hnl (isLocal_of_fin h), fun y₀ => by
    have h := hd y₀
    unfold LocalOn at h
    convert h⟩

/-- **Case `X ≥ 3`, binary Bob outputs.**  The behavior is built from two qubits in a maximally
entangled state with one two-outcome measurement per active setting; it is the core witness from
which the case of `B ≥ 2` outputs is obtained by padding with zero effects. -/
theorem main_line_sharp_quantum_witness {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A) :
    ∃ p : Fin X → Fin A → Fin (A ^ X - X * (A - 1)) → Fin 2 → ℝ,
      (∃ dA dB : ℕ, 0 < dA ∧ 0 < dB ∧
        ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
          (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
          (N : Fin (A ^ X - X * (A - 1)) → Fin 2 → Matrix (Fin dB) (Fin dB) ℂ),
          ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
          (∀ x a, (M x a).PosSemidef) ∧
          (∀ y b, (N y b).PosSemidef) ∧
          (∀ x, (∑ a, M x a) = 1) ∧
          (∀ y, (∑ b, N y b) = 1) ∧
          ∀ x a y b,
            (p x a y b : ℂ) =
              Matrix.trace (ρ * Matrix.kronecker (M x a) (N y b))) ∧
      ¬ (∃ w : (Fin X → Fin A) → (Fin (A ^ X - X * (A - 1)) → Fin 2) → ℝ,
          (∀ f g, 0 ≤ w f g) ∧
          (∑ f, ∑ g, w f g) = 1 ∧
          ∀ x a y b,
            p x a y b =
              ∑ f, ∑ g, w f g *
                (if f x = a ∧ g y = b then (1 : ℝ) else 0)) ∧
      (∀ y₀ : Fin (A ^ X - X * (A - 1)),
        ∃ w : (Fin X → Fin A) →
            ({y : Fin (A ^ X - X * (A - 1)) // y ∈ Finset.univ.erase y₀} → Fin 2) → ℝ,
          (∀ f g, 0 ≤ w f g) ∧
          (∑ f, ∑ g, w f g) = 1 ∧
          ∀ x a y (hy : y ∈ Finset.univ.erase y₀) b,
            p x a y b =
              ∑ f, ∑ g, w f g *
                (if f x = a ∧ g ⟨y, hy⟩ = b then (1 : ℝ) else 0)) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  obtain ⟨p, hq, hnl, hd⟩ := line_sharp_quantum_witness (a := a) hX (by omega)
  exact ⟨p, hq, fun h => hnl (isLocal_of_fin h), fun y₀ => by
    have h := hd y₀
    unfold LocalOn at h
    convert h⟩

end QuantumBell
