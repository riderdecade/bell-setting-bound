import Mathlib

/-!
The finite-dimensional complex-matrix quantum model and the common-weight
locality model for every retained Bob setting.  This module contains the
original quantifiers; no nonsignaling or abstract correlation relaxation is
used in the final target.
-/

namespace QuantumBell

open scoped ComplexOrder

abbrev Behavior (X A Y B : ℕ) :=
  Fin X → Fin A → Fin Y → Fin B → ℝ

def IsQuantum {X A Y B : ℕ} (p : Behavior X A Y B) : Prop :=
  ∃ dA dB : ℕ, 0 < dA ∧ 0 < dB ∧
    ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Fin Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      (∀ x a, (M x a).PosSemidef) ∧
      (∀ y b, (N y b).PosSemidef) ∧
      (∀ x, (∑ a, M x a) = 1) ∧
      (∀ y, (∑ b, N y b) = 1) ∧
      ∀ x a y b,
        (p x a y b : ℂ) =
          Matrix.trace (ρ * Matrix.kronecker (M x a) (N y b))

def LocalOn {X A Y B : ℕ} (p : Behavior X A Y B)
    (S : Finset (Fin Y)) : Prop :=
  ∃ w : (Fin X → Fin A) →
      ({y : Fin Y // y ∈ S} → Fin B) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧
    (∑ f, ∑ g, w f g) = 1 ∧
    ∀ x a y (hy : y ∈ S) b,
      p x a y b =
        ∑ f, ∑ g, w f g *
          (if f x = a ∧ g ⟨y, hy⟩ = b then (1 : ℝ) else 0)

def IsLocal {X A Y B : ℕ} (p : Behavior X A Y B) : Prop :=
  LocalOn p Finset.univ

def SharpBobSettingBound (X A B : ℕ) : Prop :=
  ∃ p : Behavior X A (A ^ X - X * (A - 1)) B,
    IsQuantum p ∧ ¬ IsLocal p ∧
      ∀ y : Fin (A ^ X - X * (A - 1)),
        LocalOn p (Finset.univ.erase y)

theorem kronecker_finset_sum_right
    {dA dB : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin dA) (Fin dA) ℂ)
    (N : ι → Matrix (Fin dB) (Fin dB) ℂ) :
    (∑ i, Matrix.kronecker M (N i)) =
      Matrix.kronecker M (∑ i, N i) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, Finset.mul_sum]

theorem kronecker_finset_sum_left
    {dA dB : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin dA) (Fin dA) ℂ)
    (N : Matrix (Fin dB) (Fin dB) ℂ) :
    (∑ i, Matrix.kronecker (M i) N) =
      Matrix.kronecker (∑ i, M i) N := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem trace_mul_finset_sum
    {δ ι : Type*} [Fintype δ] [DecidableEq δ] [Fintype ι]
    (ρ : Matrix δ δ ℂ)
    (T : ι → Matrix δ δ ℂ) :
    (∑ i, Matrix.trace (ρ * T i)) =
      Matrix.trace (ρ * ∑ i, T i) := by
  rw [Finset.mul_sum, Matrix.trace_sum]

theorem trace_born_sum_right
    {dA dB B : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M : Matrix (Fin dA) (Fin dA) ℂ)
    (N : Fin B → Matrix (Fin dB) (Fin dB) ℂ)
    (hN : (∑ b, N b) = 1) :
    (∑ b, Matrix.trace (ρ * Matrix.kronecker M (N b))) =
      Matrix.trace (ρ * Matrix.kronecker M 1) := by
  rw [trace_mul_finset_sum, kronecker_finset_sum_right, hN]

theorem trace_born_sum_left
    {dA dB A : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M : Fin A → Matrix (Fin dA) (Fin dA) ℂ)
    (N : Matrix (Fin dB) (Fin dB) ℂ)
    (hM : (∑ a, M a) = 1) :
    (∑ a, Matrix.trace (ρ * Matrix.kronecker (M a) N)) =
      Matrix.trace (ρ * Matrix.kronecker 1 N) := by
  rw [trace_mul_finset_sum, kronecker_finset_sum_left, hM]

end QuantumBell
