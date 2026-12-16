import BellSettingBound.QuantumBellOutputs
/-!
An arbitrary finite-index realization is converted to the original
`Fin d` finite-dimensional quantum model. This permits direct-sum
constructions on sum index types without changing the final definition.
-/

namespace QuantumBell

open scoped ComplexOrder

def IsQuantumOn {X A Y B : ℕ}
    (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (p : Behavior X A Y B) : Prop :=
  ∃ (ρ : Matrix (α × β) (α × β) ℂ)
    (M : Fin X → Fin A → Matrix α α ℂ)
    (N : Fin Y → Fin B → Matrix β β ℂ),
    ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
    (∀ x a, (M x a).PosSemidef) ∧
    (∀ y b, (N y b).PosSemidef) ∧
    (∀ x, (∑ a, M x a) = 1) ∧
    (∀ y, (∑ b, N y b) = 1) ∧
    ∀ x a y b, (p x a y b : ℂ) =
      Matrix.trace (ρ * Matrix.kronecker (M x a) (N y b))

theorem trace_mul_hermitian_real
    {δ : Type*} [Fintype δ]
    (A B : Matrix δ δ ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((Matrix.trace (A * B)).re : ℂ) = Matrix.trace (A * B) := by
  have hstar : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    calc
      star (Matrix.trace (A * B)) =
          Matrix.trace (A * B).conjTranspose := by
            rw [Matrix.trace_conjTranspose]
      _ = Matrix.trace (B * A) := by
        rw [Matrix.conjTranspose_mul, hA.eq, hB.eq]
      _ = Matrix.trace (A * B) := Matrix.trace_mul_comm B A
  have him : (Matrix.trace (A * B)).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa using hstar)
  apply Complex.ext
  · simp
  · simpa using him.symm

theorem born_trace_real
    {α β : Type*} [Fintype α] [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ)
    (M : Matrix α α ℂ) (N : Matrix β β ℂ)
    (hρ : ρ.PosSemidef) (hM : M.PosSemidef)
    (hN : N.PosSemidef) :
    ((Matrix.trace (ρ * Matrix.kronecker M N)).re : ℂ) =
      Matrix.trace (ρ * Matrix.kronecker M N) := by
  exact trace_mul_hermitian_real ρ (Matrix.kronecker M N)
    hρ.isHermitian (hM.kronecker hN).isHermitian

noncomputable def bornRealBehavior
    {X A Y B : ℕ} {α β : Type*}
    [Fintype α] [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ)
    (M : Fin X → Fin A → Matrix α α ℂ)
    (N : Fin Y → Fin B → Matrix β β ℂ) :
    Behavior X A Y B :=
  fun x a y b => (Matrix.trace
    (ρ * Matrix.kronecker (M x a) (N y b))).re

theorem bornRealBehavior_quantumOn
    {X A Y B : ℕ} {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ)
    (M : Fin X → Fin A → Matrix α α ℂ)
    (N : Fin Y → Fin B → Matrix β β ℂ)
    (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (hM : ∀ x a, (M x a).PosSemidef)
    (hN : ∀ y b, (N y b).PosSemidef)
    (hMsum : ∀ x, (∑ a, M x a) = 1)
    (hNsum : ∀ y, (∑ b, N y b) = 1) :
    IsQuantumOn α β (bornRealBehavior ρ M N) := by
  refine ⟨ρ, M, N, hρ, htrace, hM, hN, hMsum, hNsum, ?_⟩
  intro x a y b
  exact born_trace_real ρ (M x a) (N y b)
    hρ (hM x a) (hN y b)

theorem quantumOn_to_quantum
    {X A Y B : ℕ} {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β]
    (p : Behavior X A Y B) (hp : IsQuantumOn α β p) :
    IsQuantum p := by
  classical
  obtain ⟨ρ, M, N, hρ, htrace, hM, hN,
    hMsum, hNsum, hborn⟩ := hp
  let eA : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eB : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  refine ⟨Fintype.card α, Fintype.card β,
    Fintype.card_pos_iff.mpr inferInstance,
    Fintype.card_pos_iff.mpr inferInstance,
    Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ,
    (fun x a => Matrix.reindex eA eA (M x a)),
    (fun y b => Matrix.reindex eB eB (N y b)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Matrix.posSemidef_submatrix_equiv
      (eA.prodCongr eB).symm).mpr hρ
  · exact (trace_reindex_equiv (eA.prodCongr eB) ρ).trans htrace
  · intro x a
    exact (Matrix.posSemidef_submatrix_equiv eA.symm).mpr (hM x a)
  · intro y b
    exact (Matrix.posSemidef_submatrix_equiv eB.symm).mpr (hN y b)
  · intro x
    have hs : (∑ a, Matrix.reindex eA eA (M x a)) =
        Matrix.reindex eA eA (∑ a, M x a) := by
      ext i j
      simp [Matrix.reindex_apply]
    rw [hs, hMsum x]
    simp
  · intro y
    have hs : (∑ b, Matrix.reindex eB eB (N y b)) =
        Matrix.reindex eB eB (∑ b, N y b) := by
      ext i j
      simp [Matrix.reindex_apply]
    rw [hs, hNsum y]
    simp
  · intro x a y b
    rw [hborn x a y b]
    exact (born_trace_reindex_equiv eA eB ρ (M x a) (N y b)).symm

theorem bornRealBehavior_quantum
    {X A Y B : ℕ} {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β]
    (ρ : Matrix (α × β) (α × β) ℂ)
    (M : Fin X → Fin A → Matrix α α ℂ)
    (N : Fin Y → Fin B → Matrix β β ℂ)
    (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (hM : ∀ x a, (M x a).PosSemidef)
    (hN : ∀ y b, (N y b).PosSemidef)
    (hMsum : ∀ x, (∑ a, M x a) = 1)
    (hNsum : ∀ y, (∑ b, N y b) = 1) :
    IsQuantum (bornRealBehavior ρ M N) :=
  quantumOn_to_quantum _
    (bornRealBehavior_quantumOn ρ M N hρ htrace hM hN hMsum hNsum)

end QuantumBell
