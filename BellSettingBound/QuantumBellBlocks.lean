import BellSettingBound.QuantumBellClassical
/-!
Positive semidefiniteness of a zero-cross-term block sum. This is the
matrix ingredient for finite-dimensional quantum convex mixing.
-/

namespace QuantumBell

open scoped ComplexOrder

private noncomputable def leftInclusionMatrix (α β : Type*) [DecidableEq α] :
    Matrix (α ⊕ β) α ℂ := by
  classical
  exact fun i j => if i = Sum.inl j then 1 else 0

private noncomputable def rightInclusionMatrix (α β : Type*) [DecidableEq β] :
    Matrix (α ⊕ β) β ℂ := by
  classical
  exact fun i j => if i = Sum.inr j then 1 else 0

theorem fromBlocks_zero_posSemidef
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  classical
  let LA := leftInclusionMatrix α β
  let RB := rightInclusionMatrix α β
  have hleft :
      (LA * A * LA.conjTranspose) = Matrix.fromBlocks A 0 0 0 := by
    ext i j
    cases i <;> cases j <;>
      simp [LA, leftInclusionMatrix, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hright :
      (RB * B * RB.conjTranspose) = Matrix.fromBlocks 0 0 0 B := by
    ext i j
    cases i <;> cases j <;>
      simp [RB, rightInclusionMatrix, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hsum :
      Matrix.fromBlocks A 0 0 B =
        LA * A * LA.conjTranspose + RB * B * RB.conjTranspose := by
    rw [hleft, hright]
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.fromBlocks]
  rw [hsum]
  exact (hA.mul_mul_conjTranspose_same LA).add
    (hB.mul_mul_conjTranspose_same RB)

theorem trace_fromBlocks_zero
    {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix.trace (Matrix.fromBlocks A 0 0 B) =
      Matrix.trace A + Matrix.trace B := by
  simp [Matrix.trace, Matrix.fromBlocks, Fintype.sum_sum_type]

theorem sum_fromBlocks_zero
    {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (A : ι → Matrix α α ℂ) (B : ι → Matrix β β ℂ) :
    (∑ i, Matrix.fromBlocks (A i) 0 0 (B i)) =
      Matrix.fromBlocks (∑ i, A i) 0 0 (∑ i, B i) := by
  classical
  ext x y
  cases x <;> cases y <;>
    simp [Matrix.fromBlocks]

theorem trace_reindex_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℂ) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  classical
  simp only [Matrix.trace, Matrix.reindex_apply]
  exact Fintype.sum_equiv e.symm
    (fun j => M (e.symm j) (e.symm j))
    (fun i => M i i) (fun j => by simp)

theorem born_trace_reindex_equiv
    {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    (eA : α ≃ α') (eB : β ≃ β')
    (ρ : Matrix (α × β) (α × β) ℂ)
    (M : Matrix α α ℂ) (N : Matrix β β ℂ) :
    Matrix.trace
      (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ *
        Matrix.kronecker (Matrix.reindex eA eA M)
          (Matrix.reindex eB eB N)) =
      Matrix.trace (ρ * Matrix.kronecker M N) := by
  classical
  have hk : Matrix.kronecker (Matrix.reindex eA eA M)
      (Matrix.reindex eB eB N) =
      Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB)
        (Matrix.kronecker M N) := by
    exact Matrix.kroneckerMap_reindex (· * ·) eA eA eB eB M N
  rw [hk]
  change Matrix.trace
    ((ρ.submatrix (eA.prodCongr eB).symm (eA.prodCongr eB).symm) *
      (Matrix.kronecker M N).submatrix
        (eA.prodCongr eB).symm (eA.prodCongr eB).symm) = _
  rw [Matrix.submatrix_mul_equiv]
  exact trace_reindex_equiv (eA.prodCongr eB)
    (ρ * Matrix.kronecker M N)

theorem trace_mul_fromBlocks_zero
    {α β : Type*} [Fintype α] [Fintype β]
    (A C : Matrix α α ℂ) (B D : Matrix β β ℂ) :
    Matrix.trace
      (Matrix.fromBlocks A 0 0 B * Matrix.fromBlocks C 0 0 D) =
      Matrix.trace (A * C) + Matrix.trace (B * D) := by
  classical
  rw [Matrix.fromBlocks_multiply]
  simpa only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] using
    trace_fromBlocks_zero (A * C) (B * D)

theorem weighted_fromBlocks_zero_posSemidef
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Matrix.fromBlocks (t • A) 0 0 ((1 - t) • B)).PosSemidef := by
  apply fromBlocks_zero_posSemidef
  · exact hA.smul ht0
  · exact hB.smul (sub_nonneg.mpr ht1)

theorem weighted_fromBlocks_zero_trace_one
    {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (hA : Matrix.trace A = 1) (hB : Matrix.trace B = 1)
    (t : ℝ) :
    Matrix.trace (Matrix.fromBlocks (t • A) 0 0 ((1 - t) • B)) = 1 := by
  rw [trace_fromBlocks_zero]
  simp [Matrix.trace_smul, hA, hB]

end QuantumBell
