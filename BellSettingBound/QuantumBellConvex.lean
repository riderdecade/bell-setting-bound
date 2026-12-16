import BellSettingBound.QuantumBellQubitModel
/-!
Embedding a bipartite state into the matched left or right sector of
the local Hilbert-space direct sums. This starts the proof that finite
quantum behaviors are closed under convex mixtures.
-/

namespace QuantumBell

open scoped ComplexOrder

private noncomputable def leftSector
    (α₁ α₂ β₁ β₂ : Type*) :
    Matrix ((α₁ ⊕ α₂) × (β₁ ⊕ β₂)) (α₁ × β₁) ℂ := by
  classical
  exact fun ij ab =>
    if ij = (Sum.inl ab.1, Sum.inl ab.2) then 1 else 0

private noncomputable def rightSector
    (α₁ α₂ β₁ β₂ : Type*) :
    Matrix ((α₁ ⊕ α₂) × (β₁ ⊕ β₂)) (α₂ × β₂) ℂ := by
  classical
  exact fun ij ab =>
    if ij = (Sum.inr ab.1, Sum.inr ab.2) then 1 else 0

theorem leftSector_isometry
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁] :
    (leftSector α₁ α₂ β₁ β₂).conjTranspose *
      leftSector α₁ α₂ β₁ β₂ = 1 := by
  classical
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [leftSector, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  simp [eq_comm]

theorem rightSector_isometry
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₂] [DecidableEq β₂] :
    (rightSector α₁ α₂ β₁ β₂).conjTranspose *
      rightSector α₁ α₂ β₁ β₂ = 1 := by
  classical
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [rightSector, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  simp [eq_comm]

theorem leftSector_trace
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁]
    (ρ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) :
    Matrix.trace
      (leftSector α₁ α₂ β₁ β₂ * ρ *
        (leftSector α₁ α₂ β₁ β₂).conjTranspose) =
      Matrix.trace ρ := by
  rw [Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc, leftSector_isometry, Matrix.one_mul]

theorem rightSector_trace
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₂] [DecidableEq β₂]
    (ρ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    Matrix.trace
      (rightSector α₁ α₂ β₁ β₂ * ρ *
        (rightSector α₁ α₂ β₁ β₂).conjTranspose) =
      Matrix.trace ρ := by
  rw [Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc, rightSector_isometry, Matrix.one_mul]

noncomputable def mixedSectorState
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (t : ℝ)
    (ρ₁ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ)
    (ρ₂ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    Matrix ((α₁ ⊕ α₂) × (β₁ ⊕ β₂))
      ((α₁ ⊕ α₂) × (β₁ ⊕ β₂)) ℂ :=
  t • (leftSector α₁ α₂ β₁ β₂ * ρ₁ *
    (leftSector α₁ α₂ β₁ β₂).conjTranspose) +
  (1 - t) • (rightSector α₁ α₂ β₁ β₂ * ρ₂ *
    (rightSector α₁ α₂ β₁ β₂).conjTranspose)

theorem mixedSectorState_posSemidef
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ρ₁ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ)
    (ρ₂ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ)
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) :
    (mixedSectorState t ρ₁ ρ₂).PosSemidef := by
  unfold mixedSectorState
  exact ((hρ₁.mul_mul_conjTranspose_same _).smul ht0).add
    ((hρ₂.mul_mul_conjTranspose_same _).smul (sub_nonneg.mpr ht1))

theorem mixedSectorState_trace_one
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂]
    [DecidableEq β₁] [DecidableEq β₂]
    (t : ℝ)
    (ρ₁ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ)
    (ρ₂ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ)
    (h₁ : Matrix.trace ρ₁ = 1) (h₂ : Matrix.trace ρ₂ = 1) :
    Matrix.trace (mixedSectorState t ρ₁ ρ₂) = 1 := by
  simp [mixedSectorState, Matrix.trace_add, Matrix.trace_smul,
    leftSector_trace, rightSector_trace, h₁, h₂]

noncomputable def sumPOVM
    {α₁ α₂ ι : Type*}
    (P₁ : ι → Matrix α₁ α₁ ℂ)
    (P₂ : ι → Matrix α₂ α₂ ℂ)
    (i : ι) : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℂ :=
  Matrix.fromBlocks (P₁ i) 0 0 (P₂ i)

theorem sumPOVM_posSemidef
    {α₁ α₂ ι : Type*}
    [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂]
    (P₁ : ι → Matrix α₁ α₁ ℂ)
    (P₂ : ι → Matrix α₂ α₂ ℂ)
    (h₁ : ∀ i, (P₁ i).PosSemidef)
    (h₂ : ∀ i, (P₂ i).PosSemidef)
    (i : ι) :
    (sumPOVM P₁ P₂ i).PosSemidef :=
  fromBlocks_zero_posSemidef _ _ (h₁ i) (h₂ i)

theorem sumPOVM_complete
    {α₁ α₂ ι : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype ι]
    [DecidableEq α₁] [DecidableEq α₂]
    (P₁ : ι → Matrix α₁ α₁ ℂ)
    (P₂ : ι → Matrix α₂ α₂ ℂ)
    (h₁ : (∑ i, P₁ i) = 1)
    (h₂ : (∑ i, P₂ i) = 1) :
    (∑ i, sumPOVM P₁ P₂ i) = 1 := by
  simp only [sumPOVM, sum_fromBlocks_zero, h₁, h₂,
    Matrix.fromBlocks_one]

theorem leftSector_compress_kronecker
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (M₁ : Matrix α₁ α₁ ℂ) (M₂ : Matrix α₂ α₂ ℂ)
    (N₁ : Matrix β₁ β₁ ℂ) (N₂ : Matrix β₂ β₂ ℂ) :
    (leftSector α₁ α₂ β₁ β₂).conjTranspose *
      Matrix.kronecker (sumPOVM (fun _ : Unit => M₁)
        (fun _ : Unit => M₂) ())
        (sumPOVM (fun _ : Unit => N₁) (fun _ : Unit => N₂) ()) *
      leftSector α₁ α₂ β₁ β₂ =
      Matrix.kronecker M₁ N₁ := by
  classical
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [leftSector, sumPOVM, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.fromBlocks, Fintype.sum_prod_type, Fintype.sum_sum_type]

theorem rightSector_compress_kronecker
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (M₁ : Matrix α₁ α₁ ℂ) (M₂ : Matrix α₂ α₂ ℂ)
    (N₁ : Matrix β₁ β₁ ℂ) (N₂ : Matrix β₂ β₂ ℂ) :
    (rightSector α₁ α₂ β₁ β₂).conjTranspose *
      Matrix.kronecker (sumPOVM (fun _ : Unit => M₁)
        (fun _ : Unit => M₂) ())
        (sumPOVM (fun _ : Unit => N₁) (fun _ : Unit => N₂) ()) *
      rightSector α₁ α₂ β₁ β₂ =
      Matrix.kronecker M₂ N₂ := by
  classical
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [rightSector, sumPOVM, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.fromBlocks, Fintype.sum_prod_type, Fintype.sum_sum_type]

theorem trace_embedded_born
    {δ ε : Type*} [Fintype δ] [Fintype ε]
    (E : Matrix ε δ ℂ) (ρ : Matrix δ δ ℂ)
    (T : Matrix ε ε ℂ) :
    Matrix.trace ((E * ρ * E.conjTranspose) * T) =
      Matrix.trace (ρ * (E.conjTranspose * T * E)) := by
  rw [Matrix.mul_assoc (E * ρ) E.conjTranspose T]
  rw [Matrix.trace_mul_comm (E * ρ) (E.conjTranspose * T)]
  rw [← Matrix.mul_assoc (E.conjTranspose * T) E ρ]
  rw [Matrix.trace_mul_comm (E.conjTranspose * T * E) ρ]

theorem leftSector_born
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (ρ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ)
    (M₁ : Matrix α₁ α₁ ℂ) (M₂ : Matrix α₂ α₂ ℂ)
    (N₁ : Matrix β₁ β₁ ℂ) (N₂ : Matrix β₂ β₂ ℂ) :
    Matrix.trace
      ((leftSector α₁ α₂ β₁ β₂ * ρ *
        (leftSector α₁ α₂ β₁ β₂).conjTranspose) *
        Matrix.kronecker (sumPOVM (fun _ : Unit => M₁)
          (fun _ : Unit => M₂) ())
          (sumPOVM (fun _ : Unit => N₁)
            (fun _ : Unit => N₂) ())) =
      Matrix.trace (ρ * Matrix.kronecker M₁ N₁) := by
  rw [trace_embedded_born,
    leftSector_compress_kronecker M₁ M₂ N₁ N₂]

theorem rightSector_born
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (ρ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ)
    (M₁ : Matrix α₁ α₁ ℂ) (M₂ : Matrix α₂ α₂ ℂ)
    (N₁ : Matrix β₁ β₁ ℂ) (N₂ : Matrix β₂ β₂ ℂ) :
    Matrix.trace
      ((rightSector α₁ α₂ β₁ β₂ * ρ *
        (rightSector α₁ α₂ β₁ β₂).conjTranspose) *
        Matrix.kronecker (sumPOVM (fun _ : Unit => M₁)
          (fun _ : Unit => M₂) ())
          (sumPOVM (fun _ : Unit => N₁)
            (fun _ : Unit => N₂) ())) =
      Matrix.trace (ρ * Matrix.kronecker M₂ N₂) := by
  rw [trace_embedded_born,
    rightSector_compress_kronecker M₁ M₂ N₁ N₂]

theorem mixedSectorState_born
    {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (t : ℝ)
    (ρ₁ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ)
    (ρ₂ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ)
    (M₁ : Matrix α₁ α₁ ℂ) (M₂ : Matrix α₂ α₂ ℂ)
    (N₁ : Matrix β₁ β₁ ℂ) (N₂ : Matrix β₂ β₂ ℂ) :
    Matrix.trace ((mixedSectorState t ρ₁ ρ₂) *
      Matrix.kronecker
        (sumPOVM (fun _ : Unit => M₁) (fun _ : Unit => M₂) ())
        (sumPOVM (fun _ : Unit => N₁) (fun _ : Unit => N₂) ())) =
      (t : ℂ) * Matrix.trace (ρ₁ * Matrix.kronecker M₁ N₁) +
      ((1 - t : ℝ) : ℂ) *
        Matrix.trace (ρ₂ * Matrix.kronecker M₂ N₂) := by
  simp only [mixedSectorState, add_mul, smul_mul_assoc,
    Matrix.trace_add, Matrix.trace_smul]
  rw [leftSector_born, rightSector_born]
  simp

theorem quantumOn_convex
    {X A Y B : ℕ} {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂]
    [DecidableEq β₁] [DecidableEq β₂]
    (p q : Behavior X A Y B)
    (hp : IsQuantumOn α₁ β₁ p)
    (hq : IsQuantumOn α₂ β₂ q)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsQuantumOn (α₁ ⊕ α₂) (β₁ ⊕ β₂)
      (fun x a y b => t * p x a y b + (1 - t) * q x a y b) := by
  classical
  obtain ⟨ρ₁, M₁, N₁, hρ₁, htr₁, hM₁, hN₁, hMs₁, hNs₁, hb₁⟩ := hp
  obtain ⟨ρ₂, M₂, N₂, hρ₂, htr₂, hM₂, hN₂, hMs₂, hNs₂, hb₂⟩ := hq
  refine ⟨mixedSectorState t ρ₁ ρ₂,
    (fun x a => sumPOVM (M₁ x) (M₂ x) a),
    (fun y b => sumPOVM (N₁ y) (N₂ y) b),
    mixedSectorState_posSemidef t ht0 ht1 ρ₁ ρ₂ hρ₁ hρ₂,
    mixedSectorState_trace_one t ρ₁ ρ₂ htr₁ htr₂,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x a
    exact sumPOVM_posSemidef (M₁ x) (M₂ x) (hM₁ x) (hM₂ x) a
  · intro y b
    exact sumPOVM_posSemidef (N₁ y) (N₂ y) (hN₁ y) (hN₂ y) b
  · intro x
    exact sumPOVM_complete (M₁ x) (M₂ x) (hMs₁ x) (hMs₂ x)
  · intro y
    exact sumPOVM_complete (N₁ y) (N₂ y) (hNs₁ y) (hNs₂ y)
  · intro x a y b
    change ((t * p x a y b + (1 - t) * q x a y b : ℝ) : ℂ) =
      Matrix.trace ((mixedSectorState t ρ₁ ρ₂) *
        Matrix.kronecker (sumPOVM (M₁ x) (M₂ x) a)
          (sumPOVM (N₁ y) (N₂ y) b))
    calc
      _ = (t : ℂ) * Matrix.trace (ρ₁ * Matrix.kronecker (M₁ x a) (N₁ y b)) +
          ((1 - t : ℝ) : ℂ) *
            Matrix.trace (ρ₂ * Matrix.kronecker (M₂ x a) (N₂ y b)) := by
          rw [← hb₁ x a y b, ← hb₂ x a y b]
          push_cast
          ring
      _ = _ := (mixedSectorState_born t ρ₁ ρ₂
        (M₁ x a) (M₂ x a) (N₁ y b) (N₂ y b)).symm

theorem quantum_convex
    {X A Y B : ℕ} (p q : Behavior X A Y B)
    (hp : IsQuantum p) (hq : IsQuantum q)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsQuantum (fun x a y b =>
      t * p x a y b + (1 - t) * q x a y b) := by
  classical
  obtain ⟨dA₁, dB₁, hdA₁, hdB₁, ρ₁, M₁, N₁,
    hρ₁, htr₁, hM₁, hN₁, hMs₁, hNs₁, hb₁⟩ := hp
  obtain ⟨dA₂, dB₂, hdA₂, hdB₂, ρ₂, M₂, N₂,
    hρ₂, htr₂, hM₂, hN₂, hMs₂, hNs₂, hb₂⟩ := hq
  have hpOn : IsQuantumOn (Fin dA₁) (Fin dB₁) p :=
    ⟨ρ₁, M₁, N₁, hρ₁, htr₁, hM₁, hN₁, hMs₁, hNs₁, hb₁⟩
  have hqOn : IsQuantumOn (Fin dA₂) (Fin dB₂) q :=
    ⟨ρ₂, M₂, N₂, hρ₂, htr₂, hM₂, hN₂, hMs₂, hNs₂, hb₂⟩
  letI : Nonempty (Fin dA₁ ⊕ Fin dA₂) :=
    ⟨Sum.inl ⟨0, hdA₁⟩⟩
  letI : Nonempty (Fin dB₁ ⊕ Fin dB₂) :=
    ⟨Sum.inl ⟨0, hdB₁⟩⟩
  exact quantumOn_to_quantum _
    (quantumOn_convex p q hpOn hqOn t ht0 ht1)

theorem binaryMix_quantum
    {X A Y B : ℕ} (p q : Behavior X A Y B)
    (hp : IsQuantum p) (hq : IsQuantum q)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsQuantum (binaryMix t p q) := by
  have h := quantum_convex p q hp hq (1 - t)
    (sub_nonneg.mpr ht1) (by linarith)
  convert h using 1
  ext x a y b
  simp [binaryMix, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

theorem quantum_facet_witness_to_all_local_deletions
    {X A Y : ℕ} (x₀ : Fin X) (yref : Fin Y)
    (F₀ : ℝ) (F : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hbase : ∀ f, g f = -∑ y, negativePart (ell y f))
    (hzero : ∀ y u, IsAdditive u →
      (∀ f, ell y f = 0 → u f = 0) →
      ∃ c : ℝ, ∀ f, u f = c * ell y f)
    (hrank : ∀ lam : Fin Y → ℝ,
      IsAdditive (fun f => ∑ y, lam y * negativePart (ell y f)) →
      ∀ y z, lam y = lam z)
    (hF : ∀ f β, F₀ + F (deterministicCoord f β) =
      BellScore g ell f β)
    (hnonzero : ∀ y, ∃ f, ell y f ≠ 0)
    (Q : Behavior X (A + 1) Y 2)
    (hQ : IsQuantum Q)
    (hQneg : F₀ + F (coordOfBehavior x₀ yref Q) < 0) :
    ∃ p : Behavior X (A + 1) Y 2,
      IsQuantum p ∧ ¬ IsLocal p ∧
      ∀ y₀ : Fin Y, LocalOn p (Finset.univ.erase y₀) := by
  classical
  let f₀ := zeroAlice X A
  let q₀ : SaturatingStrategy g ell :=
    ⟨(f₀, minimizingBob ell f₀),
      minimizingBob_score_zero g ell hbase f₀⟩
  have hne : Nonempty (SaturatingStrategy g ell) := ⟨q₀⟩
  obtain ⟨ε, hε, hε1, _, hnonlocal, hdelete⟩ :=
    facet_witness_to_all_local_deletions_explicit
      x₀ yref F₀ F g ell hbase hzero hrank hF hnonzero
      Q (quantum_nonsignaling Q hQ) hQneg
  exact ⟨binaryMix ε (saturatingCentroidBehavior g ell) Q,
    binaryMix_quantum _ _
      (saturatingCentroidBehavior_quantum g ell hne) hQ ε
      (le_of_lt hε) (le_of_lt hε1),
    hnonlocal, hdelete⟩

end QuantumBell
