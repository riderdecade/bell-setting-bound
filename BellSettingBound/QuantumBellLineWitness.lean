import BellSettingBound.QuantumBellLineExplicit
/-!
Finite-dimensional qubit witness for the line/singleton Bell family.
Only three Bob settings have nonzero effects: the double line, the
opposite line, and the all-zero singleton.
-/

namespace QuantumBell

open scoped ComplexOrder

def lineLast {X : ℕ} (hX : 3 ≤ X) : Fin X :=
  ⟨X - 1, by omega⟩

theorem cyclicSucc_lineLast {X : ℕ} (hX : 3 ≤ X) :
    cyclicSucc (by omega : 0 < X) (lineLast hX) =
      (⟨0, by omega⟩ : Fin X) := by
  apply Fin.ext
  change ((X - 1 + 1) % X) = 0
  have h : X - 1 + 1 = X := by omega
  simp [h]

theorem lineLast_ne_zero {X : ℕ} (hX : 3 ≤ X) :
    lineLast hX ≠ (⟨0, by omega⟩ : Fin X) := by
  intro h
  have hv := congrArg Fin.val h
  change X - 1 = 0 at hv
  omega

noncomputable def ValidBobEffect.xOne : ValidBobEffect where
  val := aliceXOne
  posSemidef := aliceXOne_posSemidef
  complementPosSemidef := by
    rw [← aliceX_completeness]
    simpa using aliceXZero_posSemidef

noncomputable def lineBobChoiceIndex {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (s : LineSetting hX hA) : ValidBobEffect :=
  match s with
  | .inl i =>
      if i = (⟨0, by omega⟩ : Fin X) then ValidBobEffect.xOne
      else if i = lineLast hX then
        ValidBobEffect.signed 1 (-1) (Or.inl rfl) (Or.inr rfl)
      else ValidBobEffect.zero
  | .inr u =>
      if u = lineZeroSingleton hX hA then
        ValidBobEffect.signed (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      else ValidBobEffect.zero

noncomputable def lineBobChoiceFin {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (y : Fin ((a + 1) ^ X - X * ((a + 1) - 1))) :
    ValidBobEffect :=
  lineBobChoiceIndex hX hA ((lineSettingOriginalEquiv hX hA).symm y)

noncomputable def lineQubitBehavior {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1) :
    Behavior X (a + 1) ((a + 1) ^ X - X * ((a + 1) - 1)) 2 :=
  qubitChoiceBehavior hA (lineBobChoiceFin hX hA)

theorem lineQubitBehavior_quantum {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1) :
    IsQuantum (lineQubitBehavior hX hA) :=
  qubitChoiceBehavior_quantum hA (lineBobChoiceFin hX hA)

theorem lineBobChoiceFin_of_index {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (s : LineSetting hX hA) :
    lineBobChoiceFin hX hA
      ((lineSettingOriginalEquiv hX hA) s) =
      lineBobChoiceIndex hX hA s := by
  simp [lineBobChoiceFin]

theorem lineBobChoice_double_val {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1) :
    (lineBobChoiceIndex hX hA
      (Sum.inl (⟨0, by omega⟩ : Fin X))).val = aliceXOne := by
  simp [lineBobChoiceIndex, ValidBobEffect.xOne]

theorem lineBobChoice_opposite_val {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1) :
    (lineBobChoiceIndex hX hA
      (Sum.inl (lineLast hX))).val = effectMatrix 1 (-1) := by
  simp [lineBobChoiceIndex, ValidBobEffect.signed,
    lineLast_ne_zero hX]

theorem lineBobChoice_zero_val {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1) :
    (lineBobChoiceIndex hX hA
      (Sum.inr (lineZeroSingleton hX hA))).val =
      effectMatrix (-1) (-1) := by
  simp [lineBobChoiceIndex, ValidBobEffect.signed]

theorem lineBobChoice_other_line_val {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (i : Fin X) (hi0 : i ≠ ⟨0, by omega⟩)
    (hil : i ≠ lineLast hX) :
    (lineBobChoiceIndex hX hA (Sum.inl i)).val = 0 := by
  simp [lineBobChoiceIndex, hi0, hil, ValidBobEffect.zero]

theorem lineBobChoice_other_singleton_val {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (u : {α : Fin X → Fin (a + 1) //
      ¬ IsLinePoint hX hA α})
    (hu : u ≠ lineZeroSingleton hX hA) :
    (lineBobChoiceIndex hX hA (Sum.inr u)).val = 0 := by
  simp [lineBobChoiceIndex, hu, ValidBobEffect.zero]

theorem lineQubitBehavior_joint_zero {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (s : LineSetting hX hA)
    (hs : (lineBobChoiceIndex hX hA s).val = 0)
    (x : Fin X) (o : Fin (a + 1)) :
    lineQubitBehavior hX hA x o
      ((lineSettingOriginalEquiv hX hA) s) 1 = 0 := by
  have hk : Matrix.kronecker
      (qubitAliceEffects hA x o)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext i j
    simp [Matrix.kroneckerMap_apply]
  simp [lineQubitBehavior, qubitChoiceBehavior,
    bornRealBehavior, qubitBobEffects,
    lineBobChoiceFin_of_index hX hA s, hs, hk]

noncomputable def lineQubitSettingTerm {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (s : LineSetting hX hA) : ℝ :=
  let y := (lineSettingOriginalEquiv hX hA) s
  lineBaseIndex hX hA s *
    (∑ o : Fin (a + 1),
      lineQubitBehavior hX hA ⟨0, by omega⟩ o y 1) +
    ∑ x : Fin X,
      ∑ o : {o : Fin (a + 1) // o ≠ 0},
        lineCoordIndex hX hA s x o *
          lineQubitBehavior hX hA x o.1 y 1

theorem lineQubitSettingTerm_zero {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (s : LineSetting hX hA)
    (hs : (lineBobChoiceIndex hX hA s).val = 0) :
    lineQubitSettingTerm hX hA s = 0 := by
  unfold lineQubitSettingTerm
  simp_rw [lineQubitBehavior_joint_zero hX hA s hs]
  simp

theorem lineBellLinear_qubit_sum {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1) :
    lineBellLinear hX hA
      (coordOfBehavior ⟨0, by omega⟩
        ((lineSettingOriginalEquiv hX hA)
          (Sum.inl ⟨0, by omega⟩))
        (lineQubitBehavior hX hA)) =
      ∑ s : LineSetting hX hA,
        lineQubitSettingTerm hX hA s := by
  rw [lineBellLinear_apply_index]
  rfl

theorem lineQubit_terms_three {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1) :
    (∑ s : LineSetting hX hA,
      lineQubitSettingTerm hX hA s) =
      lineQubitSettingTerm hX hA
        (Sum.inl (⟨0, by omega⟩ : Fin X)) +
      lineQubitSettingTerm hX hA
        (Sum.inl (lineLast hX)) +
      lineQubitSettingTerm hX hA
        (Sum.inr (lineZeroSingleton hX hA)) := by
  classical
  let i₀ : Fin X := ⟨0, by omega⟩
  let il : Fin X := lineLast hX
  let z := lineZeroSingleton hX hA
  simp only [LineSetting, Fintype.sum_sum_type]
  have hlines :
      (∑ i : Fin X,
        lineQubitSettingTerm hX hA (Sum.inl i)) =
      lineQubitSettingTerm hX hA (Sum.inl i₀) +
        lineQubitSettingTerm hX hA (Sum.inl il) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun i : Fin X => lineQubitSettingTerm hX hA (Sum.inl i))
      (Finset.mem_univ i₀)]
    congr 1
    rw [Finset.sum_eq_single il]
    · intro i hi hne
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      exact lineQubitSettingTerm_zero hX hA (Sum.inl i)
        (lineBobChoice_other_line_val hX hA i hi0 hne)
    · intro hn
      have hl : il ∈ Finset.univ.erase i₀ := by
        simp [i₀, il, lineLast_ne_zero hX]
      exact False.elim (hn hl)
  have hsingle :
      (∑ u : {α : Fin X → Fin (a + 1) //
          ¬ IsLinePoint hX hA α},
        lineQubitSettingTerm hX hA (Sum.inr u)) =
      lineQubitSettingTerm hX hA (Sum.inr z) := by
    rw [Finset.sum_eq_single z]
    · intro u _ hne
      exact lineQubitSettingTerm_zero hX hA (Sum.inr u)
        (lineBobChoice_other_singleton_val hX hA u hne)
    · simp
  change (∑ i : Fin X, lineQubitSettingTerm hX hA (Sum.inl i)) +
    (∑ u : {α : Fin X → Fin (a + 1) //
      ¬ IsLinePoint hX hA α},
      lineQubitSettingTerm hX hA (Sum.inr u)) = _
  rw [hlines, hsingle]

theorem sum_nonzero_qubitChoice_joint_weighted {X a Y : ℕ}
    (ha : 0 < a) (choice : Fin Y → ValidBobEffect)
    (x : Fin X) (y : Fin Y)
    (w : {o : Fin (a + 1) // o ≠ 0} → ℝ) :
    (∑ o : {o : Fin (a + 1) // o ≠ 0},
      w o * qubitChoiceBehavior (by omega : 2 ≤ a + 1)
        choice x o.1 y 1) =
      w (nonzeroSucc (⟨0, ha⟩ : Fin a)) *
        (Matrix.trace (bellState * Matrix.kronecker
          (qubitAliceCore x 1) (choice y).val)).re := by
  let e := nonzeroOutputEquiv a
  have hsum := Fintype.sum_equiv e
    (fun i : Fin a => w (e i) *
      qubitChoiceBehavior (by omega : 2 ≤ a + 1)
        choice x (Fin.succ i) y 1)
    (fun o : {o : Fin (a + 1) // o ≠ 0} =>
      w o * qubitChoiceBehavior (by omega : 2 ≤ a + 1)
        choice x o.1 y 1)
    (fun _ => rfl)
  rw [← hsum]
  simp_rw [qubitChoice_joint_succ ha choice x]
  let i₀ : Fin a := ⟨0, ha⟩
  have hiff (i : Fin a) : i.val = 0 ↔ i = i₀ := by
    simp [i₀, Fin.ext_iff]
  simp_rw [hiff]
  rw [Finset.sum_eq_single i₀]
  · have he : e i₀ = nonzeroSucc i₀ := rfl
    rw [he]
    simp [i₀]
  · intro i _ hne
    simp [hne]
  · simp

theorem lineQubitSettingTerm_trace {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (s : LineSetting hX hA) :
    lineQubitSettingTerm hX hA s =
      lineBaseIndex hX hA s *
        (Matrix.trace (bellState * Matrix.kronecker
          (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (lineBobChoiceIndex hX hA s).val)).re +
      ∑ x : Fin X,
        lineCoordIndex hX hA s x
          (nonzeroSucc (⟨0, by omega⟩ : Fin a)) *
          (Matrix.trace (bellState * Matrix.kronecker
            (qubitAliceCore x 1)
            (lineBobChoiceIndex hX hA s).val)).re := by
  unfold lineQubitSettingTerm
  dsimp only
  simp only [lineQubitBehavior]
  rw [qubitChoice_bob_marginal hA
    (lineBobChoiceFin hX hA)
    (⟨0, by omega⟩ : Fin X)]
  simp_rw [sum_nonzero_qubitChoice_joint_weighted
    (by omega : 0 < a) (lineBobChoiceFin hX hA)]
  simp only [lineBobChoiceFin_of_index]

theorem qubitAliceCore_zero_one {X : ℕ} (hX : 2 ≤ X) :
    qubitAliceCore (⟨0, by omega⟩ : Fin X) 1 = aliceZOne := by
  simp [qubitAliceCore]

theorem qubitAliceCore_one_one {X : ℕ} (hX : 2 ≤ X) :
    qubitAliceCore (⟨1, by omega⟩ : Fin X) 1 = aliceXOne := by
  simp [qubitAliceCore]

theorem qubitAliceCore_later_one {X : ℕ} (x : Fin X)
    (hx : 2 ≤ x.val) : qubitAliceCore x 1 = 0 := by
  have hx0 : x.val ≠ 0 := by omega
  have hx1 : x.val ≠ 1 := by omega
  simp [qubitAliceCore, hx0, hx1]

theorem fin_sum_active_two {X : ℕ} (hX : 2 ≤ X)
    (f : Fin X → ℝ)
    (hf : ∀ x, 2 ≤ x.val → f x = 0) :
    (∑ x : Fin X, f x) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let x₀ : Fin X := ⟨0, by omega⟩
  let x₁ : Fin X := ⟨1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₀)]
  congr 1
  rw [Finset.sum_eq_single x₁]
  · intro x hx hne
    have hx0 : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    have hxv : 2 ≤ x.val := by
      have h0 : x.val ≠ 0 := by
        intro hv
        exact hx0 (Fin.ext hv)
      have h1 : x.val ≠ 1 := by
        intro hv
        exact hne (Fin.ext hv)
      omega
    exact hf x hxv
  · intro hn
    have hmem : x₁ ∈ Finset.univ.erase x₀ := by
      simp [x₀, x₁]
    exact False.elim (hn hmem)

theorem lineQubitSettingTerm_trace_two {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (s : LineSetting hX hA) :
    lineQubitSettingTerm hX hA s =
      lineBaseIndex hX hA s *
        (Matrix.trace (bellState * Matrix.kronecker
          (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (lineBobChoiceIndex hX hA s).val)).re +
      lineCoordIndex hX hA s ⟨0, by omega⟩
        (nonzeroSucc (⟨0, by omega⟩ : Fin a)) *
        (Matrix.trace (bellState * Matrix.kronecker
          aliceZOne (lineBobChoiceIndex hX hA s).val)).re +
      lineCoordIndex hX hA s ⟨1, by omega⟩
        (nonzeroSucc (⟨0, by omega⟩ : Fin a)) *
        (Matrix.trace (bellState * Matrix.kronecker
          aliceXOne (lineBobChoiceIndex hX hA s).val)).re := by
  rw [lineQubitSettingTerm_trace]
  have hzero (x : Fin X) (hx : 2 ≤ x.val) :
      lineCoordIndex hX hA s x
          (nonzeroSucc (⟨0, by omega⟩ : Fin a)) *
        (Matrix.trace (bellState * Matrix.kronecker
          (qubitAliceCore x 1)
          (lineBobChoiceIndex hX hA s).val)).re = 0 := by
    rw [qubitAliceCore_later_one x hx]
    have hk : Matrix.kronecker
        (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (lineBobChoiceIndex hX hA s).val = 0 := by
      ext i j
      simp [Matrix.kroneckerMap_apply]
    simp [hk]
  rw [fin_sum_active_two (by omega : 2 ≤ X) _ hzero]
  rw [qubitAliceCore_zero_one (by omega : 2 ≤ X),
    qubitAliceCore_one_one (by omega : 2 ≤ X)]
  ring

end QuantumBell
