import BellSettingBound.QuantumBellQubitPSD
/-!
The all-setting qubit behavior: Alice uses Z and X on her first two
settings, outputs zero on later settings, and pushes the two active
outputs into any larger output alphabet. Bob may choose any binary POVM.
-/

namespace QuantumBell

open scoped ComplexOrder

noncomputable def qubitAliceCore {X : ℕ}
    (x : Fin X) (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x.val = 0 then (if b = 0 then aliceZZero else aliceZOne)
  else if x.val = 1 then (if b = 0 then aliceXZero else aliceXOne)
  else if b = 0 then 1 else 0

theorem qubitAliceCore_posSemidef {X : ℕ}
    (x : Fin X) (b : Fin 2) : (qubitAliceCore x b).PosSemidef := by
  by_cases hx0 : x.val = 0
  · by_cases hb : b = 0
    · simpa [qubitAliceCore, hx0, hb] using aliceZZero_posSemidef
    · simpa [qubitAliceCore, hx0, hb] using aliceZOne_posSemidef
  · by_cases hx1 : x.val = 1
    · by_cases hb : b = 0
      · simpa [qubitAliceCore, hx0, hx1, hb] using aliceXZero_posSemidef
      · simpa [qubitAliceCore, hx0, hx1, hb] using aliceXOne_posSemidef
    · by_cases hb : b = 0
      · simpa [qubitAliceCore, hx0, hx1, hb] using
          (Matrix.PosSemidef.one :
            Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℂ))
      · simpa [qubitAliceCore, hx0, hx1, hb] using
          (Matrix.PosSemidef.zero :
            Matrix.PosSemidef (0 : Matrix (Fin 2) (Fin 2) ℂ))

theorem qubitAliceCore_complete {X : ℕ} (x : Fin X) :
    (∑ b : Fin 2, qubitAliceCore x b) = 1 := by
  by_cases hx0 : x.val = 0
  · simpa [qubitAliceCore, hx0, Fin.sum_univ_two] using
      aliceZ_completeness
  · by_cases hx1 : x.val = 1
    · simpa [qubitAliceCore, hx0, hx1, Fin.sum_univ_two] using
        aliceX_completeness
    · simp [qubitAliceCore, hx0, hx1, Fin.sum_univ_two]

noncomputable def qubitAliceEffects {X A : ℕ}
    (hA : 2 ≤ A) (x : Fin X) (a : Fin A) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ b : Fin 2,
    if (Fin.castLE hA b : Fin A) = a then qubitAliceCore x b else 0

theorem qubitAliceEffects_posSemidef {X A : ℕ}
    (hA : 2 ≤ A) (x : Fin X) (a : Fin A) :
    (qubitAliceEffects hA x a).PosSemidef := by
  apply Matrix.posSemidef_sum Finset.univ
  intro b hb
  by_cases h : (Fin.castLE hA b : Fin A) = a
  · simpa [qubitAliceEffects, h] using qubitAliceCore_posSemidef x b
  · simpa [qubitAliceEffects, h] using
      (Matrix.PosSemidef.zero :
        Matrix.PosSemidef (0 : Matrix (Fin 2) (Fin 2) ℂ))

theorem qubitAliceEffects_complete {X A : ℕ}
    (hA : 2 ≤ A) (x : Fin X) :
    (∑ a : Fin A, qubitAliceEffects hA x a) = 1 := by
  change (∑ a : Fin A, ∑ b : Fin 2,
    if (Fin.castLE hA b : Fin A) = a then qubitAliceCore x b else 0) = 1
  rw [Finset.sum_comm]
  simpa using qubitAliceCore_complete x

noncomputable def qubitBobEffects {Y : ℕ}
    (T : Fin Y → Matrix (Fin 2) (Fin 2) ℂ)
    (y : Fin Y) (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b = 0 then 1 - T y else T y

theorem qubitBobEffects_posSemidef {Y : ℕ}
    (T : Fin Y → Matrix (Fin 2) (Fin 2) ℂ)
    (hT : ∀ y, (T y).PosSemidef)
    (hTc : ∀ y, (1 - T y).PosSemidef)
    (y : Fin Y) (b : Fin 2) :
    (qubitBobEffects T y b).PosSemidef := by
  by_cases hb : b = 0
  · simpa [qubitBobEffects, hb] using hTc y
  · simpa [qubitBobEffects, hb] using hT y

theorem qubitBobEffects_complete {Y : ℕ}
    (T : Fin Y → Matrix (Fin 2) (Fin 2) ℂ)
    (y : Fin Y) :
    (∑ b : Fin 2, qubitBobEffects T y b) = 1 := by
  simp [qubitBobEffects, Fin.sum_univ_two]

theorem qubitBorn_quantum {X A Y : ℕ}
    (hA : 2 ≤ A)
    (T : Fin Y → Matrix (Fin 2) (Fin 2) ℂ)
    (hT : ∀ y, (T y).PosSemidef)
    (hTc : ∀ y, (1 - T y).PosSemidef) :
    IsQuantum (bornRealBehavior bellState
      (qubitAliceEffects (X := X) hA) (qubitBobEffects T)) := by
  apply bornRealBehavior_quantum
  · exact bellState_posSemidef
  · exact bellState_trace_one
  · intro x a
    exact qubitAliceEffects_posSemidef hA x a
  · intro y b
    exact qubitBobEffects_posSemidef T hT hTc y b
  · intro x
    exact qubitAliceEffects_complete hA x
  · intro y
    exact qubitBobEffects_complete T y

structure ValidBobEffect where
  val : Matrix (Fin 2) (Fin 2) ℂ
  posSemidef : val.PosSemidef
  complementPosSemidef : (1 - val).PosSemidef

noncomputable def ValidBobEffect.zero : ValidBobEffect where
  val := 0
  posSemidef := Matrix.PosSemidef.zero
  complementPosSemidef := by
    simpa using (Matrix.PosSemidef.one :
      Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℂ))

noncomputable def ValidBobEffect.one : ValidBobEffect where
  val := 1
  posSemidef := Matrix.PosSemidef.one
  complementPosSemidef := by
    simpa using (Matrix.PosSemidef.zero :
      Matrix.PosSemidef (0 : Matrix (Fin 2) (Fin 2) ℂ))

noncomputable def ValidBobEffect.zOne : ValidBobEffect where
  val := aliceZOne
  posSemidef := aliceZOne_posSemidef
  complementPosSemidef := by
    rw [← aliceZ_completeness]
    simpa using aliceZZero_posSemidef

noncomputable def ValidBobEffect.signed
    (s t : ℂ) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) : ValidBobEffect where
  val := effectMatrix s t
  posSemidef := effectMatrix_sign_posSemidef s t hs ht
  complementPosSemidef := by
    have hs' : -s = 1 ∨ -s = -1 := by
      rcases hs with hs | hs <;> simp [hs]
    have ht' : -t = 1 ∨ -t = -1 := by
      rcases ht with ht | ht <;> simp [ht]
    have heq : 1 - effectMatrix s t = effectMatrix (-s) (-t) := by
      calc
        1 - effectMatrix s t =
            (effectMatrix s t + effectMatrix (-s) (-t)) -
              effectMatrix s t := by rw [effectMatrix_complement]
        _ = effectMatrix (-s) (-t) := by abel
    rw [heq]
    exact effectMatrix_sign_posSemidef (-s) (-t) hs' ht'

noncomputable def qubitChoiceBehavior
    {X A Y : ℕ} (hA : 2 ≤ A)
    (choice : Fin Y → ValidBobEffect) :
    Behavior X A Y 2 :=
  bornRealBehavior bellState (qubitAliceEffects (X := X) hA)
    (qubitBobEffects (fun y => (choice y).val))

theorem qubitChoiceBehavior_quantum
    {X A Y : ℕ} (hA : 2 ≤ A)
    (choice : Fin Y → ValidBobEffect) :
    IsQuantum (qubitChoiceBehavior (X := X) hA choice) := by
  unfold qubitChoiceBehavior
  apply qubitBorn_quantum
  · intro y
    exact (choice y).posSemidef
  · intro y
    exact (choice y).complementPosSemidef

end QuantumBell
