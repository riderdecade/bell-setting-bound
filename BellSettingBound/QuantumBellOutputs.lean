import BellSettingBound.QuantumBellBlocks
/-!
Push a finite-dimensional quantum behavior along a map of Bob outputs.
The POVM effects over each fiber are summed, preserving the original
finite-dimensional Born model.
-/

namespace QuantumBell

open scoped ComplexOrder

def mapBobBehavior {X A Y B C : ℕ}
    (e : Fin B → Fin C) (p : Behavior X A Y B) :
    Behavior X A Y C :=
  fun x a y c => ∑ b : Fin B, if e b = c then p x a y b else 0

theorem mapBobBehavior_quantum
    {X A Y B C : ℕ}
    (e : Fin B → Fin C) (p : Behavior X A Y B)
    (hp : IsQuantum p) :
    IsQuantum (mapBobBehavior e p) := by
  classical
  obtain ⟨dA, dB, hdA, hdB, ρ, M, N,
    hρ, htrace, hM, hN, hMsum, hNsum, hborn⟩ := hp
  let N' : Fin Y → Fin C → Matrix (Fin dB) (Fin dB) ℂ :=
    fun y c => ∑ b : Fin B, if e b = c then N y b else 0
  refine ⟨dA, dB, hdA, hdB, ρ, M, N', hρ, htrace,
    hM, ?_, hMsum, ?_, ?_⟩
  · intro y c
    apply Matrix.posSemidef_sum Finset.univ
    intro b hb
    by_cases h : e b = c
    · simpa [N', h] using hN y b
    · simpa [N', h] using
        (Matrix.PosSemidef.zero :
          Matrix.PosSemidef (0 : Matrix (Fin dB) (Fin dB) ℂ))
  · intro y
    change (∑ c, ∑ b, if e b = c then N y b else 0) = 1
    rw [Finset.sum_comm]
    simp [hNsum y]
  · intro x a y c
    change (↑(∑ b : Fin B, if e b = c then p x a y b else 0) : ℂ) =
      Matrix.trace (ρ * Matrix.kronecker (M x a) (N' y c))
    have hk : Matrix.kronecker (M x a) (N' y c) =
        ∑ b : Fin B, if e b = c then
          Matrix.kronecker (M x a) (N y b) else 0 := by
      change Matrix.kronecker (M x a)
        (∑ b : Fin B, if e b = c then N y b else 0) = _
      rw [← kronecker_finset_sum_right]
      apply Finset.sum_congr rfl
      intro b hb
      split_ifs <;> simp
    rw [hk, ← trace_mul_finset_sum]
    simp only [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : e b = c
    · simp [h, hborn x a y b]
    · simp [h]

theorem mapBobBehavior_localOn
    {X A Y B C : ℕ}
    (e : Fin B → Fin C) (p : Behavior X A Y B)
    (S : Finset (Fin Y)) (hp : LocalOn p S) :
    LocalOn (mapBobBehavior e p) S := by
  classical
  obtain ⟨w, hw, hsum, hmodel⟩ := hp
  apply localOn_of_finite_strategy_model S (mapBobBehavior e p)
    (fun q : (Fin X → Fin A) × ({y : Fin Y // y ∈ S} → Fin B) =>
      w q.1 q.2) Prod.fst (fun q y => e (q.2 y))
  · intro q
    exact hw q.1 q.2
  · simpa only [Fintype.sum_prod_type] using hsum
  · intro x a y hy c
    change (∑ b : Fin B, if e b = c then p x a y b else 0) = _
    simp_rw [hmodel x a y hy]
    simp only [Fintype.sum_prod_type]
    calc
      (∑ b : Fin B, if e b = c then
        ∑ f, ∑ g, w f g *
          (if f x = a ∧ g ⟨y, hy⟩ = b then (1 : ℝ) else 0)
        else 0) =
          ∑ b : Fin B, ∑ f, ∑ g,
            if e b = c then w f g *
              (if f x = a ∧ g ⟨y, hy⟩ = b then (1 : ℝ) else 0)
            else 0 := by
              apply Finset.sum_congr rfl
              intro b _
              by_cases hb : e b = c <;> simp [hb]
      _ = ∑ f, ∑ g, ∑ b : Fin B,
            if e b = c then w f g *
              (if f x = a ∧ g ⟨y, hy⟩ = b then (1 : ℝ) else 0)
            else 0 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro f _
              rw [Finset.sum_comm]
      _ = ∑ f, ∑ g, w f g *
            (if f x = a ∧ e (g ⟨y, hy⟩) = c then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro f _
              apply Finset.sum_congr rfl
              intro g _
              by_cases hf : f x = a
              · simp only [hf, true_and, mul_ite, mul_one, mul_zero]
                calc
                  (∑ b : Fin B,
                    if e b = c then if g ⟨y, hy⟩ = b then w f g else 0 else 0) =
                      ∑ b : Fin B,
                        if b = g ⟨y, hy⟩ then
                          (if e (g ⟨y, hy⟩) = c then w f g else 0)
                        else 0 := by
                          apply Finset.sum_congr rfl
                          intro b _
                          by_cases hb : b = g ⟨y, hy⟩ <;>
                            simp [hb, eq_comm]
                  _ = _ := by simp
              · simp [hf]

theorem mapBobBehavior_comp
    {X A Y B C D : ℕ}
    (e : Fin B → Fin C) (r : Fin C → Fin D)
    (p : Behavior X A Y B) :
    mapBobBehavior r (mapBobBehavior e p) =
      mapBobBehavior (r ∘ e) p := by
  classical
  funext x a y d
  simp only [mapBobBehavior]
  calc
    (∑ c : Fin C, if r c = d then
      ∑ b : Fin B, if e b = c then p x a y b else 0 else 0) =
        ∑ c : Fin C, ∑ b : Fin B,
          if r c = d then if e b = c then p x a y b else 0 else 0 := by
            apply Finset.sum_congr rfl
            intro c _
            by_cases hc : r c = d <;> simp [hc]
    _ = ∑ b : Fin B, ∑ c : Fin C,
          if r c = d then if e b = c then p x a y b else 0 else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ b : Fin B, if (r ∘ e) b = d then p x a y b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      have ht (c : Fin C) :
          (if r c = d then if e b = c then p x a y b else 0 else 0) =
            if c = e b then
              (if r (e b) = d then p x a y b else 0) else 0 := by
        by_cases hc : c = e b
        · subst c
          simp
        · simp [hc, eq_comm]
      simp_rw [ht]
      simp [Function.comp_def]

theorem mapBobBehavior_leftInverse
    {X A Y B C : ℕ}
    (e : Fin B → Fin C) (r : Fin C → Fin B)
    (her : ∀ b, r (e b) = b)
    (p : Behavior X A Y B) :
    mapBobBehavior r (mapBobBehavior e p) = p := by
  rw [mapBobBehavior_comp]
  have hid : r ∘ e = id := funext her
  rw [hid]
  funext x a y b
  simp [mapBobBehavior, Finset.sum_ite_eq']

theorem mapBobBehavior_nonlocal
    {X A Y B C : ℕ}
    (e : Fin B → Fin C) (r : Fin C → Fin B)
    (her : ∀ b, r (e b) = b)
    (p : Behavior X A Y B) (hp : ¬ IsLocal p) :
    ¬ IsLocal (mapBobBehavior e p) := by
  intro hlocal
  have hcollapsed : IsLocal (mapBobBehavior r (mapBobBehavior e p)) :=
    mapBobBehavior_localOn r (mapBobBehavior e p) Finset.univ hlocal
  rw [mapBobBehavior_leftInverse e r her p] at hcollapsed
  exact hp hcollapsed

def embedBinaryBob {B : ℕ} (hB : 2 ≤ B) : Fin 2 → Fin B :=
  Fin.castLE hB

def collapseBinaryBob {B : ℕ} (hB : 2 ≤ B) : Fin B → Fin 2 :=
  fun b => if b = embedBinaryBob hB 1 then 1 else 0

theorem collapse_embedBinaryBob
    {B : ℕ} (hB : 2 ≤ B) (b : Fin 2) :
    collapseBinaryBob hB (embedBinaryBob hB b) = b := by
  fin_cases b <;> simp [collapseBinaryBob, embedBinaryBob]

theorem binaryBobExtension_quantum
    {X A Y B : ℕ} (hB : 2 ≤ B)
    (p : Behavior X A Y 2) (hp : IsQuantum p) :
    IsQuantum (mapBobBehavior (embedBinaryBob hB) p) :=
  mapBobBehavior_quantum _ p hp

theorem binaryBobExtension_localOn
    {X A Y B : ℕ} (hB : 2 ≤ B)
    (p : Behavior X A Y 2) (S : Finset (Fin Y))
    (hp : LocalOn p S) :
    LocalOn (mapBobBehavior (embedBinaryBob hB) p) S :=
  mapBobBehavior_localOn _ p S hp

theorem binaryBobExtension_nonlocal
    {X A Y B : ℕ} (hB : 2 ≤ B)
    (p : Behavior X A Y 2) (hp : ¬ IsLocal p) :
    ¬ IsLocal (mapBobBehavior (embedBinaryBob hB) p) :=
  mapBobBehavior_nonlocal (embedBinaryBob hB)
    (collapseBinaryBob hB) (collapse_embedBinaryBob hB) p hp

end QuantumBell
