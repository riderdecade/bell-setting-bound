import Std

/-!
Exact rational 2x2 matrix arithmetic from the qubit witness.
This is a necessary finite certificate, not the all-parameter Bell theorem.
-/

namespace QuantumBell

abbrev M2 := Rat × (Rat × (Rat × Rat))

def bellTerm (u v : M2) : Rat :=
  (u.1 * v.1 + u.2.1 * v.2.2.1 + u.2.2.1 * v.2.1 +
    u.2.2.2 * v.2.2.2) / 2

def coefficient (s t : Rat) : M2 := (s / 2, t / 2, t / 2, -s / 2)
def effect (s t : Rat) : M2 := (1 / 2 + s / 3, t / 3, t / 3, 1 / 2 - s / 3)
def determinant (m : M2) : Rat := m.1 * m.2.2.2 - m.2.1 * m.2.2.1

theorem rationalSingleton :
    bellTerm (coefficient 1 1) (effect 1 1) = 1 / 3 ∧
    bellTerm (coefficient 1 (-1)) (effect 1 (-1)) = 1 / 3 ∧
    bellTerm (coefficient (-1) 1) (effect (-1) 1) = 1 / 3 ∧
    bellTerm (coefficient (-1) (-1)) (effect (-1) (-1)) = 1 / 3 := by
  decide +kernel

theorem rationalDouble :
    bellTerm (1, 0, 0, 0) (1, 0, 0, 0) = 1 / 2 := by
  decide +kernel

theorem rationalNegative :
    bellTerm (coefficient (-1) 1) (effect 1 (-1)) = -1 / 3 ∧
    bellTerm (coefficient 1 1) (effect (-1) (-1)) = -1 / 3 := by
  decide +kernel

theorem rationalDet :
    determinant (effect 1 1) = 1 / 36 ∧
    determinant (effect 1 (-1)) = 1 / 36 ∧
    determinant (effect (-1) 1) = 1 / 36 ∧
    determinant (effect (-1) (-1)) = 1 / 36 := by
  decide +kernel

end QuantumBell
