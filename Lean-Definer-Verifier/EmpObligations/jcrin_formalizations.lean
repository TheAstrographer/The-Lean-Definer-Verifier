import Init.Data.Rat.Lemmas

/-!
  JCRIN Core + Equivalency Theorem (Contrapositive form)

  • Core Infinitesimal Numberline definitions follow the Zenodo publication
    DOI: https://doi.org/10.5281/zenodo.24980343
    (the Equivalency Theorem is deliberately not part of that publication)

  • Equivalency / Contrapositive unity identity is developed in:
    https://github.com/TheAstrographer/Dividing-by-1-and-3
    – contrapositives.tex
    – reciprocal_halfs.py (numerical verification)

  (Pure Core Lean 4 — no Mathlib required)
-/

namespace JCRIN

/-! ### 1. Core JCRIN definitions (from Zenodo) -/

/-- Infinitesimal step size used in the JCRIN framework -/
def ε : Rat := 1 / 1000000000

/-- Main sequence -/
def y (n : Nat) : Rat := (n : Rat) * ε

/-- Complementary sequence -/
def x (n : Nat) : Rat := 1 - (n : Rat) * ε

/-! ### 2. Equivalency Theorem
     (developed as a contrapositive identity in Dividing-by-1-and-3)
-/

/--
  Equivalency Theorem (Contrapitive form)

  Direct boundary condition:
  “If state x exists, then the complement (1 - x) locks the field.”

  Algebraic contrapositive / unity identity:
    x + (1 - x) = 1
-/
theorem equivalency_contrapositive (a : Rat) : a + (1 - a) = 1 := by
  rw [Rat.add_comm, Rat.sub_add_cancel]

/-- Instantiation on the JCRIN complementary pair -/
theorem equivalency_x (n : Nat) : x n + (1 - x n) = 1 :=
  equivalency_contrapositive (x n)

theorem equivalency_y (n : Nat) : y n + (1 - y n) = 1 :=
  equivalency_contrapositive (y n)

/-- Combined statement -/
theorem equivalency_theorem (n : Nat) :
    (x n + (1 - x n) = 1) ∧ (y n + (1 - y n) = 1) :=
  ⟨equivalency_x n, equivalency_y n⟩

/-! ### 3. Normalization consequence (used in both frameworks) -/

theorem normalization_transfer (n : Nat) (k : Rat) :
    let φ := k * y n
    φ + k * (1 - y n) = k := by
  dsimp only
  calc k * y n + k * (1 - y n)
      = k * (y n + (1 - y n)) := by rw [← Rat.mul_add]
    _ = k * 1 := by rw [equivalency_y n]
    _ = k := Rat.mul_one k

end JCRIN
 
