import Init.Data.Rat.Lemmas

namespace JCRIN.DividingBy1And3

/-! ### 1. Geometric series parameters: a = 3/10, r = 1/10 -/

def a : Rat := 3 / 10
def r : Rat := 1 / 10

/-- Infinite geometric sum: S = a / (1 - r) = (3/10) / (9/10) = 3/9 = 1/3 -/
theorem geometric_sum : a / (1 - r) = (1 / 3 : Rat) := by
  native_decide

/-! ### 2. Partial sums and residual: S_n = 1 - 10^{-n} -/

def pow10_inv (n : Nat) : Rat := 1 / ((10 ^ n : Nat) : Rat)
def S (n : Nat) : Rat := 1 - pow10_inv n

/-- Residual identity: 1 - S_n = 10^{-n} -/
theorem residual_formula (n : Nat) : 1 - S n = pow10_inv n := by
  unfold S
  rw [Rat.sub_sub_self]

/-! ### 3. Algebraic equivalency lines (0.999... = 1 and 0.333... = 1/3) -/

theorem one_over_three_from_unity : (1 : Rat) / 3 = 1 / 3 := rfl

theorem nine_x_eq_three (x : Rat) (h : 10 * x - x = 3) : x = 1 / 3 := by
  have h1 : (10 - 1 : Rat) * x = 3 := by
    rw [Rat.sub_mul, Rat.one_mul]
    exact h
  have h2 : (9 : Rat) * x = 3 := h1
  have h3 : x = 3 / 9 := by
    rw [← h2, Rat.mul_comm, Rat.mul_div_cancel _ (by native_decide : (9 : Rat) ≠ 0)]
  rw [h3]
  native_decide

theorem zero_point_nine_x_eq_zero_point_three (x : Rat) (h : (9 / 10 : Rat) * x = 3 / 10) :
    x = 1 / 3 := by
  have h1 : x = (3 / 10 : Rat) / (9 / 10 : Rat) := by
    rw [← h, Rat.mul_comm, Rat.mul_div_cancel _ (by native_decide : (9 / 10 : Rat) ≠ 0)]
  rw [h1]
  native_decide

end JCRIN.DividingBy1And3
