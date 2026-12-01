/-!
Formalization of: "Dividing by 1 and 3"
Author: Joshua Christopher Ryan
DOI: https://doi.org/10.5281/zenodo.24432397
-/

section DividingByOneAndThree

/-- 1. Partial sum sequence `S_n = 1 - (1/10)^n` over `Rat` -/
def partialSum (n : Nat) : Rat :=
  1 - (1 / 10 : Rat) ^ n

/-- Residual accrual rate `1 - S_n = (1/10)^n` -/
def residual (n : Nat) : Rat :=
  1 - partialSum n

theorem residual_eq_ten_neg_pow (n : Nat) :
    residual n = (1 / 10 : Rat) ^ n := by
  unfold residual partialSum
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
      ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

/-- 2. Geometric series closed form `a / (1 - r) = 1 / 3` for `a = 3/10`, `r = 1/10` -/
theorem geometric_series_sum_eq_one_third :
    ((3 / 10 : Rat) / (1 - (1 / 10 : Rat))) = (1 / 3 : Rat) := by
  native_decide

/-- 3. Zero-residual identity: once `0.999...` converges to `1` (`d = 0`), it equals `1` -/
theorem zero_residual_identity (x : Rat) (h_dist_zero : 1 - x = 0) :
    x = 1 := by
  have h := congrArg (fun t => t + x) h_dist_zero
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h
  exact h.symm

/-- 4. Division preserving equality: `0.999... / 3 = 1 / 3` -/
theorem third_ellipses_extraction (x : Rat) (h_one : x = 1) :
    x / 3 = (1 / 3 : Rat) := by
  rw [h_one]

/-- 5. Reciprocal decimal cancellation: `9x = 3 -> 0.9x = 0.3 -> x = 0.3 / 0.9 = 1 / 3` -/
theorem reciprocal_decimal_cancellation :
    ((3 / 10 : Rat) / (9 / 10 : Rat)) = (1 / 3 : Rat) := by
  native_decide

theorem linear_reciprocal_extraction (x : Rat)
    (h_scaled : (9 / 10 : Rat) * x = (3 / 10 : Rat)) :
    x = (1 / 3 : Rat) := by
  have h_nine : (9 : Rat) * x = 3 := by
    have h10 := congrArg (fun t => (10 : Rat) * t) h_scaled
    rw [← Rat.mul_assoc] at h10
    have c1 : (10 : Rat) * (9 / 10 : Rat) = 9 := by native_decide
    have c2 : (10 : Rat) * (3 / 10 : Rat) = 3 := by native_decide
    rw [c1, c2] at h10
    exact h10
  have h_div := congrArg (fun t => (1 / 9 : Rat) * t) h_nine
  rw [← Rat.mul_assoc] at h_div
  have c3 : (1 / 9 : Rat) * (9 : Rat) = 1 := by native_decide
  have c4 : (1 / 9 : Rat) * (3 : Rat) = (1 / 3 : Rat) := by native_decide
  rw [c3, c4, Rat.one_mul] at h_div
  exact h_div

/-- 6. Nine-tenths times one-third scaling: `(9/10) * (1/3) = 0.2999... = 0.3` -/
theorem nine_tenths_third_scaling (y : Rat) (h_third : y = (1 / 3 : Rat)) :
    (9 / 10 : Rat) * y = (3 / 10 : Rat) := by
  rw [h_third]
  native_decide

end DividingByOneAndThree
