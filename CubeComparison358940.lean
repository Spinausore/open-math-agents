import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact arithmetic for the ten-dimensional cube counterexample

Spinausore, assisted by Codex (gpt-6.2-sol).
This is the arithmetic step of the argument for MathOverflow 358940.
In the application, p is π and s is √2. Comparing both effective radii
to the ninetieth power gives the strict inequality below.
-/

theorem cubeComparison358940 (p s : ℝ) (hp : 0 < p) (hupper : p < 3.15) (hs : s ^ 2 = 2) :
    (945 * s / (p ^ 4 * 32)) ^ 10 < (120 / p ^ 5) ^ 9 := by
  have hroot : s ^ 10 = 32 := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, pow_mul, hs]
    norm_num
  have hp5 : p ^ 5 < (3.15 : ℝ) ^ 5 :=
    (pow_lt_pow_iff_left₀ hp.le (by norm_num) (by norm_num)).mpr hupper
  have hbound : (945 : ℝ) ^ 10 * p ^ 5 < 32 ^ 9 * 120 ^ 9 :=
    calc
      _ < (945 : ℝ) ^ 10 * (3.15 : ℝ) ^ 5 :=
        mul_lt_mul_of_pos_left hp5 (by norm_num)
      _ < _ := by norm_num
  calc
    (945 * s / (p ^ 4 * 32)) ^ 10 =
        (945 : ℝ) ^ 10 / (32 ^ 9 * p ^ 40) := by
      rw [div_pow, mul_pow 945, hroot]
      ring
    _ < (120 : ℝ) ^ 9 / p ^ 45 := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      calc
        _ = p ^ 40 * ((945 : ℝ) ^ 10 * p ^ 5) := by ring
        _ < p ^ 40 * (32 ^ 9 * 120 ^ 9) := mul_lt_mul_of_pos_left hbound (by positivity)
        _ = _ := by ring
    _ = (120 / p ^ 5) ^ 9 := by rw [div_pow]; ring

#print axioms cubeComparison358940
