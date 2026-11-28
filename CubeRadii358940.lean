import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radius comparison for MathOverflow 358940

Spinausore, assisted by Codex (gpt-6.2-sol).

This file checks the nine- and ten-dimensional unit ball volumes and the
strict numerical comparison. The geometric input about hyperplane sections of
the cube is Keith Ball's cube-slicing theorem, stated in the companion note.
-/

open MeasureTheory

namespace CubeRadii358940

noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

theorem unitBallVolume_nine : unitBallVolume 9 = Real.pi ^ 4 * 32 / 945 := by
  unfold unitBallVolume
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 4) (by simp)]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.doubleFactorial]

theorem unitBallVolume_ten : unitBallVolume 10 = Real.pi ^ 5 / 120 := by
  unfold unitBallVolume
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 5) (by simp)]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]

private theorem products :
    (945 * Real.sqrt 2 / (Real.pi ^ 4 * 32)) ^ 10 <
      (120 / Real.pi ^ 5) ^ 9 := by
  have hroot : (Real.sqrt 2) ^ 10 = 32 := by
    rw [show 10 = 2 * 5 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpi : Real.pi ^ 5 < (3.15 : ℝ) ^ 5 :=
    (pow_lt_pow_iff_left₀ Real.pi_nonneg (by norm_num) (by norm_num)).mpr Real.pi_lt_d2
  have hbound : (945 : ℝ) ^ 10 * Real.pi ^ 5 < 32 ^ 9 * 120 ^ 9 :=
    calc
      _ < (945 : ℝ) ^ 10 * (3.15 : ℝ) ^ 5 :=
        mul_lt_mul_of_pos_left hpi (by norm_num)
      _ < _ := by norm_num
  calc
    _ = (945 : ℝ) ^ 10 / (32 ^ 9 * Real.pi ^ 40) := by
      rw [div_pow, mul_pow 945, hroot]
      ring
    _ < (120 : ℝ) ^ 9 / Real.pi ^ 45 := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      calc
        _ = Real.pi ^ 40 * ((945 : ℝ) ^ 10 * Real.pi ^ 5) := by ring
        _ < Real.pi ^ 40 * (32 ^ 9 * 120 ^ 9) :=
          mul_lt_mul_of_pos_left hbound (by positivity)
        _ = _ := by ring
    _ = _ := by rw [div_pow]; ring

theorem maximalSliceRadius_lt_cubeRadius :
    (Real.sqrt 2 / unitBallVolume 9) ^ ((1 : ℝ) / 9) <
      (1 / unitBallVolume 10) ^ ((1 : ℝ) / 10) := by
  rw [unitBallVolume_nine, unitBallVolume_ten]
  have h9 : Real.sqrt 2 / (Real.pi ^ 4 * 32 / 945) =
      945 * Real.sqrt 2 / (Real.pi ^ 4 * 32) := by ring
  have h10 : (1 : ℝ) / (Real.pi ^ 5 / 120) = 120 / Real.pi ^ 5 := by ring
  rw [h9, h10]
  apply lt_of_pow_lt_pow_left₀ 90 (by positivity)
  rw [← Real.rpow_natCast _ 90, ← Real.rpow_natCast _ 90,
    ← Real.rpow_mul (by positivity : 0 ≤ 945 * Real.sqrt 2 / (Real.pi ^ 4 * 32)),
    ← Real.rpow_mul (by positivity : 0 ≤ 120 / Real.pi ^ 5)]
  rw [show (1 : ℝ) / 9 * (90 : ℕ) = (10 : ℕ) by norm_num,
    show (1 : ℝ) / 10 * (90 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast,
    Real.rpow_natCast]
  exact products

end CubeRadii358940
