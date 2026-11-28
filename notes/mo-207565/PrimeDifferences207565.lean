import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Nonvanishing and infinitely many positive prime differences

Spinausore, assisted by Codex (gpt-6.2-sol).

These statements concern the differences in MathOverflow 207565. The bound
on the gaps between positive differences is a separate question.
-/

open Finset Function
open scoped fwdDiff

namespace PrimeDifferences207565

noncomputable section

private def primes (n : ℕ) : ℤ := Nat.nth Nat.Prime n

/-- The `k`-th forward difference of the primes at the first prime. -/
def d (k : ℕ) : ℤ :=
  ∑ i ∈ range (k + 1), (-1) ^ i * (k.choose i : ℤ) * primes (k - i)

private theorem forward_eq_d (k : ℕ) : (fwdDiff (1 : ℕ))^[k] primes 0 = d k := by
  rw [fwdDiff_iter_eq_sum_shift, d]
  rw [← sum_range_reflect (fun i => (-1 : ℤ) ^ i * (k.choose i : ℤ) * primes (k - i))]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := by simpa using hi
  simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Nat.add_sub_cancel]
  have hsub : k - (k - i) = i := by omega
  rw [hsub, Nat.choose_symm hik]
  rfl

private def residuePrimes (n : ℕ) : ZMod 2 := primes n

private def firstIndex (n : ℕ) : ZMod 2 := if n = 0 then 1 else 0

private theorem residuePrimes_succ (n : ℕ) : residuePrimes (n + 1) = 1 := by
  have hp := Nat.prime_nth_prime (n + 1)
  have hp₂ := Nat.add_two_le_nth_prime (n + 1)
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  change ((Nat.nth Nat.Prime (n + 1) : ℤ) : ZMod 2) = 1
  rw [hj]
  push_cast
  have ht : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [ht, zero_mul, zero_add]

private theorem firstDifference : fwdDiff 1 residuePrimes = firstIndex := by
  funext n
  cases n with
  | zero =>
      change residuePrimes (0 + 1) - residuePrimes 0 = 1
      rw [residuePrimes_succ]
      have hzero : residuePrimes 0 = 0 := by
        change ((Nat.nth Nat.Prime 0 : ℤ) : ZMod 2) = 0
        rw [Nat.nth_prime_zero_eq_two]
        exact ZMod.natCast_self 2
      rw [hzero, sub_zero]
  | succ n => simp [fwdDiff, firstIndex, residuePrimes_succ n, residuePrimes_succ (n + 1)]

private theorem firstIndex_fixed : fwdDiff 1 firstIndex = firstIndex := by
  funext n
  cases n with
  | zero => change 0 - 1 = (1 : ZMod 2); decide
  | succ n => simp [fwdDiff, firstIndex]

private theorem cast_forward (k n : ℕ) :
    (((fwdDiff (1 : ℕ))^[k] primes n : ℤ) : ZMod 2) =
      (fwdDiff (1 : ℕ))^[k] residuePrimes n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', fwdDiff, Int.cast_sub, ih]

/-- Every positive-order prime difference is congruent to one modulo two. -/
theorem d_cast_mod_two (k : ℕ) : ((d (k + 1) : ℤ) : ZMod 2) = 1 := by
  rw [← forward_eq_d, cast_forward]
  have h (j : ℕ) : (fwdDiff (1 : ℕ))^[j + 1] residuePrimes = firstIndex := by
    induction j with
    | zero => simpa using firstDifference
    | succ j ih => rw [Function.iterate_succ_apply', ih, firstIndex_fixed]
  rw [h k]
  simp [firstIndex]

theorem d_ne_zero (k : ℕ) (hk : 0 < k) : d k ≠ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  intro h
  have hcast := d_cast_mod_two j
  rw [h, Int.cast_zero] at hcast
  exact zero_ne_one hcast

private def EventuallyNegative (f : ℕ → ℤ) : Prop := ∃ N : ℕ, ∀ n ≥ N, f n ≤ -1

private theorem eventuallyNegative_of_difference {f : ℕ → ℤ}
    (h : EventuallyNegative (fwdDiff 1 f)) : EventuallyNegative f := by
  obtain ⟨N, hN⟩ := h
  have desc (k : ℕ) : f (N + k) ≤ f N - (k : ℤ) := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hd := hN (N + k) (by omega)
        change f (N + k + 1) - f (N + k) ≤ -1 at hd
        change f (N + k + 1) ≤ f N - ((k + 1 : ℕ) : ℤ)
        omega
  refine ⟨N + (f N).toNat + 1, fun n hn => ?_⟩
  have hd := desc (n - N)
  rw [Nat.add_sub_of_le (by omega : N ≤ n)] at hd
  omega

private theorem eventuallyNegative_of_iterate (k : ℕ) (f : ℕ → ℤ)
    (h : EventuallyNegative ((fwdDiff 1)^[k] f)) : EventuallyNegative f := by
  induction k with
  | zero => exact h
  | succ k ih =>
      apply ih
      apply eventuallyNegative_of_difference
      simpa only [Function.iterate_succ_apply'] using h

/-- The subsequence of positive prime differences is infinite. -/
theorem infinitelyManyPositiveDifferences : {k : ℕ | 0 < d k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  by_contra failure
  push Not at failure
  have hd (j : ℕ) : d (j + (N + 1)) ≤ -1 := by
    have hne := d_ne_zero (j + (N + 1)) (by omega)
    have hle : d (j + (N + 1)) ≤ 0 := le_of_not_gt fun hpos => by
      have hindex := failure (j + (N + 1)) hpos
      omega
    omega
  let f := (fwdDiff (1 : ℕ))^[N + 1] primes
  have hA (j : ℕ) : (fwdDiff (1 : ℕ))^[j] f 0 = d (j + (N + 1)) := by
    rw [← forward_eq_d, Function.iterate_add_apply]
  have hF : EventuallyNegative f := by
    refine ⟨0, fun n _ => ?_⟩
    have hn := shift_eq_sum_fwdDiff_iter (1 : ℕ) f n 0
    simp only [zero_add, nsmul_eq_mul, mul_one, hA] at hn
    change f n = _ at hn
    rw [hn, sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add]
    have hsum : ∑ j ∈ range n, (n.choose (j + 1) : ℤ) * d (j + 1 + (N + 1)) ≤ 0 := by
      apply sum_nonpos
      intro j _
      exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by have := hd (j + 1); omega)
    have hd₀ : d (N + 1) ≤ -1 := by simpa only [zero_add] using hd 0
    omega
  obtain ⟨M, hM⟩ := eventuallyNegative_of_iterate (N + 1) primes hF
  have hneg := hM M le_rfl
  unfold primes at hneg
  omega

end

end PrimeDifferences207565
