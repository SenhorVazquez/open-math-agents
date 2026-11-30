/-
Erdos Problem 977, factorial variant.
Finite strict-above-two argument using Wilson reflection, prime-power spacing
and the binomial coefficient bound for a short prime interval.
The limit to infinity is a separate open problem.
-/

import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Wilson

open Finset Filter

namespace Erdos977Factorial

/-- For an explicit linear threshold, a factorial exceeds a fixed power. -/
theorem pow_lt_factorial_of_three_mul_le {B n : ℕ} (hn : 0 < n)
    (h : 3 * B ≤ n) : B ^ n < n.factorial := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hseries := Real.pow_div_factorial_le_exp (n : ℝ) hn0 n
  have he : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    simpa only [mul_one] using Real.exp_nat_mul 1 n
  have hlimit : (n : ℝ) ^ n < 3 ^ n * n.factorial := by
    apply (div_lt_iff₀ hfac).mp
    exact hseries.trans_lt (by
      rw [he]
      exact pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le hn.ne')
  have hB : (3 : ℝ) * B ≤ n := by exact_mod_cast h
  have hpower : (3 : ℝ) ^ n * (B : ℝ) ^ n ≤ (n : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hB _
  have hfinal : (B : ℝ) ^ n < n.factorial :=
    (mul_lt_mul_iff_of_pos_left (by positivity : (0 : ℝ) < 3 ^ n)).1 (hpower.trans_lt hlimit)
  exact_mod_cast hfinal

/-- Every nonunit divisor of n!+1 exceeds n. -/
theorem lt_of_dvd_factorial_add_one {n d : ℕ} (hd : 1 < d)
    (h : d ∣ n.factorial + 1) : n < d := by
  by_contra! hle
  have hfac := Nat.dvd_factorial (by omega : 0 < d) hle
  have hunit : d ∣ 1 := (Nat.dvd_add_iff_right hfac).mpr h
  exact hd.not_ge (Nat.dvd_one.mp hunit).le

/-- A shared divisor of shifted factorials divides the factorial quotient minus one. -/
theorem divisor_le_factorial_quotient_sub_one {q a b : ℕ}
    (ha : 0 < a) (hab : a < b) (hda : q ∣ a.factorial + 1)
    (hdb : q ∣ b.factorial + 1) :
    q ≤ (a + 1).ascFactorial (b - a) - 1 := by
  let c := (a + 1).ascFactorial (b - a)
  have hProd : a.factorial * c = b.factorial := by
    simpa only [c, Nat.add_sub_of_le hab.le] using Nat.factorial_mul_ascFactorial a (b - a)
  have hc : 1 < c := by
    exact (Nat.one_lt_pow (by omega : b - a ≠ 0) (by omega : 1 < a + 1)).trans_le
      (Nat.pow_succ_le_ascFactorial (a + 1) (b - a))
  have hd : q ∣ (a.factorial + 1) * c := dvd_mul_of_dvd_left hda _
  rw [add_mul, hProd, one_mul, show b.factorial + c = (b.factorial + 1) + (c - 1) by omega] at hd
  exact Nat.le_of_dvd (by omega) ((Nat.dvd_add_iff_right hdb).mpr hd)

/-- If two indices smaller than p share a divisor p^k, their gap exceeds k. -/
theorem exponent_lt_gap_of_shared_power {p k a b : ℕ} (ha : 0 < a)
    (hab : a < b) (hbp : b < p) (hda : p ^ k ∣ a.factorial + 1)
    (hdb : p ^ k ∣ b.factorial + 1) : k < b - a := by
  have hc := divisor_le_factorial_quotient_sub_one ha hab hda hdb
  have hUpper : (a + 1).ascFactorial (b - a) ≤ b ^ (b - a) := by
    simpa only [Nat.add_sub_of_le hab.le] using Nat.ascFactorial_le_pow_add a (b - a)
  have hlt : b ^ (b - a) < p ^ (b - a) := Nat.pow_lt_pow_left hbp (by omega)
  have hkey : p ^ k < p ^ (b - a) := hc.trans_lt ((Nat.sub_le _ _).trans_lt (hUpper.trans_lt hlt))
  by_contra! hn
  exact hkey.not_ge (Nat.pow_le_pow_right (by omega : 0 < p) hn)

/-- A fixed prime power can hit at most one index in each block of length k+1
below the prime. This gives a packing bound on any finite set of hits. -/
theorem card_factorials_with_shared_power {p k L U : ℕ} (s : Finset ℕ)
    (hL : 0 < L) (hU : U < p)
    (hInterval : ∀ n ∈ s, L ≤ n ∧ n ≤ U)
    (hDiv : ∀ n ∈ s, p ^ k ∣ n.factorial + 1) :
    s.card ≤ (U - L) / (k + 1) + 1 := by
  let f (n : ℕ) := (n - L) / (k + 1)
  have hMaps : Set.MapsTo f (↑s : Set ℕ) (↑(range ((U - L) / (k + 1) + 1)) : Set ℕ) := by
    intro n hn
    have hle : n ≤ U := (hInterval n hn).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hle _)))
  have no_order (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) (he : f a = f b) : ¬ a < b := by
    intro hab
    have hGap := exponent_lt_gap_of_shared_power (hL.trans_le (hInterval a ha).1) hab
      ((hInterval b hb).2.trans_lt hU) (hDiv a ha) (hDiv b hb)
    have hA := (hInterval a ha).1
    have hB := (hInterval b hb).1
    have har := Nat.mod_add_div (a - L) (k + 1)
    have hbr := Nat.mod_add_div (b - L) (k + 1)
    have hmod : (b - L) % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    change (a - L) / (k + 1) = (b - L) / (k + 1) at he
    rw [he] at har
    omega
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro a ha b hb he
    exact le_antisymm (le_of_not_gt (no_order b a hb ha he.symm)) (le_of_not_gt (no_order a b ha hb he))
  simpa only [card_range] using card_le_card_of_injOn f hMaps hinj

end Erdos977Factorial

namespace Erdos977FactorialReflection

/-- Wilson's theorem in a form that reflects a factorial to the opposite
index modulo a prime, as in Erdős and Stewart (1976), equation (5). -/
private theorem wilson_product_cast {p : ℕ} (hp : p.Prime) (n d : ℕ)
    (h : p = n + 1 + d) :
    (n.factorial : ZMod p) * ((-1 : ZMod p) ^ d * (d.factorial : ZMod p)) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  induction d generalizing n with
  | zero =>
    have he : p - 1 = n := by omega
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one, he] using
      ZMod.wilsons_lemma p
  | succ d ih =>
    have hPrev := ih (n + 1) (by omega)
    have hcast : ((n + 1 : ℕ) : ZMod p) = -((d + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show n + 1 + (d + 1) = p by omega, ZMod.natCast_self]
    rw [Nat.factorial_succ, Nat.cast_mul, hcast] at hPrev
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    linear_combination hPrev

theorem reflected_factorial_cast {n p d : ℕ} (hp : p.Prime)
    (hd : p ∣ n.factorial + 1) (he : p = n + 1 + d) :
    (d.factorial : ZMod p) = (-1 : ZMod p) ^ d := by
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_one] at hzero
  have hw := wilson_product_cast hp n d he
  rw [eq_neg_of_add_eq_zero_left hzero] at hw
  have hsign : ((-1 : ZMod p) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm d 2, pow_mul]
    simp
  have hunit : (-1 : ZMod p) ^ d * (d.factorial : ZMod p) = 1 := by
    linear_combination -hw
  linear_combination ((-1 : ZMod p) ^ d) * hunit - (d.factorial : ZMod p) * hsign

end Erdos977FactorialReflection


open Finset Filter
open scoped BigOperators

namespace Erdos977FactorialLargeRatio

open Erdos977Factorial Erdos977FactorialReflection

private theorem sum_div_two_power (w h : ℕ) :
    (∑ j ∈ range (2 ^ h), w / (j + 1)) ≤ (h + 1) * w := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add]
    have hTail : (∑ j ∈ range (2 ^ h), w / (2 ^ h + j + 1)) ≤ w := by
      calc
        _ ≤ ∑ _j ∈ range (2 ^ h), w / 2 ^ h := by
          refine sum_le_sum (fun j _ => ?_)
          exact Nat.div_le_div_left (by omega) (by positivity)
        _ = 2 ^ h * (w / 2 ^ h) := by simp
        _ ≤ w := Nat.mul_div_le _ _
    have hBound := Nat.add_le_add ih hTail
    convert hBound using 1
    rw [Nat.add_mul, one_mul]

private theorem factorization_le_index {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hnp : n < p) :
    (n.factorial + 1).factorization p ≤ n := by
  let c := n.factorial + 1
  have hc : c ≠ 0 := by simp [c]
  have hcp : 0 < c := Nat.pos_of_ne_zero hc
  have hd : p ^ c.factorization p ∣ c := (hp.pow_dvd_iff_le_factorization hc).2 le_rfl
  have hfac := Nat.factorial_le_pow n
  have ht := Nat.pow_lt_pow_left hnp hn.ne'
  have hcPow : c ≤ p ^ n := by dsimp [c]; omega
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp ((Nat.le_of_dvd hcp hd).trans hcPow)

/-- The cumulative valuation is bounded by summing the spacing bounds
over the exponent levels. This is the finite harmonic-sum argument. -/
theorem factorial_product_factorization_le {s : Finset ℕ} {p L U H : ℕ}
    (hp : p.Prime) (hL : 0 < L) (hU : U < p) (hPow : U ≤ 2 ^ H)
    (hInterval : ∀ n ∈ s, L ≤ n ∧ n ≤ U) :
    (∏ n ∈ s, (n.factorial + 1)).factorization p ≤ U + (H + 1) * (U - L) := by
  classical
  let C (n : ℕ) := n.factorial + 1
  let w := U - L
  let S (j : ℕ) := s.filter (fun n => p ^ (j + 1) ∣ C n)
  have hnon (n : ℕ) (hn : n ∈ s) : C n ≠ 0 := by simp [C]
  have hV (n : ℕ) (hn : n ∈ s) : (C n).factorization p ≤ U :=
    (factorization_le_index hp (hL.trans_le (hInterval n hn).1)
      ((hInterval n hn).2.trans_lt hU)).trans (hInterval n hn).2
  have hSignal (n : ℕ) (hn : n ∈ s) :
      (∑ j ∈ range U, if p ^ (j + 1) ∣ C n then 1 else 0) = (C n).factorization p := by
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
    have hEq : (range U).filter (fun j => p ^ (j + 1) ∣ C n) =
        range ((C n).factorization p) := by
      ext j
      simp only [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization (hnon n hn)]
      have hb := hV n hn
      omega
    rw [hEq, card_range]
  have hLevels : (∑ n ∈ s, (C n).factorization p) = ∑ j ∈ range U, (S j).card := by
    calc
      _ = ∑ n ∈ s, ∑ j ∈ range U, if p ^ (j + 1) ∣ C n then 1 else 0 :=
        sum_congr rfl (fun n hn => (hSignal n hn).symm)
      _ = ∑ j ∈ range U, ∑ n ∈ s, if p ^ (j + 1) ∣ C n then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
  have hCount (j : ℕ) : (S j).card ≤ w / (j + 1) + 1 := by
    have h := card_factorials_with_shared_power (S j) hL hU
      (fun n hn => hInterval n (mem_filter.mp hn).1)
      (fun n hn => (mem_filter.mp hn).2)
    exact h.trans (Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) _)
  change (∏ n ∈ s, C n).factorization p ≤ U + (H + 1) * w
  rw [Nat.factorization_prod_apply hnon, hLevels]
  calc
    _ ≤ ∑ j ∈ range U, (w / (j + 1) + 1) := sum_le_sum (fun j _ => hCount j)
    _ = (∑ j ∈ range U, w / (j + 1)) + U := by rw [sum_add_distrib]; simp
    _ ≤ (∑ j ∈ range (2 ^ H), w / (j + 1)) + U :=
      Nat.add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono hPow) (fun _ _ _ => Nat.zero_le _)) _
    _ ≤ _ := by have := sum_div_two_power w H; omega

/-- Products of primes just above the left endpoint divide its local binomial coefficient. -/
theorem prime_interval_product_dvd_choose (A B : ℕ) (hBA : B ≤ A) :
    (∏ p ∈ (Ioc A (A + B)).filter Nat.Prime, p) ∣ (A + B).choose B := by
  classical
  refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq hpq => ?_) (fun p hp => ?_)
  · exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).2 hpq)
  · obtain ⟨h, hprime⟩ := mem_filter.mp hp
    obtain ⟨hLow, hHigh⟩ := mem_Ioc.mp h
    have hd := Nat.dvd_factorial hprime.pos hHigh
    rw [← Nat.choose_mul_factorial_mul_factorial (by omega : B ≤ A + B), Nat.add_sub_cancel] at hd
    exact (hprime.dvd_mul.mp ((hprime.dvd_mul.mp hd).resolve_right
      (fun h => hLow.not_ge (hprime.dvd_factorial.mp h)))).resolve_right
        (fun h => (hBA.trans_lt hLow).not_ge (hprime.dvd_factorial.mp h))

private theorem narrow_prime_product_le (x : ℕ) (hx : 0 < x) :
    (∏ p ∈ (Ioc (511 * x) (516 * x)).filter Nat.Prime, p) ≤ 2 ^ (50 * x) := by
  have hDvd := prime_interval_product_dvd_choose (511 * x) (5 * x) (by omega)
  rw [show 511 * x + 5 * x = 516 * x by omega] at hDvd
  have hChoose : 0 < (516 * x).choose (5 * x) := Nat.choose_pos (by omega)
  have hFact : x ^ (5 * x) ≤ (5 * x).factorial :=
    (pow_lt_factorial_of_three_mul_le (by omega) (by omega)).le
  have hBound : (516 * x).choose (5 * x) ≤ 516 ^ (5 * x) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hx : 0 < x ^ (5 * x))
    calc
      (516 * x).choose (5 * x) * x ^ (5 * x) ≤
          (516 * x).choose (5 * x) * (5 * x).factorial := Nat.mul_le_mul_left _ hFact
      _ = (516 * x).descFactorial (5 * x) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      _ ≤ (516 * x) ^ (5 * x) := Nat.descFactorial_le_pow _ _
      _ = 516 ^ (5 * x) * x ^ (5 * x) := by rw [mul_pow]
  calc
    _ ≤ (516 * x).choose (5 * x) := Nat.le_of_dvd hChoose hDvd
    _ ≤ 516 ^ (5 * x) := hBound
    _ ≤ (2 ^ 10) ^ (5 * x) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul]; congr 1; omega

private theorem succ_le_two_pow (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    omega

private theorem exponent_product_eq {t x y : ℕ} (h : x = 2 * y) :
    (50 * x) * (2 * t * x) = (100 * t * 2) * (x * y) := by
  rw [h]
  ring

private theorem prime_divides_reflected_of_odd {n p d : ℕ} (hp : p.Prime)
    (hTwo : 2 < p) (hn : Odd n) (hd : p ∣ n.factorial + 1) (he : p = n + 1 + d) :
    Odd d ∧ p ∣ d.factorial + 1 := by
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hdOdd : Odd d := Nat.odd_iff.mpr (by
    have hn' := Nat.odd_iff.mp hn
    have hp' := Nat.odd_iff.mp hpOdd
    omega)
  refine ⟨hdOdd, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  have hcast := reflected_factorial_cast hp hd he
  rw [hdOdd.neg_one_pow] at hcast
  rw [Nat.cast_add, hcast, Nat.cast_one, neg_add_cancel]

/-- A purely finite form of the strict-above-two estimate. The comparison
constant is 513/256. For a prescribed M, the upper bound here is explicit. -/
theorem exists_odd_large_ratio (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ n ≤ 516 * 2 ^ (2048 + M + M.factorial + 1) ∧ Odd n ∧
      513 * n < 256 * Nat.maxPrimeFac (n.factorial + 1) := by
  classical
  by_contra hNo
  let t := 2048 + M + M.factorial
  let x := 2 ^ (t + 1)
  let L := 256 * x
  let U := 257 * x
  let s := (range (2 ^ t)).image (fun j => L + 2 * j + 1)
  let T := (Ioc (511 * x) (516 * x)).filter Nat.Prime
  let W := ∏ n ∈ s, (n.factorial + 1)
  have ht : 2048 ≤ t := by dsimp [t]; omega
  have hx : 0 < x := by dsimp [x]; positivity
  have hxMul : x = 2 * (2 ^ t) := by simp [x, pow_succ, Nat.mul_comm]
  have hM : M ≤ x := by
    have h := succ_le_two_pow (t + 1)
    change t + 1 + 1 ≤ x at h
    dsimp [t] at h
    omega
  have hMFact : M.factorial + 1 ≤ x := by
    have h := succ_le_two_pow (t + 1)
    change t + 1 + 1 ≤ x at h
    dsimp [t] at h
    omega
  have hBounds (n : ℕ) (hn : n ∈ s) : L ≤ n ∧ n ≤ U ∧ Odd n := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    have hjt := mem_range.mp hj
    refine ⟨by omega, ?_, ⟨128 * x + j, ?_⟩⟩
    · dsimp [L, U]
      omega
    · dsimp [L]
      omega
  have hcard : s.card = 2 ^ t := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      change L + 2 * a + 1 = L + 2 * b + 1 at hab
      omega), Finset.card_range]
  have hCap (n : ℕ) (hn : M ≤ n) (hu : n ≤ 516 * x) (ho : Odd n) :
      256 * Nat.maxPrimeFac (n.factorial + 1) ≤ 513 * n := by
    by_contra! h
    exact hNo ⟨n, hn, hu, ho, h⟩
  have hW0 : W ≠ 0 := by
    dsimp only [W]
    exact Finset.prod_ne_zero_iff.mpr (fun n _ => by positivity)
  have hWindow : W.primeFactors ⊆ T := by
    intro p hp
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hDiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ ∏ n ∈ s, (n.factorial + 1) at hDiv
    obtain ⟨n, hn, hpn⟩ := (hPrime.prime.dvd_finsetProd_iff (fun n : ℕ => n.factorial + 1)).mp hDiv
    obtain ⟨hnL, hnU, hnOdd⟩ := hBounds n hn
    have hnLo : 256 * x ≤ n := hnL
    have hnHi : n ≤ 257 * x := hnU
    have hnp : n < p := lt_of_dvd_factorial_add_one hPrime.one_lt hpn
    have hpLe := Nat.le_maxPrimeFac (by positivity : n.factorial + 1 ≠ 0) hPrime hpn
    have hUp := (Nat.mul_le_mul_left 256 hpLe).trans
      (hCap n (by omega) (by omega) hnOdd)
    have hpHi : p ≤ 516 * x := by omega
    let d := p - (n + 1)
    have hEq : p = n + 1 + d := by dsimp [d]; omega
    obtain ⟨hdOdd, hdDiv⟩ := prime_divides_reflected_of_odd hPrime (by omega) hnOdd hpn hEq
    have hdM : M ≤ d := by
      by_contra! h
      have hpBound := Nat.le_of_dvd (by positivity : 0 < d.factorial + 1) hdDiv
      have hfact := Nat.factorial_le h.le
      omega
    have hReflected := (Nat.mul_le_mul_left 256
      (Nat.le_maxPrimeFac (by positivity : d.factorial + 1 ≠ 0) hPrime hdDiv)).trans
        (hCap d hdM (by omega) hdOdd)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hpHi⟩, hPrime⟩
  have hExp (p : ℕ) (hp : p ∈ W.primeFactors) : W.factorization p ≤ 2 * t * x := by
    have hpL := (mem_Ioc.mp (mem_filter.mp (hWindow hp)).1).1
    have hpU : U < p := by dsimp [U]; omega
    have hPow : U ≤ 2 ^ (t + 10) := by
      calc
        U ≤ (2 ^ 9) * x := Nat.mul_le_mul_right x (by decide)
        _ = _ := by
          change (2 : ℕ) ^ 9 * 2 ^ (t + 1) = 2 ^ (t + 10)
          rw [← pow_add]; congr 1; omega
    have h := factorial_product_factorization_le (Nat.prime_of_mem_primeFactors hp)
      (by dsimp [L]; omega : 0 < L) hpU hPow
      (fun n hn => ⟨(hBounds n hn).1, (hBounds n hn).2.1⟩)
    change W.factorization p ≤ U + (t + 10 + 1) * (U - L) at h
    have hw : U - L = x := by dsimp [U, L]; omega
    calc
      _ ≤ U + (t + 10 + 1) * (U - L) := h
      _ = (t + 268) * x := by
        rw [hw]
        change 257 * x + (t + 10 + 1) * x = _
        rw [← add_mul]
        congr 1
        omega
      _ ≤ (2 * t) * x := Nat.mul_le_mul_right _ (by omega)
  have hRad : (∏ p ∈ W.primeFactors, p) ≤ 2 ^ (50 * x) :=
    (Finset.prod_le_prod_of_subset_of_one_le' hWindow
      (fun p hp _ => (mem_filter.mp hp).2.one_le)).trans (narrow_prime_product_le x hx)
  have hWHigh : W ≤ 2 ^ ((50 * x) * (2 * t * x)) := by
    rw [pow_mul]
    calc
      W = ∏ p ∈ W.primeFactors, p ^ W.factorization p := Nat.prod_primeFactors_pow_factorization hW0
      _ ≤ ∏ p ∈ W.primeFactors, p ^ (2 * t * x) :=
        prod_le_prod' (fun p hp =>
          Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hExp p hp))
      _ = (∏ p ∈ W.primeFactors, p) ^ (2 * t * x) := by rw [Finset.prod_pow]
      _ ≤ _ := Nat.pow_le_pow_left hRad _
  have hWLow : (x ^ (256 * x)) ^ (2 ^ t) ≤ W := by
    rw [← hcard, ← Finset.prod_const]
    dsimp only [W]
    refine prod_le_prod' (fun n hn => ?_)
    have hnL : 256 * x ≤ n := (hBounds n hn).1
    exact (Nat.pow_le_pow_right hx hnL).trans
      (((pow_lt_factorial_of_three_mul_le (by omega : 0 < n) (by omega : 3 * x ≤ n)).le).trans
        (Nat.le_succ _))
  have hLower : (2 : ℕ) ^ ((t + 1) * (256 * x) * (2 ^ t)) ≤ W := by
    rw [pow_mul, pow_mul]
    exact hWLow
  have hSame : (50 * x) * (2 * t * x) = (100 * t * 2) * (x * 2 ^ t) := exponent_product_eq hxMul
  have hLt : (50 * x) * (2 * t * x) < (t + 1) * (256 * x) * (2 ^ t) := by
    rw [hSame]
    calc
      _ < ((t + 1) * 256) * (x * 2 ^ t) :=
        Nat.mul_lt_mul_of_pos_right (by omega : 100 * t * 2 < (t + 1) * 256) (by positivity)
      _ = _ := by ring
  exact hLt.not_ge ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hLower.trans hWHigh))

theorem frequently_odd_large_ratio :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ 513 * n < 256 * Nat.maxPrimeFac (n.factorial + 1) := by
  apply frequently_atTop.mpr
  intro M
  obtain ⟨n, hn, _, hOdd, hRatio⟩ := exists_odd_large_ratio M
  exact ⟨n, hn, hOdd, hRatio⟩

/-- The ordinary real ratio exceeds 2+1/256 for arbitrarily large odd indices. -/
theorem frequently_odd_real_ratio :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ 2 + (1 : ℝ) / 256 <
      (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n := by
  apply frequently_odd_large_ratio.mono
  intro n h
  obtain ⟨ho, hRatio⟩ := h
  have hn : 0 < n := by have := Nat.odd_iff.mp ho; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCast : (513 : ℝ) * n < 256 * (Nat.maxPrimeFac (n.factorial + 1) : ℝ) := by
    exact_mod_cast hRatio
  refine ⟨ho, (lt_div_iff₀ hnR).mpr ?_⟩
  apply (mul_lt_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 256)).1
  calc
    256 * ((2 + (1 : ℝ) / 256) * n) = 513 * n := by ring
    _ < _ := hCast

#print axioms Erdos977FactorialLargeRatio.frequently_odd_real_ratio
#print axioms Erdos977FactorialLargeRatio.exists_odd_large_ratio
#print axioms Erdos977FactorialLargeRatio.frequently_odd_large_ratio
#print axioms Erdos977FactorialLargeRatio.factorial_product_factorization_le
#print axioms Erdos977FactorialLargeRatio.prime_interval_product_dvd_choose

end Erdos977FactorialLargeRatio

