import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich
/-
Compatibility lemmas from Mathlib revision bce3fc3a37ff1790b2e3b0ccf8f941053aefde19.
Copyright (c) 2026 Michael Stoll. All rights reserved.
Copyright (c) 2025 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license, https://www.apache.org/licenses/LICENSE-2.0.
The proofs below are separated from their original files to support the
Mathlib revision pinned by Formal Conjectures.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace WeierstrassCurve.Affine

variable {R F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]

/-- The explicit formula for the `x`-coordinate of `P + Q` when `P ≠ ±Q`. -/
lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]

/-!
### Some statements about the numerator and denominator of the x-coordinate of 2*P

We add the explicit formula for the duplication map on the `x`-coordinate here
(see `WeierstrassCurve.Affine.addX_self_of_Y_ne` below)
even though this duplicates a small part of the theory of division polynomials.
In this way, we avoid importing all the division polynomial machinery.
We keep the associated API light-weight.
-/

/-- The polynomial on the left is the denominator of the rational expression for the `x`-coordinate
of twice the point `(x, y)`. This is the same as `W'.Ψ₂Sq` evaluated at `x`.
The statement corresponds to `W'.C_Ψ₂Sq` after evaluation (but note that `C_Ψ₂Sq`
is not available in this file). -/
lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

/-- The denominator in the rational expression for the `x`-coordinate of twice the point `(x, y)`
vanishes if and only if the point is equal to its negative. -/
lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

omit [DecidableEq F] in
/-- If `(x, y)` is a nonsingular point on `W` in affine coordinates, then the `x`-coordinate
of its double is well-defined as a point on the projective line: in the corresponding rational
expression, at least one of the numerator and denominator does not vanish. -/
lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner

/-- The explicit duplication formula for the `x`-coordinate when `2*P ≠ 0`. -/
lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

namespace Point

/-- We give an explicit expression for `xRep` of `P + P` when `2*P ≠ 0`. -/
lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

/-- We give an explicit expression for `xRep` of `P + P` when `P ≠ 0` and `2*P = 0`. -/
lemma xRep_add_self_of_Y_eq {x y : F} (h : W.Nonsingular x y) (hn : y = W.negY x y) :
    (some x y h + some x y h).xRep = ![1, 0] := by
  simp only [add_self_of_Y_eq hn, xRep_zero]

/-- We give an explicit expression for `xRep` of `P + Q` when `P ≠ ±Q`. -/
lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

/-- We give an explicit expression for `xRep` of `P - Q` when `P ≠ ±Q`. -/
lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]

end Point

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

open MvPolynomial

variable {R : Type*} [CommRing R] {W' : Affine R}

open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}

/- The explicit evaluation of `addSubMap` on `sym2x` of two nonzero points. -/
lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

/- The explicit evaluation of `addSubMap` on `sym2x` of two equal nonzero points.
The result involves the numerator and denominator of the duplication map on `x`-coordinates. -/
lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

/- This lemma can be deduced easily from the more general result that follows (it is used in its
proof for the special case `P = Q`), so can be private. -/
private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩

/-- `sym2x (P + Q) (P - Q)` is equal, up to scaling by a nonzero constant, to `addSubMap W`
applied to `sym2x P Q`. -/
lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x, mul_comm, add_comm] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    -- The following relations are needed for the `grobner` calls below.
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Field

end WeierstrassCurve.Affine.Point


open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace BSDProjectiveMultiplication

variable {F : Type*} [Field F]

private structure Leading (p : F[X]) (d : ℕ) (a : F) : Prop where
  bound : p.natDegree ≤ d
  coeff : p.coeff d = a

private theorem Leading.mul {p q : F[X]} {d e : ℕ} {a b : F}
    (hp : Leading p d a) (hq : Leading q e b) : Leading (p * q) (d + e) (a * b) :=
  ⟨natDegree_mul_le_of_le hp.bound hq.bound, by
    rw [coeff_mul_add_eq_of_natDegree_le hp.bound hq.bound, hp.coeff, hq.coeff]⟩

private theorem Leading.add {p q : F[X]} {d : ℕ} {a b : F}
    (hp : Leading p d a) (hq : Leading q d b) : Leading (p + q) d (a + b) :=
  ⟨by simpa only [max_self] using natDegree_add_le_of_le hp.bound hq.bound, by rw [coeff_add, hp.coeff, hq.coeff]⟩

private theorem Leading.sub {p q : F[X]} {d : ℕ} {a b : F}
    (hp : Leading p d a) (hq : Leading q d b) : Leading (p - q) d (a - b) :=
  ⟨by simpa only [max_self] using natDegree_sub_le_of_le hp.bound hq.bound, by rw [coeff_sub, hp.coeff, hq.coeff]⟩

private theorem Leading.raise {p : F[X]} {d e : ℕ} {a : F}
    (hp : Leading p d a) (h : d < e) : Leading p e 0 :=
  ⟨hp.bound.trans h.le, coeff_eq_zero_of_natDegree_lt (hp.bound.trans_lt h)⟩

private theorem Leading.pow {p : F[X]} {d : ℕ} {a : F}
    (hp : Leading p d a) (k : ℕ) : Leading (p ^ k) (d * k) (a ^ k) := by
  induction k with
  | zero => simp only [pow_zero, Nat.mul_zero]; exact ⟨by simp, by simp⟩
  | succ k ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul hp

private theorem Leading.C (a : F) : Leading (C a) 0 a :=
  ⟨by simp, by simp⟩

private theorem Leading.X : Leading (X : F[X]) 1 1 :=
  ⟨by simp, by simp⟩

noncomputable def doublePair (W : Affine F) (a b : F[X]) : F[X] × F[X] :=
  (a ^ 4 - C W.b₄ * a ^ 2 * b ^ 2 - C (2 * W.b₆) * a * b ^ 3 - C W.b₈ * b ^ 4,
    C 4 * a ^ 3 * b + C W.b₂ * a ^ 2 * b ^ 2 + C (2 * W.b₄) * a * b ^ 3 + C W.b₆ * b ^ 4)

noncomputable def adjacentPair (W : Affine F) (a b c d : F[X]) : F[X] × F[X] :=
  let s := a * c
  let t := a * d + b * c
  let u := b * d
  let den := (a * d - b * c) ^ 2
  (C 2 * t * s + C W.b₂ * s * u + C W.b₄ * t * u + C W.b₆ * u ^ 2 - X * den, den)

private theorem doublePair_leading (W : Affine F) (m d : ℕ) {a b : F[X]}
    (ha : Leading a (d + 1) 1) (hb : Leading b d ((m : F) ^ 2)) :
    Leading (doublePair W a b).1 (4 * d + 4) 1 ∧
    Leading (doublePair W a b).2 (4 * d + 3) (((2 * m : ℕ) : F) ^ 2) := by
  have hA : Leading (a ^ 4) (4 * d + 4) 1 := by
    convert ha.pow 4 using 1 <;> first | omega | simp
  have h2 := ((Leading.C W.b₄).mul (ha.pow 2)).mul (hb.pow 2)
  have h3 := ((Leading.C (2 * W.b₆)).mul ha).mul (hb.pow 3)
  have h4 := (Leading.C W.b₈).mul (hb.pow 4)
  refine ⟨?_, ?_⟩
  · simpa [doublePair] using ((hA.sub (h2.raise (by omega))).sub
      (h3.raise (by omega))).sub (h4.raise (by omega))
  · have hB : Leading (C 4 * a ^ 3 * b) (4 * d + 3) (((2 * m : ℕ) : F) ^ 2) := by
      convert ((Leading.C (4 : F)).mul (ha.pow 3)).mul hb using 1 <;>
        first | omega | (push_cast; ring)
    have h5 := ((Leading.C W.b₂).mul (ha.pow 2)).mul (hb.pow 2)
    have h6 := ((Leading.C (2 * W.b₄)).mul ha).mul (hb.pow 3)
    have h7 := (Leading.C W.b₆).mul (hb.pow 4)
    simpa [doublePair] using ((hB.add (h5.raise (by omega))).add
      (h6.raise (by omega))).add (h7.raise (by omega))

private theorem adjacentPair_leading (W : Affine F) (m d e : ℕ) {a b c f : F[X]}
    (ha : Leading a (d + 1) 1) (hb : Leading b d ((m : F) ^ 2))
    (hc : Leading c (e + 1) 1) (hf : Leading f e (((m + 1 : ℕ) : F) ^ 2)) :
    Leading (adjacentPair W a b c f).1 (2 * (d + e) + 3) 1 ∧
    Leading (adjacentPair W a b c f).2 (2 * (d + e) + 2) (((2 * m + 1 : ℕ) : F) ^ 2) := by
  let k := d + e
  let s := a * c
  let t := a * f + b * c
  let u := b * f
  let den := (a * f - b * c) ^ 2
  have hs : Leading s (k + 2) 1 := by
    convert ha.mul hc using 1 <;> first | (dsimp [k]; omega) | simp
  have haf : Leading (a * f) (k + 1) (((m + 1 : ℕ) : F) ^ 2) := by
    convert ha.mul hf using 1 <;> first | (dsimp [k]; omega) | simp
  have hbc : Leading (b * c) (k + 1) ((m : F) ^ 2) := by
    convert hb.mul hc using 1 <;> first | (dsimp [k]; omega) | simp
  have ht : Leading t (k + 1) ((((m + 1 : ℕ) : F) ^ 2) + (m : F) ^ 2) := haf.add hbc
  have hu : Leading u k ((m : F) ^ 2 * (((m + 1 : ℕ) : F) ^ 2)) := hb.mul hf
  have hden : Leading den (2 * k + 2) (((2 * m + 1 : ℕ) : F) ^ 2) := by
    convert (haf.sub hbc).pow 2 using 1 <;> first | omega | (push_cast; ring)
  refine ⟨?_, hden⟩
  have h1 : Leading (C 2 * t * s) (2 * k + 3)
      (2 * ((((m + 1 : ℕ) : F) ^ 2) + (m : F) ^ 2)) := by
    convert ((Leading.C (2 : F)).mul ht).mul hs using 1 <;> first | omega | simp
  have h2 := ((Leading.C W.b₂).mul hs).mul hu
  have h3 := ((Leading.C W.b₄).mul ht).mul hu
  have h4 := (Leading.C W.b₆).mul (hu.pow 2)
  have h5 : Leading (X * den) (2 * k + 3) (((2 * m + 1 : ℕ) : F) ^ 2) := by
    convert Leading.X.mul hden using 1 <;> first | omega | simp
  have h := (((h1.add (h2.raise (by omega))).add (h3.raise (by omega))).add
    (h4.raise (by omega))).sub h5
  convert h using 1 <;> first | rfl | (push_cast; ring)

private theorem eval_addSubMap_coordinates (W : Affine F) (s t u : F) :
    (fun i => (W.addSubMap i).eval ![s, t, u]) =
      ![s ^ 2 - W.b₄ * s * u - W.b₆ * t * u - W.b₈ * u ^ 2,
        2 * t * s + W.b₂ * s * u + W.b₄ * t * u + W.b₆ * u ^ 2,
        t ^ 2 - 4 * s * u] := by
  ext i : 1
  fin_cases i <;> simp [WeierstrassCurve.addSubMap]

private theorem sym2x_right_zero (W : Affine F) (R : W.Point) :
    R.sym2x 0 = ![R.xRep 0, R.xRep 1, 0] := by
  simp [Point.sym2x]

variable [DecidableEq F]

/-- These polynomial pairs represent the projective x-coordinate of multiplication,
with a nonzero scaling factor even at points whose multiple is infinity. -/
def Represents (W : Affine F) (n : ℕ) (a b : F[X]) : Prop :=
  ∀ {x y : F} (h : W.Nonsingular x y), ∃ c : F, c ≠ 0 ∧
    a.eval x = c * (n • Point.some x y h).xRep 0 ∧
    b.eval x = c * (n • Point.some x y h).xRep 1

theorem doublePair_represents (W : Affine F) (m : ℕ) {a b : F[X]}
    (hPair : Represents W m a b) :
    Represents W (2 * m) (doublePair W a b).1 (doublePair W a b).2 := by
  intro x y hx
  let P : W.Point := .some x y hx
  let R : W.Point := m • P
  obtain ⟨c, hc, ha, hb⟩ := hPair hx
  obtain ⟨s, hs, h⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x R R
  rw [sub_self, sym2x_right_zero, Point.sym2x, eval_addSubMap_coordinates] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hDouble : (2 * m) • P = R + R := by rw [two_mul, add_nsmul]
  refine ⟨c ^ 4 * s, mul_ne_zero (pow_ne_zero _ hc) hs, ?_⟩
  change (doublePair W a b).1.eval x = _ * ((2 * m) • P).xRep 0 ∧
    (doublePair W a b).2.eval x = _ * ((2 * m) • P).xRep 1
  simp only [doublePair, eval_add, eval_sub, eval_mul, eval_pow, eval_C, hDouble]
  change a.eval x = c * R.xRep 0 at ha
  change b.eval x = c * R.xRep 1 at hb
  rw [ha, hb]
  constructor
  · linear_combination -(c ^ 4) * h0
  · linear_combination -(c ^ 4) * h1

theorem adjacentPair_represents (W : Affine F) (m : ℕ) {a b c d : F[X]}
    (hLeft : Represents W m a b) (hRight : Represents W (m + 1) c d) :
    Represents W (2 * m + 1) (adjacentPair W a b c d).1 (adjacentPair W a b c d).2 := by
  intro x y hx
  let P : W.Point := .some x y hx
  let R : W.Point := m • P
  let S : W.Point := (m + 1) • P
  obtain ⟨k, hk, ha, hb⟩ := hLeft hx
  obtain ⟨l, hl, hc, hd⟩ := hRight hx
  obtain ⟨r, hr, h⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x R S
  have hDiff : R - S = -P := by dsimp only [R, S]; rw [add_nsmul, one_nsmul]; abel
  have hSum : (2 * m + 1) • P = R + S := by
    dsimp only [R, S]
    rw [← add_nsmul, show m + (m + 1) = 2 * m + 1 by omega]
  have houtput : (R + S).sym2x (R - S) =
      ![(R + S).xRep 0 * x, (R + S).xRep 0 + (R + S).xRep 1 * x, (R + S).xRep 1] := by
    simp [Point.sym2x, hDiff, P]
  have hinput : R.sym2x S =
      ![R.xRep 0 * S.xRep 0, R.xRep 0 * S.xRep 1 + R.xRep 1 * S.xRep 0, R.xRep 1 * S.xRep 1] :=
    rfl
  rw [houtput, hinput, eval_addSubMap_coordinates] at h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h1 h2
  change r * (R + S).xRep 1 = (R.xRep 0 * S.xRep 1 + R.xRep 1 * S.xRep 0) ^ 2 -
    4 * (R.xRep 0 * S.xRep 0) * (R.xRep 1 * S.xRep 1) at h2
  refine ⟨(k * l) ^ 2 * r, mul_ne_zero (pow_ne_zero _ (mul_ne_zero hk hl)) hr, ?_⟩
  change (adjacentPair W a b c d).1.eval x = _ * ((2 * m + 1) • P).xRep 0 ∧
    (adjacentPair W a b c d).2.eval x = _ * ((2 * m + 1) • P).xRep 1
  simp only [adjacentPair, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, hSum]
  change a.eval x = k * R.xRep 0 at ha
  change b.eval x = k * R.xRep 1 at hb
  change c.eval x = l * S.xRep 0 at hc
  change d.eval x = l * S.xRep 1 at hd
  rw [ha, hb, hc, hd]
  constructor
  · linear_combination -((k * l) ^ 2) * h1 + ((k * l) ^ 2 * x) * h2
  · linear_combination -((k * l) ^ 2) * h2

private theorem exists_pair_with_leading_coefficients (W : Affine F) (n : ℕ) (hn : 0 < n) :
    ∃ (a b : F[X]) (d : ℕ), d + 1 = n ^ 2 ∧
      Leading a (d + 1) 1 ∧ Leading b d ((n : F) ^ 2) ∧ Represents W n a b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hOne : n = 1
    · subst n
      refine ⟨X, 1, 0, by decide, Leading.X, ⟨by simp, by simp⟩, ?_⟩
      intro x y h
      exact ⟨1, one_ne_zero, by simp [Point.xRep_some], by simp [Point.xRep_some]⟩
    let m := n / 2
    have hm : 0 < m := by dsimp [m]; omega
    have hmn : m < n := by dsimp [m]; omega
    obtain ⟨a, b, d, hd, ha, hb, hRep⟩ := ih m hmn hm
    by_cases hEven : n % 2 = 0
    · have he : n = 2 * m := by dsimp [m]; omega
      rw [he]
      obtain ⟨hA, hB⟩ := doublePair_leading W m d ha hb
      refine ⟨_, _, 4 * d + 3, ?_, hA, hB, doublePair_represents W m hRep⟩
      calc
        4 * d + 3 + 1 = 4 * (d + 1) := by ring
        _ = (2 * m) ^ 2 := by rw [hd]; ring
    · have he : n = 2 * m + 1 := by dsimp [m]; omega
      have hm1 : m + 1 < n := by omega
      obtain ⟨c, f, e, he', hc, hf, hRep'⟩ := ih (m + 1) hm1 (Nat.succ_pos m)
      rw [he]
      obtain ⟨hA, hB⟩ := adjacentPair_leading W m d e ha hb hc hf
      refine ⟨_, _, 2 * (d + e) + 2, ?_, hA, hB, adjacentPair_represents W m hRep hRep'⟩
      have H : 2 * (d + e) + 2 + 1 + 1 = (2 * m + 1) ^ 2 + 1 := by
        calc
          _ = 2 * ((d + 1) + (e + 1)) := by ring
          _ = _ := by rw [hd, he']; ring
      omega

/-- These polynomials represent multiplication with numerator monic of degree
one higher than the denominator's bound. -/
theorem exists_multiplication_polynomials (W : Affine F) (n : ℕ) (hn : 0 < n) :
    ∃ (a b : F[X]) (d : ℕ), d + 1 = n ^ 2 ∧ a.natDegree = d + 1 ∧ a.coeff (d + 1) = 1 ∧
      b.natDegree ≤ d ∧ b.coeff d = (n : F) ^ 2 ∧ Represents W n a b := by
  obtain ⟨a, b, d, hd, ha, hb, h⟩ := exists_pair_with_leading_coefficients W n hn
  refine ⟨a, b, d, hd, natDegree_eq_of_le_of_coeff_ne_zero ha.bound ?_, ha.coeff, hb.bound, hb.coeff, h⟩
  rw [ha.coeff]
  exact one_ne_zero

/-- When the characteristic does not divide the index, the kernel of multiplication
is finite: the x-coordinate of a nonzero kernel point is a root of the denominator. -/
theorem finite_nsmul_kernel (W : Affine F) (n : ℕ) (hn : (n : F) ≠ 0) :
    {P : W.Point | n • P = 0}.Finite := by
  have hn' : 0 < n := Nat.pos_of_ne_zero (by
    intro h
    subst n
    exact hn (Nat.cast_zero : (0 : ℕ) = (0 : F)))
  obtain ⟨a, b, d, _, _, _, _, hcoeff, hRep⟩ := exists_multiplication_polynomials W n hn'
  have hb : b ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hcoeff
    exact pow_ne_zero 2 hn hcoeff.symm
  let fibers (x : F) : Set W.Point := {P | P.xRep = ![x, 1]}
  have hFinite (x : F) : (fibers x).Finite := by
    rcases Set.eq_empty_or_nonempty (fibers x) with h | ⟨Q, hQ⟩
    · rw [h]
      exact Set.finite_empty
    · change Q.xRep = ![x, 1] at hQ
      have he : fibers x = {Q, -Q} := by
        ext P
        change (P.xRep = ![x, 1]) ↔ P ∈ ({Q, -Q} : Set W.Point)
        rw [← hQ, Point.xRep_eq_xRep_iff]
        simp
      rw [he]
      exact (Set.finite_singleton _).insert _
  have hUnion : (⋃ x ∈ (b.roots.toFinset : Set F), fibers x).Finite :=
    b.roots.toFinset.finite_toSet.biUnion (fun x _ => hFinite x)
  refine ((Set.finite_singleton (0 : W.Point)).union hUnion).subset ?_
  intro P hp
  change n • P = 0 at hp
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    obtain ⟨c, _, _, he⟩ := hRep h
    rw [hp, Point.xRep_zero] at he
    have hroot : b.IsRoot x := by simpa using he
    have hx : x ∈ b.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hb).mpr hroot)
    exact Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, Point.xRep_some h⟩⟩)

variable [IsAlgClosed F]

omit [DecidableEq F] in
private theorem exists_nonsingular_abscissa (W : Affine F) [W.IsElliptic] (x : F) :
    ∃ y : F, W.Nonsingular x y := by
  let p : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X -
    C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hc : p.coeff 2 = 1 := by
    simp only [p, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  have hp : p.degree ≠ 0 := by
    intro h
    have hz : p.coeff 2 = 0 := coeff_eq_zero_of_degree_lt (by rw [h]; decide)
    exact one_ne_zero (hc.symm.trans hz)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hp
  have H : p.eval y = 0 := hy
  simp only [p, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at H
  refine ⟨y, W.equation_iff_nonsingular.mp ((W.equation_iff x y).mpr ?_)⟩
  linear_combination H

/-- Multiplication by each positive integer is surjective on the geometric
points of an elliptic curve. This proof works in all characteristics. -/
theorem exists_nsmul_eq (W : Affine F) [W.IsElliptic] (n : ℕ) (hn : 0 < n) (Q : W.Point) :
    ∃ P : W.Point, n • P = Q := by
  cases Q with
  | zero => exact ⟨0, nsmul_zero _⟩
  | some u w hw =>
    obtain ⟨a, b, d, _, _, ha, hb, _, hRep⟩ := exists_multiplication_polynomials W n hn
    let p := a - C u * b
    have hc : p.coeff (d + 1) = 1 := by
      have hbound : (C u * b).natDegree ≤ d := by
        exact natDegree_mul_le.trans (by simpa using hb)
      dsimp only [p]
      rw [coeff_sub, ha, coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    have hp : p.degree ≠ 0 := by
      intro h
      have hz : p.coeff (d + 1) = 0 := coeff_eq_zero_of_degree_lt (by
        rw [h]
        exact WithBot.coe_lt_coe.mpr (Nat.succ_pos d))
      exact one_ne_zero (hc.symm.trans hz)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hp
    have H : p.eval x = 0 := hx
    have hax : a.eval x = u * b.eval x := sub_eq_zero.mp
      (by simpa only [p, eval_sub, eval_mul, eval_C] using H)
    obtain ⟨y, hy⟩ := exists_nonsingular_abscissa W x
    let P : W.Point := .some x y hy
    let R : W.Point := n • P
    obtain ⟨c, hc', h0, h1⟩ := hRep hy
    change a.eval x = c * R.xRep 0 at h0
    change b.eval x = c * R.xRep 1 at h1
    have hR : R.xRep 0 = u * R.xRep 1 := by
      apply mul_left_cancel₀ hc'
      rw [← h0, hax, h1]
      ring
    have hX : R.xRep = (Point.some u w hw).xRep := by
      revert hR
      generalize R = T
      cases T with
      | zero => change (1 : F) = u * 0 → _; simp
      | some z t hz => change z = u * 1 → ![z, 1] = ![u, 1]; simp +contextual
    rcases Point.xRep_eq_xRep_iff.mp hX with hP | hP
    · exact ⟨P, hP⟩
    · exact ⟨-P, by simpa only [smul_neg, neg_neg] using (congrArg (fun S : W.Point => -S) hP)⟩

end BSDProjectiveMultiplication

#print axioms WeierstrassCurve.Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x
#print axioms BSDProjectiveMultiplication.exists_multiplication_polynomials
#print axioms BSDProjectiveMultiplication.exists_nsmul_eq

#print axioms BSDProjectiveMultiplication.finite_nsmul_kernel


open scoped Classical in
theorem BSDProjectiveMultiplication.exists_galois_nsmul_eq (E : Affine ℚ) [E.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) (Q : E.galoisRepresentation) :
    ∃ P : E.galoisRepresentation, n • P = Q := by
  have hEll : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    change (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
    infer_instance
  exact @BSDProjectiveMultiplication.exists_nsmul_eq (AlgebraicClosure ℚ) _ _ _ _ hEll n
    (Nat.pos_of_ne_zero hn) Q

open scoped Classical in
theorem BSDProjectiveMultiplication.finite_galois_nsmul_kernel (E : Affine ℚ)
    (n : ℕ) (hn : n ≠ 0) : Finite {P : E.galoisRepresentation // n • P = 0} := by
  apply Set.finite_coe_iff.mpr
  exact BSDProjectiveMultiplication.finite_nsmul_kernel (E.baseChange (AlgebraicClosure ℚ)) n
    (by exact_mod_cast hn)

#print axioms BSDProjectiveMultiplication.exists_galois_nsmul_eq
#print axioms BSDProjectiveMultiplication.finite_galois_nsmul_kernel

