module
/- Finite sums, rounding, Frobenius identities and cut counts used in Sections 1–3. -/
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.Tactic.Abel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.ByContra

@[expose] public section
noncomputable section
open Finset
namespace TraceCut
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Arr (ι : Type) := ι → ι → ℝ

def sgn (b : Bool) : ℝ := if b then 1 else -1
def diag (s : ι → Bool) : Arr ι := fun i j => if i = j then sgn (s i) else 0
def roundBits (X : Arr ι) (i : ι) : Bool := decide (0 ≤ X i i)

def orth (X : Arr ι) : Prop :=
  ∀ i j, (∑ k, X i k * X j k) = if i = j then (1 : ℝ) else 0

def mass (X : Arr ι) : ℝ := ∑ i, ∑ j, (X i j)^2
def tax (W X : Arr ι) : ℝ := ∑ i, ∑ j, W i j * (X i j)^2
lemma diag_orth (s : ι → Bool) : orth (diag s) := by
  intro i j
  rw [sum_eq_single i]
  · by_cases h : i = j
    · subst j
      cases hs : s i <;> simp [diag, sgn, hs]
    · simp [diag, h, Ne.symm h]
  · intro k _ h
    simp [diag, Ne.symm h]
  · simp

lemma rounded_mass (W X : Arr ι) (hx : orth X)
    (w0 : ∀ i, W i i = 0) (w1 : ∀ i j, i ≠ j → 1 ≤ W i j) :
    mass (X - diag (roundBits X)) ≤ 2 * tax W X := by
  unfold mass tax
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have ht : 1 - X i i ^ 2 ≤ ∑ j, W i j * X i j ^ 2 := by
    have hr : (∑ j, X i j ^ 2) = 1 := by
      simpa [sq] using hx i i
    have hp : (∑ j, X i j ^ 2) ≤
        ∑ j, (W i j * X i j ^ 2 + if j = i then X i i ^ 2 else 0) := by
      apply sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        simp [w0]
      · simp only [ite_eq_right (Ne.symm hij), add_zero]
        exact le_mul_of_one_le_left (sq_nonneg _) (w1 i j hij)
    rw [sum_add_distrib] at hp
    simp only [Fintype.sum_ite_eq'] at hp
    linarith
  have ha : |X i i| ≤ 1 := by
    have hi : X i i ^ 2 ≤ ∑ j, X i j ^ 2 :=
      single_le_sum (f := fun j => X i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have hr : (∑ j, X i j ^ 2) = 1 := by simpa [sq] using hx i i
    rw [hr] at hi
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (X i i + 1)], by nlinarith [sq_nonneg (X i i - 1)]⟩
  have hdiag : (X i i - sgn (roundBits X i))^2 ≤ 1-X i i^2 := by
    have hab := abs_le.mp ha
    by_cases hi : 0 ≤ X i i
    · simp [sgn, roundBits, hi]
      nlinarith [mul_nonneg hi (sub_nonneg.mpr hab.2)]
    · simp [sgn, roundBits, hi]
      nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hi))
                         (show 0 ≤ X i i + 1 by linarith [hab.1])]
  calc
    _ ≤ ∑ j, (W i j * X i j^2 + if j = i then 1-X i i^2 else 0) := by
      apply sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        simpa [diag, w0] using hdiag
      · simp only [Pi.sub_apply, diag, ite_eq_right hij, sub_zero, ite_eq_right (Ne.symm hij), add_zero]
        exact le_mul_of_one_le_left (sq_nonneg _) (w1 i j hij)
    _ ≤ _ := by
      rw [sum_add_distrib]
      simp only [Fintype.sum_ite_eq']
      linarith

-- Store one orientation of each edge. Empty edge sets are allowed.
def skew (e : ι → ι → Bool) : Arr ι := fun i j =>
  (if e i j then 1 else 0) - (if e j i then 1 else 0)

end TraceCut
namespace TraceCut
open Matrix
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type) := Matrix ι ι ℝ
def frobSq (A : Mat ι) : ℝ := trace (A * Aᵀ)
def score (A X : Mat ι) : ℝ := trace (A * X * A * Xᵀ)

lemma rows (X : Mat ι) : orth X ↔ X * Xᵀ = 1 := by
  constructor
  · intro h
    ext i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h i j
  · intro h i j
    have he := congrArg (fun M : Mat ι => M i j) h
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using he

omit [DecidableEq ι] in
lemma frob_entries (A : Mat ι) : frobSq A = mass A := by
  simp [frobSq, trace, Matrix.diag, Matrix.mul_apply, mass, sq]

lemma frob_right (B X : Mat ι) (hx : X * Xᵀ = 1) :
    frobSq (B * X) = frobSq B := by
  unfold frobSq
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B X, hx, mul_one]

omit [DecidableEq ι] in
lemma frob_trans (B : Mat ι) : frobSq Bᵀ = frobSq B := by
  unfold frobSq
  rw [transpose_transpose, trace_mul_comm]

omit [DecidableEq ι] in
lemma frob_diff (U V : Mat ι) :
    frobSq (U - V) = frobSq U + frobSq V - 2 * trace (V * Uᵀ) := by
  have h : trace (U * Vᵀ) = trace (V * Uᵀ) := by
    rw [← trace_transpose (U * Vᵀ), transpose_mul, transpose_transpose]
  simp only [frobSq, transpose_sub, sub_mul, mul_sub, trace_sub, h]
  ring

lemma fit_score (A X : Mat ι) (hx : Xᵀ * X = 1) :
    frobSq (Aᵀ - X * A * Xᵀ) = 2 * (frobSq A - score A X) := by
  have ht : Xᵀ * (Xᵀ)ᵀ = 1 := by rw [transpose_transpose, hx]
  have h : frobSq (X * A) = frobSq A := by
    rw [← frob_trans (X * A), transpose_mul, frob_right _ _ ht, frob_trans]
  rw [frob_diff, frob_trans, frob_right _ _ ht, h, transpose_transpose,
    trace_mul_comm (X * A * Xᵀ) A]
  simp only [score, Matrix.mul_assoc]
  ring

def gapWeight (d : ι → ℝ) : Arr ι := fun i j => (d i - d j)^2
def labels {n : ℕ} (i : Fin n) : ℝ := (n : ℝ) + i.val + 1
def edges (e : ι → ι → Bool) : ℕ := ∑ i, ∑ j, if e i j then 1 else 0
def cutSize (e : ι → ι → Bool) (s : ι → Bool) : ℕ :=
  ∑ i, ∑ j, if e i j && (s i != s j) then 1 else 0

end TraceCut
namespace TraceCut
open Finset Matrix
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
lemma product_mass (A B : Mat ι) : frobSq (A * B) ≤ frobSq A * frobSq B := by
  simp only [frob_entries, mass, Matrix.mul_apply]
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        sum_mul_sq_le_sq_mul_sq univ (fun k => A i k) (fun k => B k j)
    _ = _ := by
      have h : (∑ j, ∑ k, B k j ^ 2) = ∑ k, ∑ j, B k j ^ 2 := sum_comm
      simp only [← Finset.mul_sum, h, ← Finset.sum_mul]

omit [DecidableEq ι] in
lemma skew_small (e : ι → ι → Bool) :
    frobSq (Matrix.of (skew e)) < (Fintype.card ι : ℝ)^2 := by
  rw [frob_entries]
  unfold mass
  calc
    _ < ∑ _i : ι, ∑ _j : ι, (1 : ℝ) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro i _
      apply sum_lt_sum
      · intro j _
        simp only [Matrix.of_apply, skew]
        cases e i j <;> cases e j i <;> norm_num
      · exact ⟨i, mem_univ i, by simp [skew]⟩
    _ = _ := by simp [sq]

end TraceCut
namespace TraceCut
open Matrix Finset
open scoped Matrix
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma label_sep (i j : Fin n) (h : i ≠ j) : 1 ≤ (labels i - labels j)^2 := by
  have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
  unfold labels
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have ha : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [sq_nonneg ((i.val : ℝ) - j.val + 1)]
  · have ha : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith [sq_nonneg ((j.val : ℝ) - i.val + 1)]

end TraceCut
