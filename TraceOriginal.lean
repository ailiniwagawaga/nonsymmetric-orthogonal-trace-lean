module
/-
The two distinct coefficient matrices of the original Max-Cut reduction.
The upper-triangular orientation stores each undirected edge exactly once.
The offset is zero in the main reduction and a multiple of n in Corollary 3.3.
This file proves the numerical and decision statements, not the bit-operation
count or the external NP-hardness theorem for Max-Cut.
-/
public import TraceCut
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace TraceOriginal
open Matrix Finset TraceCut
open scoped Matrix

set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def F (A B X : Mat ι) : ℝ := trace (A * X * B * Xᵀ)

omit [DecidableEq ι] in
lemma mixed_zero (H S X : Mat ι) (hh : Hᵀ = H) (hs : Sᵀ = -S) :
    F H S X = 0 := by
  have h := trace_transpose (H * X * S * Xᵀ)
  rw [transpose_mul, transpose_transpose, transpose_mul, transpose_mul, hh, hs,
      neg_mul, mul_neg, trace_neg] at h
  rw [← Matrix.mul_assoc X S, ← Matrix.mul_assoc (X*S), trace_mul_comm _ H] at h
  simp only [Matrix.mul_assoc] at h
  simp only [F, Matrix.mul_assoc]
  linarith

omit [DecidableEq ι] in
lemma split (H K S T X : Mat ι) (hh : Hᵀ = H) (hk : Kᵀ = K)
    (hs : Sᵀ = -S) (ht : Tᵀ = -T) :
    F (H + S) (K + T) X = F H K X + F S T X := by
  have h1 := mixed_zero H T X hh ht
  have h2 := mixed_zero K S Xᵀ hk hs
  unfold F at *
  rw [transpose_transpose, Matrix.mul_assoc (K * Xᵀ) S X, trace_mul_comm (K * Xᵀ)] at h2
  simp only [Matrix.mul_assoc, add_mul, mul_add, trace_add] at *
  linarith


/-- Exact loss of a diagonal coefficient. -/
lemma diagonal_loss (d : ι → ℝ) (X : Mat ι) (hx : Xᵀ * X = 1) :
    trace ((diagonal d)^2) - F (diagonal d) (diagonal d) X =
      tax (gapWeight d) X / 2 := by
  let D := diagonal d
  have h := fit_score D X hx
  have he : Dᵀ = D := by simp [D]
  rw [he, ← frob_right _ X (mul_eq_one_comm.mp hx), sub_mul, Matrix.mul_assoc (X * D),
      hx, mul_one, frob_entries] at h
  have ht : mass (D * X - X * D) = tax (gapWeight d) X := by
    unfold mass tax
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [D, Matrix.sub_apply, diagonal_mul, mul_diagonal, gapWeight]
    ring
  have hh : frobSq D = trace (D^2) := by rw [frobSq, he, sq]
  rw [ht, hh] at h
  change trace (D^2) - score D X = _
  linarith

def Q (s : ι → Bool) : Mat ι := Matrix.of (TraceCut.diag s)

lemma Q_orth (s : ι → Bool) : (Q s)ᵀ * Q s = 1 :=
  mul_eq_one_comm.mp ((rows _).mp (diag_orth s))

lemma distance_bound (d : ι → ℝ) (sep : ∀ i j, i ≠ j → 1 ≤ (d i - d j)^2)
    (X : Mat ι) (hx : Xᵀ * X = 1) :
    frobSq (X - Q (roundBits X)) / 4 ≤
      trace ((diagonal d)^2) - F (diagonal d) (diagonal d) X := by
  rw [diagonal_loss d X hx, frob_entries]
  have h := rounded_mass (gapWeight d) X ((rows X).mpr (mul_eq_one_comm.mp hx))
    (by simp [gapWeight]) sep
  change mass (X - Q (roundBits X)) ≤ 2 * tax (gapWeight d) X at h
  linarith

lemma no_tax (d : ι → ℝ) (s : ι → Bool) : tax (gapWeight d) (Q s) = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases h : i = j
  · subst j
    simp [gapWeight]
  · simp [Q, TraceCut.diag, h]


omit [DecidableEq ι] in
lemma trace_cs (G R : Mat ι) :
    trace (G * Rᵀ)^2 ≤ frobSq G * frobSq R := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun p : ι × ι => G p.1 p.2) (fun p : ι × ι => R p.1 p.2)
  simpa only [trace, Matrix.diag, Matrix.mul_apply, transpose_apply, frob_entries, mass,
    Fintype.sum_prod_type] using h

/-- Row-vector formulation of the squared Euclidean operator bound. -/
def rightBound (T : Mat ι) (b : ℝ) : Prop :=
  ∀ z : ι → ℝ, (∑ j, (∑ k, z k * T k j)^2) ≤ (∑ k, z k ^ 2) * b

omit [DecidableEq ι] in
lemma right_product (T : Mat ι) (b : ℝ) (h : rightBound T b) (Y : Mat ι) :
    frobSq (Y * T) ≤ frobSq Y * b := by
  simp only [frob_entries, mass, Matrix.mul_apply]
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => h (Y i)

omit [DecidableEq ι] in
lemma frob_bound (T : Mat ι) : rightBound T (frobSq T) := by
  intro z
  simp only [frob_entries, mass]
  have he : (∑ i, ∑ j, T i j ^ 2) = ∑ j, ∑ i, T i j ^ 2 := sum_comm
  rw [he, Finset.mul_sum]
  exact sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq univ z (fun i => T i j)

/-- Squared Lipschitz estimate, for any common squared operator bound b
of T and its transpose. -/
theorem lip_sq (S T X Y : Mat ι) (b : ℝ) (hx : Xᵀ * X = 1) (hy : Yᵀ * Y = 1)
    (hr : rightBound T b) (hl : rightBound Tᵀ b) :
    (F S T X - F S T Y)^2 ≤ 4 * frobSq S * b * frobSq (X-Y) := by
  have ht (Z : Mat ι) : trace (Sᵀ * Y * Tᵀ * Zᵀ) = trace (S * Z * T * Yᵀ) := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, ← Matrix.mul_assoc T Yᵀ S,
      ← Matrix.mul_assoc Z (T * Yᵀ) S, trace_mul_comm _ S]
    simp only [Matrix.mul_assoc]
  let a := trace (S * X * T * (X-Y)ᵀ)
  let c := trace (Sᵀ * Y * Tᵀ * (X-Y)ᵀ)
  have he : F S T X - F S T Y = a + c := by
    simp only [F,a,c,transpose_sub,mul_sub,sub_mul,trace_sub,ht]
    ring
  have hp : 0 ≤ frobSq (X-Y) := by
    rw [frob_entries]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ha : a^2 ≤ frobSq S * b * frobSq (X-Y) := by
    have h := right_product _ _ hr (S * X)
    rw [frob_right _ _ (mul_eq_one_comm.mp hx)] at h
    exact (trace_cs _ _).trans (mul_le_mul_of_nonneg_right h hp)
  have hc : c^2 ≤ frobSq S * b * frobSq (X-Y) := by
    have h := right_product _ _ hl (Sᵀ * Y)
    rw [frob_right _ _ (mul_eq_one_comm.mp hy),frob_trans] at h
    exact (trace_cs _ _).trans (mul_le_mul_of_nonneg_right h hp)
  rw [he]
  nlinarith only [ha,hc,sq_nonneg (a-c)]

theorem frobenius_lip_sq (S T X Y : Mat ι) (hx : Xᵀ * X = 1) (hy : Yᵀ * Y = 1) :
    (F S T X - F S T Y)^2 ≤ 4 * frobSq S * frobSq T * frobSq (X-Y) := by
  exact lip_sq S T X Y _ hx hy (frob_bound T)
    (by rw [← frob_trans T]; exact frob_bound Tᵀ)

#print axioms lip_sq
#print axioms frobenius_lip_sq


/-- A uniform bound is needed before taking the supremum of the feasible scores. -/
lemma quadratic_gain (u d2 t a : ℝ) (ht : 0 < t) (ha : 0 < a)
    (hu : u^2 ≤ t * d2) :
    u ≤ a * d2 / 4 + t / a := by
  suffices u - a * d2 / 4 ≤ t / a by linarith only [this]
  apply (le_div_iff₀ ha).2
  by_contra! h
  nlinarith only [mul_lt_mul_of_pos_left h ht, mul_le_mul_of_nonneg_left hu (sq_nonneg a),
    sq_nonneg (a*u - 2*t)]

/-- Complete the square for M = 4n^4 + 1. -/
lemma gain [Nonempty ι] (S T X Y : Mat ι) (hx : Xᵀ * X = 1) (hy : Yᵀ * Y = 1)
    (hs : frobSq S < (Fintype.card ι : ℝ)^2)
    (ht : frobSq T < (Fintype.card ι : ℝ)^2) :
    F S T X - F S T Y ≤ (4*(Fintype.card ι : ℝ)^4 + 1) * frobSq (X-Y) / 4 +
      (4*(Fintype.card ι : ℝ)^4) / (4*(Fintype.card ι : ℝ)^4 + 1) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have hp (R : Mat ι) : 0 ≤ frobSq R := by
    rw [frob_entries]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hb : frobSq S * frobSq T < n^4 := by
    change frobSq S < n^2 at hs
    change frobSq T < n^2 at ht
    nlinarith only [mul_le_mul_of_nonneg_right hs.le (hp T),
      mul_lt_mul_of_pos_left ht (sq_pos_of_pos hn)]
  let u := F S T X - F S T Y
  let d2 := frobSq (X-Y)
  have h0 : 0 ≤ d2 := hp _
  have hu : u^2 ≤ 4 * frobSq S * frobSq T * d2 := frobenius_lip_sq _ _ _ _ hx hy
  apply quadratic_gain u d2 (4*n^4) (4*n^4+1) (by positivity) (by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_right hb.le h0]

variable {n : ℕ}

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
def upper (e : Graph n) : Prop := ∀ i j, e i j = true → i < j
def full (i j : Fin n) : Bool := decide (i < j)

def S (e : Graph n) : Mat (Fin n) := Matrix.of (skew e)
def T (n : ℕ) : Mat (Fin n) := S (@full n)
def M (n : ℕ) : ℝ := 4 * (n : ℝ)^4 + 1
def gainBound (n : ℕ) : ℝ := (4 * (n : ℝ)^4) / M n
lemma gainBound_lt_one (n : ℕ) : gainBound n < 1 := by
  unfold gainBound M
  exact (div_lt_one (by positivity)).mpr (by linarith)
def d (r : ℕ) (i : Fin n) : ℝ := (r : ℝ) + i.val + 1
def D (n r : ℕ) : Mat (Fin n) := diagonal (@d n r)

def A (r : ℕ) (e : Graph n) : Mat (Fin n) := M n • D n r + S e
def B (n r : ℕ) : Mat (Fin n) := D n r + T n
def val (r : ℕ) (e : Graph n) (X : Mat (Fin n)) : ℝ := F (A r e) (B n r) X
def level (r : ℕ) (e : Graph n) (k : ℕ) : ℝ :=
  M n * trace (D n r ^ 2) - 2*(edges e : ℝ) + 4*(k : ℝ)

lemma separated (r : ℕ) (i j : Fin n) (h : i ≠ j) : 1 ≤ (d r i - d r j)^2 := by
  have he : d r i - d r j = labels i - labels j := by unfold d labels; ring
  rw [he]
  exact label_sep i j h

lemma skewT (e : Graph n) : (S e)ᵀ = -(S e) := by ext i j; simp [S, skew]

lemma decompose (r : ℕ) (e : Graph n) (X : Mat (Fin n)) :
    val r e X = M n * F (D n r) (D n r) X + F (S e) (T n) X := by
  have hd : (D n r)ᵀ = D n r := by simp [D]
  have hm : (M n • D n r)ᵀ = M n • D n r := by simp [hd]
  rw [val, A, B, T, split _ _ _ _ _ hm hd (skewT e) (skewT full)]
  simp only [F, smul_mul_assoc, trace_smul, smul_eq_mul]

theorem rounding_bound [NeZero n] (r : ℕ) (e : Graph n) (X : Mat (Fin n))
    (hx : Xᵀ * X = 1) :
    val r e X ≤ val r e (Q (roundBits X)) + gainBound n := by
  let Y := Q (roundBits X)
  have hy : Yᵀ * Y = 1 := Q_orth _
  have g := gain (S e) (T n) X Y hx hy (skew_small e) (skew_small full)
  rw [Fintype.card_fin] at g
  have h := distance_bound (d r) (separated r) X hx
  change frobSq (X-Y) / 4 ≤ trace (D n r ^ 2) - F (D n r) (D n r) X at h
  have he := diagonal_loss (d r) Y hy
  rw [show tax (gapWeight (d r)) Y = 0 from no_tax _ _, zero_div] at he
  change trace (D n r ^ 2) - F (D n r) (D n r) Y = 0 at he
  have hl : frobSq (X-Y) / 4 ≤ F (D n r) (D n r) Y - F (D n r) (D n r) X := by
    linarith only [h,he]
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ M n by unfold M; positivity)
  change val r e X ≤ val r e Y + gainBound n
  rw [decompose, decompose]
  unfold gainBound
  unfold M at hm ⊢
  linarith only [g,hm]

def count (e : Graph n) (s : Fin n → Bool) (i j : Fin n) : ℝ :=
  -(if e i j then 1 else 0) + 2*(if e i j && (s i != s j) then 1 else 0)

lemma count_sum (e : Graph n) (s : Fin n → Bool) :
    (∑ i, ∑ j, count e s i j) = -(edges e : ℝ) + 2*(cutSize e s : ℝ) := by
  simp only [count, edges, cutSize, sum_add_distrib, sum_neg_distrib, ← Finset.mul_sum,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma trace_pair (e : Graph n) (hu : upper e) (s : Fin n → Bool) (i j : Fin n) :
    S e i j * sgn (s j) * T n j i * sgn (s i) = count e s i j + count e s j i := by
  rcases lt_trichotomy i j with h | h | h
  · have he : e j i = false := by
      cases h' : e j i with
      | false => rfl
      | true => exact (lt_asymm h (hu j i h')).elim
    cases h1 : e i j <;> cases h2 : s i <;> cases h3 : s j <;>
      norm_num [S,T,skew,full,sgn,count,h,not_lt_of_ge h.le,he,h1,h2,h3]
  · subst j
    have he : e i i = false := by
      cases h' : e i i with
      | false => rfl
      | true => exact (lt_irrefl _ (hu i i h')).elim
    simp [S,skew,count,he]
  · have he : e i j = false := by
      cases h' : e i j with
      | false => rfl
      | true => exact (lt_asymm h (hu i j h')).elim
    cases h1 : e j i <;> cases h2 : s i <;> cases h3 : s j <;>
      norm_num [S,T,skew,full,sgn,count,h,not_lt_of_ge h.le,he,h1,h2,h3]

lemma sign_trace (e : Graph n) (hu : upper e) (s : Fin n → Bool) :
    F (S e) (T n) (Q s) = -2*(edges e : ℝ) + 4*(cutSize e s : ℝ) := by
  have hd : Q s = diagonal (fun i => sgn (s i)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [Q, TraceCut.diag]
    · simp [Q, TraceCut.diag,h]
  have hc : (∑ i, ∑ j, count e s j i) = ∑ i, ∑ j, count e s i j := sum_comm
  have hd' : (Q s)ᵀ = Q s := by simp [hd]
  rw [F,hd',hd]
  simp only [trace, Matrix.diag, mul_diagonal]
  have hm (i : Fin n) :
      (S e * diagonal (fun i => sgn (s i)) * T n) i i * sgn (s i) =
        ∑ j, (count e s i j + count e s j i) := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    simp only [mul_diagonal, trace_pair e hu]
  simp only [hm, sum_add_distrib, hc, count_sum]
  ring

theorem sign_score (r : ℕ) (e : Graph n) (hu : upper e) (s : Fin n → Bool) :
    val r e (Q s) = level r e (cutSize e s) := by
  have h := diagonal_loss (d r) (Q s) (Q_orth _)
  rw [no_tax, zero_div] at h
  have ht : F (D n r) (D n r) (Q s) = trace (D n r ^ 2) := (sub_eq_zero.mp h).symm
  rw [decompose, sign_trace e hu, ht, level]
  ring


variable [NeZero n]

/-- Any sign pattern providing k crossing edges gives a YES witness.
Every orthogonal point on a NO instance lies more than three units below the YES
threshold. No appeal to existence of an orthogonal optimizer is needed. -/
theorem decision_gap (r : ℕ) (e : Graph n) (hu : upper e) (k : ℕ) :
    ((∃ s, k ≤ cutSize e s) → ∃ X : Mat (Fin n), Xᵀ * X = 1 ∧ level r e k ≤ val r e X) ∧
    ((∀ s, cutSize e s < k) → ∀ X : Mat (Fin n), Xᵀ * X = 1 →
      val r e X < level r e k - 3) := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨Q s, Q_orth _, ?_⟩
    rw [sign_score r e hu]
    have hc : (k : ℝ) ≤ cutSize e s := by exact_mod_cast h
    unfold level
    linarith only [hc]
  · intro h X hx
    have hr := rounding_bound r e X hx
    rw [sign_score r e hu] at hr
    have hc : (cutSize e (roundBits X) : ℝ) + 1 ≤ k := by
      exact_mod_cast Nat.succ_le_of_lt (h _)
    unfold level at hr ⊢
    linarith only [hc,hr,gainBound_lt_one n]

theorem decision (r : ℕ) (e : Graph n) (hu : upper e) (k : ℕ) :
    (∃ s, k ≤ cutSize e s) ↔
      ∃ X : Mat (Fin n), Xᵀ * X = 1 ∧ level r e k - 2 ≤ val r e X := by
  constructor
  · intro h
    obtain ⟨X, hx, hl⟩ := (decision_gap r e hu k).1 h
    exact ⟨X,hx, by linarith only [hl]⟩
  · rintro ⟨X,hx,h⟩
    by_contra! hsmall
    linarith only [h,(decision_gap r e hu k).2 hsmall X hx]


/-- The optimal value is the supremum of all feasible trace values.
This avoids adding compactness or existence of a maximizer as a hypothesis. -/
def opt (r : ℕ) (e : Graph n) : ℝ :=
  sSup {z : ℝ | ∃ X : Mat (Fin n), Xᵀ * X = 1 ∧ z = val r e X}

theorem optimal_gap (r : ℕ) (e : Graph n) (hu : upper e) :
    ∃ s, (∀ t, cutSize e t ≤ cutSize e s) ∧
      level r e (cutSize e s) ≤ opt r e ∧ opt r e < level r e (cutSize e s) + 1 := by
  obtain ⟨s, _, hb⟩ := exists_max_image univ (cutSize e) univ_nonempty
  have best (t) := hb t (mem_univ _)
  let V := level r e (cutSize e s)
  let L : Set ℝ := {z : ℝ | ∃ X : Mat (Fin n), Xᵀ * X = 1 ∧ z = val r e X}
  have hv : V ∈ L := ⟨Q s, Q_orth s, (sign_score r e hu s).symm⟩
  have h : ∀ z ∈ L, z ≤ V + gainBound n := by
    rintro _ ⟨X,hx,rfl⟩
    have hr := rounding_bound r e X hx
    rw [sign_score r e hu] at hr
    have hs : (cutSize e (roundBits X) : ℝ) ≤ cutSize e s := by
      exact_mod_cast best (roundBits X)
    unfold V
    unfold level at hr ⊢
    linarith only [hr,hs]
  have hub : opt r e ≤ V + gainBound n := csSup_le ⟨_,hv⟩ h
  exact ⟨s,best,le_csSup ⟨_,h⟩ hv,lt_of_le_of_lt hub (by
    change V + gainBound n < V + 1
    linarith only [gainBound_lt_one n])⟩


/-- Integer data for the two matrices and the decision threshold. -/
def entry (m : ℤ) (r : ℕ) (e : Graph n) (i j : Fin n) : ℤ :=
  if i = j then m * ((r : ℤ) + i.val + 1)
  else (if e i j then 1 else 0) - (if e j i then 1 else 0)

def threshold (r : ℕ) (e : Graph n) (k : ℕ) : ℤ :=
  (4 * (n : ℤ)^4 + 1) * (∑ i : Fin n, ((r : ℤ) + i.val + 1)^2)
    - 2 * (edges e : ℤ) + 4 * (k : ℤ) - 2

omit [NeZero n] in
lemma cast_A (r : ℕ) (e : Graph n) :
    (Matrix.of fun i j => (entry ((4 * (n : ℤ)^4 + 1)) r e i j : ℝ)) = A r e := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [A,D,M,d,S,skew,entry]
  · simp [A,D,M,S,skew,entry,h]

omit [NeZero n] in
lemma cast_B (n r : ℕ) :
    (Matrix.of fun i j => (entry 1 r (@full n) i j : ℝ)) = B n r := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [B,D,d,T,S,skew,entry]
  · simp [B,D,T,S,skew,entry,h]

omit [NeZero n] in
lemma cast_threshold (r : ℕ) (e : Graph n) (k : ℕ) :
    (threshold r e k : ℝ) = level r e k - 2 := by
  have h : trace (D n r ^ 2) = ∑ i : Fin n, (d r i)^2 := by
    rw [sq]
    simp [trace, Matrix.diag, D, sq]
  unfold threshold level
  rw [h]
  unfold M d
  push_cast
  rfl


/-- Rounding down the continuous optimum recovers the discrete maximum exactly.
The integer level of a maximum cut is its decision threshold plus two. -/
theorem floor_recovery (r : ℕ) (e : Graph n) (hu : upper e) :
    ∃ s, (∀ t, cutSize e t ≤ cutSize e s) ∧
      ⌊opt r e⌋ = threshold r e (cutSize e s) + 2 := by
  obtain ⟨s,hs,hlo,hhi⟩ := optimal_gap r e hu
  refine ⟨s,hs,Int.floor_eq_iff.mpr ?_⟩
  have hcast : ((threshold r e (cutSize e s) + 2 : ℤ) : ℝ) = level r e (cutSize e s) := by
    rw [Int.cast_add,cast_threshold]
    norm_num
  rw [hcast]
  exact ⟨hlo,hhi⟩

omit [NeZero n] in
lemma entry_bound {m : ℤ} (hm : 1 ≤ m) (r : ℕ) (e : Graph n) (i j : Fin n) :
    |entry m r e i j| ≤ m * ((r : ℤ) + n) := by
  have hi' := i.isLt
  have hn : (1 : ℤ) ≤ n := by omega
  by_cases hij : i = j
  · subst j
    simp only [entry, ite_true]
    have h0 : 0 ≤ m := by omega
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  · have hm' : 1 ≤ m * ((r : ℤ) + n) := one_le_mul_of_one_le_of_one_le hm (by omega)
    cases h1 : e i j <;> cases h2 : e j i <;>
      norm_num [entry,hij,h1,h2] <;> linarith

theorem integer_bounds (r : ℕ) (e : Graph n) (i j : Fin n) :
    |entry ((4 * (n : ℤ)^4 + 1)) r e i j| ≤ (4 * (n : ℤ)^4 + 1)*((r : ℤ)+n) ∧
    |entry 1 r (@full n) i j| ≤ (r : ℤ)+n := by
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
  have h4 : 1 ≤ (n : ℤ)^4 := one_le_pow₀ hn
  have hm : 1 ≤ (4 * (n : ℤ)^4 + 1) := by linarith only [h4]
  exact ⟨entry_bound hm r e i j, by simpa using entry_bound (m:=1) le_rfl r (@full n) i j⟩

omit [NeZero n] in
theorem threshold_bound (r : ℕ) (e : Graph n) (k : ℕ) (hk : k ≤ edges e) :
    |threshold r e k| ≤ (4 * (n : ℤ)^4 + 1) * (n : ℤ)*((r : ℤ) + n)^2 + 2*(n : ℤ)^2 + 2 := by
  have he : edges e ≤ n^2 := by
    unfold edges
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℕ) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by cases e i j <;> decide
      _ = _ := by simp [sq]
  have he' : (edges e : ℤ) ≤ (n : ℤ)^2 := by exact_mod_cast he
  have hp : 0 ≤ (4 * (n : ℤ)^4 + 1) * ∑ i : Fin n, ((r : ℤ) + i.val + 1)^2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have hs : (4 * (n : ℤ)^4 + 1) * (∑ i : Fin n, ((r : ℤ) + i.val + 1)^2) ≤
      (4 * (n : ℤ)^4 + 1) * (n : ℤ)*((r : ℤ)+n)^2 := by
    calc
      _ ≤ (4 * (n : ℤ)^4 + 1) * (∑ _i : Fin n, ((r : ℤ) + n)^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro i _
        have := i.isLt
        exact pow_le_pow_left₀ (by positivity) (by omega) 2
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  unfold threshold
  rw [abs_le]
  omega


theorem integer_decision (r : ℕ) (e : Graph n) (hu : upper e) (k : ℕ) :
    (∃ s, k ≤ cutSize e s) ↔
      ∃ X : Mat (Fin n), Xᵀ * X = 1 ∧
      (threshold r e k : ℝ) ≤
        trace ((Matrix.of fun i j => (entry ((4 * (n : ℤ)^4 + 1)) r e i j : ℝ)) * X *
          (Matrix.of fun i j => (entry 1 r (@full n) i j : ℝ)) * Xᵀ) := by
  rw [cast_A, cast_B, cast_threshold]
  exact decision r e hu k

#print axioms distance_bound
#print axioms rounding_bound
#print axioms sign_score
#print axioms decision_gap
#print axioms optimal_gap
#print axioms floor_recovery
#print axioms integer_bounds
#print axioms threshold_bound
#print axioms integer_decision


/-- A direct diagonal certificate for the symmetric part (H+Hᵀ)/2.
Its entries lie in [m(n+1),2mn], and both endpoints occur. -/
def good (H : Mat (Fin n)) (m : ℝ) : Prop :=
  let C := (1/2 : ℝ) • (H + Hᵀ)
  let a := m * ((n : ℝ)+1)
  let b := m * (2*(n : ℝ))
  0 < a ∧ b / a < 2 ∧
    (∀ i j, i ≠ j → C i j = 0) ∧
    (∀ i, a ≤ C i i ∧ C i i ≤ b) ∧
    (∃ i, C i i = a) ∧ (∃ i, C i i = b)

lemma good_scaled (e : Graph n) (m : ℝ) (hm : 0 < m) :
    good (m • D n n + S e) m := by
  have hmat : (1/2 : ℝ) • ((m • D n n + S e) + (m • D n n + S e)ᵀ) = m • D n n := by
    rw [transpose_add, skewT]
    have ht : (m • D n n)ᵀ = m • D n n := by simp [D]
    rw [ht]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  unfold good
  rw [hmat]
  have ha : 0 < m * ((n : ℝ)+1) := by positivity
  have he (i : Fin n) : (m • D n n) i i = m * ((n : ℝ) + i.val + 1) := by
    simp [D,d]
  refine ⟨ha, (div_lt_iff₀ ha).mpr ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hm]
  · intro i j h
    simp [D,h]
  · intro i
    rw [he]
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α:=ℝ) i.val]) hm.le,
      mul_le_mul_of_nonneg_left (by linarith only [hi]) hm.le⟩
  · exact ⟨0, by simp [he]⟩
  · have hn := NeZero.pos n
    let last : Fin n := ⟨n-1,by omega⟩
    have heq : (last.val : ℝ)+1 = n := by
      have hv : last.val + 1 = n := by change n - 1 + 1 = n; omega
      exact_mod_cast hv
    refine ⟨last, ?_⟩
    rw [he]
    congr 1
    linarith only [heq]

theorem shifted (e : Graph n) (hu : upper e) (k : ℕ) :
    good (A n e) (M n) ∧ good (B n n) 1 ∧
    ((∃ s, k ≤ cutSize e s) ↔
      ∃ X : Mat (Fin n), Xᵀ * X = 1 ∧ level n e k - 2 ≤ val n e X) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  exact ⟨good_scaled e (M n) (by unfold M; positivity),
    by simpa [B,T] using good_scaled (@full n) 1 (by norm_num), decision n e hu k⟩

#print axioms shifted

end TraceOriginal

