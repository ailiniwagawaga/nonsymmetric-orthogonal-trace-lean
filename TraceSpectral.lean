module
/- Algebraic identities and the two spectral estimates for the paper.
   Standard orthogonal changes of basis are given as data. -/
public import TraceCut

@[expose] public section
noncomputable section
namespace TraceSpectral
open Matrix Finset
open scoped Matrix
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def F (A B X : M n) : ℝ := trace (A * X * B * Xᵀ)
theorem procrustes (A B X : M n) (hx : Xᵀ * X = 1) :
    TraceCut.frobSq (Aᵀ - X * B * Xᵀ) =
    TraceCut.frobSq A + TraceCut.frobSq B - 2 * F A B X := by
  have ht : Xᵀ * (Xᵀ)ᵀ = 1 := by rw [transpose_transpose, hx]
  have h : TraceCut.frobSq (X * B) = TraceCut.frobSq B := by
    rw [← TraceCut.frob_trans (X * B), transpose_mul, TraceCut.frob_right _ _ ht,
      TraceCut.frob_trans]
  rw [TraceCut.frob_diff, TraceCut.frob_trans, TraceCut.frob_right _ _ ht, h,
    transpose_transpose, trace_mul_comm (X * B * Xᵀ) A]
  simp only [F, Matrix.mul_assoc]

lemma cross (A B X : M n) (ha : Aᵀ = A) (hb : Bᵀ = -B) :
    F A B X = 0 ∧ F B A X = 0 := by
  have aux (Y Z : M n) : F Y Z X = F Yᵀ Zᵀ X := by
    unfold F
    rw [← trace_transpose (Y * X * Z * Xᵀ)]
    simp only [transpose_mul, transpose_transpose]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm _ Yᵀ]
    simp only [Matrix.mul_assoc]
  have e := aux A B
  have g := aux B A
  simp only [ha, hb, F, Matrix.mul_neg, Matrix.neg_mul, trace_neg] at e g
  unfold F
  constructor <;> linarith

theorem split (H S K T X : M n) (hh : Hᵀ = H) (hs : Sᵀ = -S)
    (hk : Kᵀ = K) (ht : Tᵀ = -T) :
    F (H+S) (K+T) X = F H K X + F S T X := by
  have h := (cross H T X hh ht).1
  have k := (cross K S X hk hs).2
  unfold F at *
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, h, k, zero_add, add_zero]

def ext (h : Fin n → ℝ) (i : ℕ) : ℝ := if hi : i < n then h ⟨i,hi⟩ else 0

def price (h k : Fin n → ℝ) (i : ℕ) :=
  ∑ r ∈ range i, (ext h (r+1) - ext h r) * ext k r

lemma mono_ext {h : Fin n → ℝ} (hh : Antitone h) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    ext h j ≤ ext h i := by
  simpa [ext,hj,lt_of_le_of_lt hij hj] using
    (hh (a := ⟨i,lt_of_le_of_lt hij hj⟩) (b := ⟨j,hj⟩) hij)

lemma dual {h k : Fin n → ℝ} (hh : Antitone h) (hk : Antitone k) (i j : Fin n) :
    h i * k j ≤ price h k i.val + (h j * k j - price h k j.val) := by
  let g := fun r => price h k r - ext h r * ext k j.val
  have left (r : ℕ) (hr : r < j.val) : g (r+1) ≤ g r := by
    have e := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (mono_ext hh (Nat.le_succ r) (by omega)))
      (sub_nonneg.mpr (mono_ext hk hr.le j.isLt))
    simp only [g, price, Finset.sum_range_succ]
    linarith only [e]
  have right (r : ℕ) (hr : j.val ≤ r) (hr' : r+1 < n) : g r ≤ g (r+1) := by
    have e := mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (mono_ext hh (Nat.le_succ r) hr'))
      (sub_nonpos.mpr (mono_ext hk hr (by omega)))
    simp only [g, price, Finset.sum_range_succ]
    linarith only [e]
  have u : g j.val ≤ g i.val := by
    rcases le_total i.val j.val with a | a
    · suffices ∀ r, i.val ≤ r → r ≤ j.val → g r ≤ g i.val from this _ a le_rfl
      intro r ar
      induction r, ar using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ r _ ih => exact fun hr => (left r hr).trans (ih (by omega))
    · suffices ∀ r, j.val ≤ r → r < n → g j.val ≤ g r from this _ a i.isLt
      intro r ar
      induction r, ar using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ r h' ih => exact fun hr => (ih (by omega)).trans (right r h' hr)
  simp [g, ext, i.isLt, j.isLt] at u
  linarith only [u]

def DS (D : M n) : Prop :=
  (∀ i j, 0 ≤ D i j) ∧ (∀ i, ∑ j, D i j = 1) ∧ (∀ j, ∑ i, D i j = 1)

theorem rearrange {h k : Fin n → ℝ} (hh : Antitone h) (hk : Antitone k)
    {D : M n} (hd : DS D) :
    ∑ i, ∑ j, h i * k j * D i j ≤ ∑ i, h i * k i := by
  let p (i : Fin n) := price h k i.val
  let q (j : Fin n) := h j * k j - p j
  calc
    _ ≤ ∑ i, ∑ j, (p i + q j) * D i j :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (dual hh hk i j) (hd.1 i j)
    _ = ∑ i, h i * k i := by
      simp only [add_mul, sum_add_distrib]
      rw [sum_comm (f := fun i j => q j * D i j)]
      simp only [← Finset.mul_sum, hd.2.1, hd.2.2, mul_one]
      simp only [q, Finset.sum_sub_distrib]
      ring

variable {m : ℕ}
def normed (Z : Fin m → M n) : Prop :=
  (∑ r, (Z r)ᵀ * Z r) = 1 ∧ (∑ r, Z r * (Z r)ᵀ) = 1

def weights (Z : Fin m → M n) : M n :=
  Matrix.of fun i j => ∑ r, (Z r i j)^2

theorem weightDS {Z : Fin m → M n} (hz : normed Z) : DS (weights Z) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    change 0 ≤ ∑ r, (Z r i j)^2
    exact sum_nonneg fun _ _ => sq_nonneg _
  · intro i
    simp only [weights, of_apply]
    rw [sum_comm]
    simpa [sq,Matrix.sum_apply,Matrix.mul_apply] using congrArg (fun V : M n => V i i) hz.2
  · intro j
    simp only [weights, of_apply]
    rw [sum_comm]
    simpa [sq,Matrix.sum_apply,Matrix.mul_apply] using congrArg (fun V : M n => V j j) hz.1

theorem rearrange_min {h k : Fin n → ℝ} (hh : Antitone h) (hk : Antitone k)
    {D : M n} (hd : DS D) :
    ∑ i, h i * k i.rev ≤ ∑ i, ∑ j, h i * k j * D i j := by
  let E : M n := Matrix.of fun i j => D i j.rev
  have he : DS E := by
    refine ⟨fun i j => hd.1 i j.rev,?_,fun j => hd.2.2 j.rev⟩
    intro i
    exact (Equiv.sum_comp Fin.revPerm (fun j => D i j)).trans (hd.2.1 i)
  have hk' : Antitone (fun i : Fin n => -k i.rev) :=
    fun _ _ hij => neg_le_neg (hk (Fin.rev_le_rev.mpr hij))
  have e := rearrange hh hk' he
  have re (i : Fin n) :
      ∑ j : Fin n, h i * k j.rev * D i j.rev = ∑ j, h i * k j * D i j :=
    Equiv.sum_comp Fin.revPerm (fun j => h i * k j * D i j)
  simp only [E,of_apply,mul_neg,neg_mul,sum_neg_distrib,re,neg_le_neg_iff] at e
  exact e

def val (A B : M n) (Z : Fin m → M n) := ∑ r, F A B (Z r)
def pay (a b : Fin n → ℝ) (X : M n) := ∑ i, ∑ j, a i * b j * (X i j)^2

lemma total (a b : Fin n → ℝ) (Z : Fin m → M n) :
    ∑ r, pay a b (Z r) = ∑ i, ∑ j, a i * b j * weights Z i j := by
  unfold pay
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [weights,of_apply,mul_sum]

lemma diag_score (a b : Fin n → ℝ) (X : M n) :
    F (diagonal a) (diagonal b) X = pay a b X := by
  unfold F pay
  rw [Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,diagonal_mul,transpose_apply]
  ring

theorem symmetric {Z : Fin m → M n} (hz : normed Z)
    {a b : Fin n → ℝ} (ha : Antitone a) (hb : Antitone b) :
    ∑ i, a i * b i.rev ≤ val (diagonal a) (diagonal b) Z ∧
    val (diagonal a) (diagonal b) Z ≤ ∑ i, a i * b i := by
  simp only [val,diag_score,total]
  exact ⟨rearrange_min ha hb (weightDS hz), rearrange ha hb (weightDS hz)⟩

/-- The real skew canonical blocks are signed weighted transpositions.
    The two coefficients have opposite row/column conventions. -/
def rowM (p : Equiv.Perm (Fin n)) (a : Fin n → ℝ) : M n :=
  Matrix.of fun i j => if j = p i then a i else 0
def colM (p : Equiv.Perm (Fin n)) (b : Fin n → ℝ) : M n :=
  Matrix.of fun i j => if i = p j then b j else 0

lemma sparse_score (p : Equiv.Perm (Fin n)) (a b : Fin n → ℝ) (X : M n) :
    F (rowM p a) (colM p b) X =
      ∑ i, ∑ j, (a i * b j) * X (p i) (p j) * X i j := by
  unfold F
  rw [Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, rowM, colM, ite_mul, mul_ite]
  exact Or.inl (by ring)

lemma skew_pay (p : Equiv.Perm (Fin n)) (a b : Fin n → ℝ)
    (ha : ∀ i, |a (p i)| = |a i|) (hb : ∀ j, |b (p j)| = |b j|) (X : M n) :
    |F (rowM p a) (colM p b) X| ≤ pay (fun i => |a i|) (fun j => |b j|) X := by
  let w (i j : Fin n) := |a i| * |b j| * (X i j)^2
  have rp (i : Fin n) : ∑ j, w (p i) (p j) = ∑ j, w (p i) j := Equiv.sum_comp p (w (p i))
  have r : (∑ i, ∑ j, w (p i) (p j)) = (∑ i, ∑ j, w i j) := by
    simp only [rp]
    exact Equiv.sum_comp p (fun i => ∑ j, w i j)
  rw [sparse_score]
  calc
    _ ≤ ∑ i, ∑ j, (w (p i) (p j) + w i j) * (1/2) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun j _ => ?_
      simp only [abs_mul,w,ha,hb]
      have c := mul_nonneg (mul_nonneg (abs_nonneg (a i)) (abs_nonneg (b j)))
        (sq_nonneg (|X (p i) (p j)| - |X i j|))
      rw [sub_sq, sq_abs,sq_abs] at c
      linarith only [c]
    _ = _ := by
      simp only [← Finset.sum_mul, Finset.sum_add_distrib,r]
      change (pay (fun i => |a i|) (fun j => |b j|) X +
        pay (fun i => |a i|) (fun j => |b j|) X) * _ = _
      ring

theorem skew {Z : Fin m → M n} (hz : normed Z)
    (p : Equiv.Perm (Fin n)) (a b : Fin n → ℝ)
    (ha : ∀ i, |a (p i)| = |a i|) (hb : ∀ j, |b (p j)| = |b j|)
    (sa : Antitone (fun i => |a i|)) (sb : Antitone (fun i => |b i|)) :
    |val (rowM p a) (colM p b) Z| ≤ ∑ i, |a i| * |b i| := by
  unfold val
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := univ) (fun r _ => skew_pay p a b ha hb (Z r))).trans
  rw [total]
  exact rearrange sa sb (weightDS hz)

/-- Simultaneous left and right changes of coordinates of every factor. -/
def changeBasis (P Q : M n) (Z : Fin m → M n) (r : Fin m) := Pᵀ * Z r * Q

lemma change_norm {Z : Fin m → M n} (hz : normed Z) {P Q : M n}
    (hp : Pᵀ * P = 1) (hq : Qᵀ * Q = 1) : normed (changeBasis P Q Z) := by
  have pp : P * Pᵀ = 1 := mul_eq_one_comm.mp hp
  have qq : Q * Qᵀ = 1 := mul_eq_one_comm.mp hq
  have col (X : M n) : (Pᵀ * X * Q)ᵀ * (Pᵀ * X * Q) = Qᵀ * (Xᵀ * X) * Q := by
    simp only [transpose_mul,transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P Pᵀ,pp,one_mul]
  have row (X : M n) : (Pᵀ * X * Q) * (Pᵀ * X * Q)ᵀ = Pᵀ * (X * Xᵀ) * P := by
    simp only [transpose_mul,transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ,qq,one_mul]
  constructor
  · simp only [changeBasis,col,← Matrix.sum_mul,← Matrix.mul_sum,hz.1,mul_one,hq]
  · simp only [changeBasis,row,← Matrix.sum_mul,← Matrix.mul_sum,hz.2,mul_one,hp]

lemma change_val (A B : M n) (Z : Fin m → M n) {P Q : M n}
    (hp : Pᵀ * P = 1) (hq : Qᵀ * Q = 1) :
    val (Pᵀ * A * P) (Qᵀ * B * Q) (changeBasis P Q Z) = val A B Z := by
  have pp : P * Pᵀ = 1 := mul_eq_one_comm.mp hp
  have qq : Q * Qᵀ = 1 := mul_eq_one_comm.mp hq
  unfold val
  apply sum_congr rfl
  intro r _
  simp only [F,changeBasis,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P Pᵀ,pp,one_mul,← Matrix.mul_assoc Q Qᵀ,qq,one_mul,
      ← Matrix.mul_assoc Q Qᵀ,qq,one_mul, trace_mul_comm Pᵀ]
  simp only [Matrix.mul_assoc,pp,mul_one]

/-- With the two ordinary spectral decompositions as data, the same
    endpoints bound every normalized family, of any finite size. -/
theorem spectral_bounds {Z : Fin m → M n} (hz : normed Z)
    {H K S T : M n} (hh : Hᵀ = H) (hk : Kᵀ = K) (hs : Sᵀ = -S) (ht : Tᵀ = -T)
    {P Q R W : M n} (hp : Pᵀ * P = 1) (hq : Qᵀ * Q = 1)
    (hr : Rᵀ * R = 1) (hw : Wᵀ * W = 1)
    {h k : Fin n → ℝ} (sh : Antitone h) (sk : Antitone k)
    (eh : Pᵀ * H * P = diagonal h) (ek : Qᵀ * K * Q = diagonal k)
    (p : Equiv.Perm (Fin n)) (a b : Fin n → ℝ)
    (ha : ∀ i, |a (p i)| = |a i|) (hb : ∀ j, |b (p j)| = |b j|)
    (sa : Antitone (fun i => |a i|)) (sb : Antitone (fun i => |b i|))
    (es : Rᵀ * S * R = rowM p a) (et : Wᵀ * T * W = colM p b) :
    (∑ i, h i * k i.rev) - (∑ i, |a i| * |b i|) ≤ val (H+S) (K+T) Z ∧
    val (H+S) (K+T) Z ≤ (∑ i, h i * k i) + ∑ i, |a i| * |b i| := by
  have c := symmetric (change_norm hz hp hq) sh sk
  rw [← eh,← ek,change_val H K Z hp hq] at c
  have d := skew (change_norm hz hr hw) p a b ha hb sa sb
  rw [← es,← et,change_val S T Z hr hw,abs_le] at d
  have e : val (H+S) (K+T) Z = val H K Z + val S T Z := by
    simp only [val,fun X => split H S K T X hh hs hk ht, sum_add_distrib]
  rw [e]
  constructor <;> linarith only [c.1,c.2,d.1,d.2]


/-- Permutation matrices attain both symmetric bounds in the indicated bases. -/
def permMat (p : Equiv.Perm (Fin n)) : M n := rowM p (fun _ => 1)
lemma perm_orth (p : Equiv.Perm (Fin n)) :
    (permMat p)ᵀ * permMat p = 1 := by
  apply mul_eq_one_comm.mp
  ext i j
  simp [permMat,rowM,Matrix.mul_apply,Matrix.one_apply, eq_comm]

lemma perm_score (h k : Fin n → ℝ) (p : Equiv.Perm (Fin n)) :
    F (diagonal h) (diagonal k) (permMat p) = ∑ i, h i * k (p i) := by
  rw [diag_score]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (p i)]
  · simp [permMat,rowM]
  · intro j _ hj
    simp [permMat,rowM,hj]
  · simp

/-- Transpositions encode the two coordinates of each skew plane. A
    reflection in each occupied plane attains the upper bound. -/
theorem paired (p : Equiv.Perm (Fin n)) (a b : Fin n → ℝ)
    (hs : ∀ i, a i * b i = -(|a i| * |b i|))
    (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1)
    (flip : ∀ i, a i * b i ≠ 0 → d (p i) * d i = -1) :
    (diagonal d)ᵀ * diagonal d = 1 ∧
    F (rowM p a) (colM p b) (diagonal d) = ∑ i, |a i| * |b i| ∧
    F (rowM p a) (colM p b) 1 = -(∑ i, |a i| * |b i|) := by
  have sc (u : Fin n → ℝ) : F (rowM p a) (colM p b) (diagonal u) =
      ∑ i, a i * b i * (u (p i) * u i) := by
    rw [sparse_score]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · simp [mul_assoc]
    · intro j _ h
      simp [Ne.symm h]
    · simp
  refine ⟨?_,?_,?_⟩
  · ext i j
    rw [diagonal_transpose,diagonal_mul,Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simpa [sq] using hd i
    · simp [h]
  · rw [sc]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : a i * b i = 0
    · rw [h,zero_mul]; linarith only [hs i, h]
    · rw [flip i h,hs]; ring
  · have eq : (1 : M n) = diagonal (fun _ => (1 : ℝ)) := by simp
    rw [eq,sc]
    simp only [mul_one,hs,sum_neg_distrib]

#print axioms perm_orth
#print axioms perm_score
#print axioms paired
#print axioms procrustes
#print axioms split
#print axioms rearrange
#print axioms spectral_bounds
end TraceSpectral
