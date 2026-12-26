module
/-
  Quantitative sharpness for the 4 x 4 coefficients in Section 5 of the manuscript.
  Indices start at zero. No limiting argument or spectral theorem is used.
  The relaxed feasible set uses real Kraus factors with both normalization
  equations. The extremal statement also works for any enclosing interval
  satisfying the two component bounds.
-/
public import TraceCut
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace TraceFour
open Matrix Finset
open scoped Matrix
abbrev I4 := Fin 4
abbrev M := Matrix I4 I4 ℝ

set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def h (t : ℝ) : I4 → ℝ := ![1+4*t, 3*t, 2*t, t]
def l (t : ℝ) : I4 → ℝ := ![3*t, t, 1+4*t, 2*t]
def c (t : ℝ) : I4 → ℝ := ![1+t, 1+t, 1, 1]
def H (t : ℝ) : M := diagonal (h t)
def K (t : ℝ) : M := diagonal (l t)
def S (t : ℝ) : M :=
  Matrix.of ![![0,-(1+t),0,0], ![1+t,0,0,0], ![0,0,0,-1], ![0,0,1,0]]
def T (t : ℝ) : M := (-(1:ℝ)/4) • S t
def bil (A B X : M) : ℝ := trace (A * X * B * Xᵀ)
def ortho (X : M) : Prop := Xᵀ * X = 1
def s (t : ℝ) (X : M) : ℝ := ∑ i, ∑ j, h t i * l t j * (X i j)^2
def minor (X : M) (i j : I4) : ℝ :=
  X i j * X (i+1) (j+1) - X i (j+1) * X (i+1) j
def k (t : ℝ) (X : M) : ℝ :=
  ((1+t)^2 * minor X 0 0 + (1+t) * (minor X 0 2 + minor X 2 0) + minor X 2 2) / 2
def f (t : ℝ) (X : M) : ℝ := s t X + k t X

theorem realization (t : ℝ) (X : M) :
    bil (H t) (K t) X = s t X ∧ bil (S t) (T t) X = k t X ∧
    bil (H t + S t) (K t + T t) X = f t X := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [bil, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.add_apply] <;>
    norm_num [f, s, k, minor, H, K, S, T, h, l,
      Fin.sum_univ_four, Matrix.diagonal_apply, show (2:I4)+1 = 3 by decide] <;> ring

def u (t : ℝ) : ℝ := 1+8*t+30*t^2
def v (t : ℝ) : ℝ := 1+t+t^2/2
def rowSq (X : M) (i : I4) : ℝ := ∑ j, (X i j)^2
def colSq (X : M) (j : I4) : ℝ := ∑ i, (X i j)^2
def dS (t : ℝ) (X : M) : ℝ :=
  ((∑ i, (h t i)^2 * rowSq X i) + ∑ j, (l t j)^2 * colSq X j) / 2
def dK (t : ℝ) (X : M) : ℝ :=
  ((∑ i, (c t i)^2 * rowSq X i) + ∑ j, (c t j)^2 * colSq X j) / 8

lemma unit_norm {X : M} (hx : ortho X) :
    (∀ i, rowSq X i = 1) ∧ (∀ j, colSq X j = 1) := by
  have hr : X * Xᵀ = 1 := mul_eq_one_comm.mp hx
  constructor
  · intro i
    simpa [rowSq, sq, Matrix.mul_apply] using congrArg (fun Y : M => Y i i) hr
  · intro j
    unfold ortho at hx
    simpa [colSq, sq, Matrix.mul_apply] using congrArg (fun Y : M => Y j j) hx

lemma prices (t : ℝ) {X : M} (hx : ortho X) : dS t X = u t ∧ dK t X = v t := by
  obtain ⟨hr,hc⟩ := unit_norm hx
  constructor <;> norm_num [dS, dK, hr, hc, u, v, h, l, c, Fin.sum_univ_four] <;> ring

lemma s_loss (t : ℝ) (X : M) :
    2 * (dS t X - s t X) = ∑ i, ∑ j, ((h t i - l t j) * X i j)^2 := by
  simp only [dS, s, rowSq, colSq, Fin.sum_univ_four]
  ring

lemma s_bounds {t : ℝ} (ht : 0 < t) (X : M) : 0 ≤ s t X ∧ s t X ≤ dS t X := by
  have hn (i : I4) : 0 ≤ h t i := by fin_cases i <;> simp [h] <;> positivity
  have ln (j : I4) : 0 ≤ l t j := by fin_cases j <;> simp [l] <;> positivity
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hn i) (ln j)) (sq_nonneg _)
  · have h0 : 0 ≤ 2 * (dS t X - s t X) := by
      rw [s_loss]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
    linarith

lemma s_equal {t : ℝ} (ht : 0 < t) {X : M} (he : s t X = dS t X) : k t X = 0 := by
  have z (i j : I4) (hne : h t i ≠ l t j) : X i j = 0 := by
    have h0 := (s_loss t X).symm
    rw [he, sub_self, mul_zero] at h0
    have hz := (sum_eq_zero_iff_of_nonneg (fun a _ =>
      sum_nonneg fun b _ => sq_nonneg ((h t a - l t b) * X a b))).mp h0 i (mem_univ _)
    have hz' := (sum_eq_zero_iff_of_nonneg (fun b _ =>
      sq_nonneg ((h t i - l t b) * X i b))).mp hz j (mem_univ _)
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hz')).resolve_left (sub_ne_zero.mpr hne)
  have z00 := z 0 0 (by norm_num [h,l]; linarith)
  have z01 := z 0 1 (by norm_num [h,l]; linarith)
  have z12 := z 1 2 (by norm_num [h,l]; linarith)
  have z13 := z 1 3 (by norm_num [h,l]; linarith)
  have z20 := z 2 0 (by norm_num [h,l]; linarith)
  have z21 := z 2 1 (by norm_num [h,l]; linarith)
  have z32 := z 3 2 (by norm_num [h,l]; linarith)
  have z33 := z 3 3 (by norm_num [h,l]; linarith)
  simp [k, minor, show (2:I4)+1 = 3 by decide, z00,z01,z12,z13,z20,z21,z32,z33]

/-- Two determinant inequalities at once. The cross-plane cost t^2 singles
    out the entry in the first row and third column. -/
def B (X : M) (i j : I4) : ℝ :=
  (X i j)^2 + (X i (j+1))^2 + (X (i+1) j)^2 + (X (i+1) (j+1))^2

lemma area (X : M) (i j : I4) :
    0 ≤ B X i j - 2*minor X i j ∧ 0 ≤ B X i j + 2*minor X i j := by
  unfold B minor
  constructor
  · linarith only [sq_nonneg (X i j - X (i+1) (j+1)), sq_nonneg (X i (j+1) + X (i+1) j)]
  · linarith only [sq_nonneg (X i j + X (i+1) (j+1)), sq_nonneg (X i (j+1) - X (i+1) j)]

def wB (t : ℝ) (X : M) : ℝ :=
    (1+t)^2 * B X 0 0 + (1+t) * (B X 0 2 + B X 2 0) + B X 2 2

lemma k_bounds {t : ℝ} (ht : 0 < t) (X : M) :
    -dK t X ≤ k t X ∧ t^2 * X 0 2 ^ 2 ≤ 8*(dK t X - k t X) := by
  have gap : 8*dK t X = 2*wB t X + t^2 * (B X 0 2 + B X 2 0) := by
    norm_num [dK,c,rowSq,colSq,Fin.sum_univ_four,wB,B,show (2:I4)+1 = 3 by decide]
    ring
  have cross : X 0 2 ^ 2 ≤ B X 0 2 + B X 2 0 := by
    unfold B
    linarith only [sq_nonneg (X 0 (2+1)),sq_nonneg (X (0+1) 2),
      sq_nonneg (X (0+1) (2+1)),sq_nonneg (X 2 0),sq_nonneg (X 2 (0+1)),
      sq_nonneg (X (2+1) 0),sq_nonneg (X (2+1) (0+1))]
  have hp : 0 ≤ 1+t := by linarith
  have g := mul_le_mul_of_nonneg_left cross (sq_nonneg t)
  have lo : -wB t X ≤ 4*k t X := by
    unfold wB k
    linarith only [mul_nonneg (sq_nonneg (1+t)) (area X 0 0).2,
      mul_nonneg hp (area X 0 2).2, mul_nonneg hp (area X 2 0).2, (area X 2 2).2]
  have hi : 4*k t X ≤ wB t X := by
    unfold wB k
    linarith only [mul_nonneg (sq_nonneg (1+t)) (area X 0 0).1,
      mul_nonneg hp (area X 0 2).1, mul_nonneg hp (area X 2 0).1, (area X 2 2).1]
  constructor
  · linarith only [gap, g, lo, mul_nonneg (sq_nonneg t) (sq_nonneg (X 0 2))]
  · linarith only [gap, g, hi]

/-- Missing the large entry entails a symmetric loss of at least (1+t)^2. -/
lemma missing {t : ℝ} (ht : 0 < t) {X : M} (hx : ortho X) (hz : X 0 2 = 0) :
    s t X + (1+t)^2 ≤ u t := by
  let a (i j : I4) := (if i = 0 then (1+t)^2 else (0:ℝ)) +
    (if j = 2 then (1+t)^2 else (0:ℝ))
  have pt (i j : I4) : a i j * (X i j)^2 ≤ ((h t i - l t j)*X i j)^2 := by
    rw [mul_pow]
    by_cases h0 : i = 0 ∧ j = 2
    · rw [h0.1,h0.2,hz]
      simp
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    fin_cases i <;> fin_cases j <;> norm_num at h0 <;> norm_num [a,h,l] <;>
      first | exact sq_nonneg _ | linarith only [ht, sq_nonneg t]
  have g : (∑ i, ∑ j, a i j * (X i j)^2) ≤ 2*(dS t X - s t X) := by
    rw [s_loss]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have z : (∑ i, ∑ j, a i j * (X i j)^2) =
      (1+t)^2 * (rowSq X 0 + colSq X 2) := by
    norm_num [a, rowSq, colSq, Fin.sum_univ_four]
    ring
  rw [z, (unit_norm hx).1, (unit_norm hx).2, (prices t hx).1] at g
  linarith

-- P aligns the symmetric spectra, E exchanges the two planes, D reverses them.
def P : M := Matrix.of ![![0,0,1,0], ![1,0,0,0], ![0,0,0,1], ![0,1,0,0]]
def E : M := Matrix.of ![![0,0,1,0], ![0,0,0,1], ![1,0,0,0], ![0,1,0,0]]
def D : M := diagonal ![1,-1,1,-1]

lemma p_orth : ortho P := by
  unfold ortho
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]

lemma e_orth : ortho E := by
  unfold ortho
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [E,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]

lemma d_orth : ortho D := by
  unfold ortho
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D,Matrix.mul_apply,Fin.sum_univ_four,
    Matrix.one_apply,Matrix.diagonal_apply]

lemma i_orth : ortho 1 := by simp [ortho]

def low (t : ℝ) : ℝ := 5*t+25*t^2-v t
def high (t : ℝ) : ℝ := 2+9*t+29*t^2

lemma scores (t : ℝ) :
    s t P = u t ∧ k t (1:M) = v t ∧ f t D = low t ∧ f t E = high t := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [s,k,f,h,l,P,D,E,minor,low,high,u,v,Matrix.one_apply,
      Matrix.diagonal_apply,Fin.sum_univ_four,show (2:I4)+1 = 3 by decide] <;> ring

def top (g : M → ℝ) (X : M) : Prop := ∀ Y, ortho Y → g Y ≤ g X
def chosen (t : ℝ) (X : M) : Prop := ortho X ∧ (top (s t) X ∨ top (k t) X)

theorem exact_selection {t : ℝ} (ht : 0 < t) :
    chosen t P ∧ f t P = u t ∧ ∀ X, chosen t X → f t X ≤ u t := by
  obtain ⟨sp,ki,_,_⟩ := scores t
  refine ⟨⟨p_orth, Or.inl ?_⟩, ?_, ?_⟩
  · intro Y hy
    exact (s_bounds ht Y).2.trans_eq ((prices t hy).1.trans sp.symm)
  · have hp := s_equal ht (sp.trans (prices t p_orth).1.symm)
    rw [f, sp, hp, add_zero]
  · rintro X ⟨hx,hx'⟩
    have ⟨ds,dk⟩ := prices t hx
    rcases hx' with hs | hk
    · have eq : s t X = dS t X :=
        le_antisymm (s_bounds ht X).2 (by rw [ds,← sp]; exact hs P p_orth)
      rw [f, s_equal ht eq, eq, ds, add_zero]
    · have hk1 := hk 1 i_orth
      rw [ki] at hk1
      have g := (k_bounds ht X).2
      rw [dk] at g
      have hu : k t X ≤ v t := by
        linarith only [g, mul_nonneg (sq_nonneg t) (sq_nonneg (X 0 2))]
      have hz : X 0 2 = 0 := by
        by_contra hn
        have hn' : 0 < t^2 * X 0 2 ^ 2 :=
          mul_pos (sq_pos_of_pos ht) (sq_pos_of_ne_zero hn)
        linarith
      have hh := missing ht hx hz
      unfold v at hu
      unfold f
      linarith only [hh, hu, ht, sq_nonneg t]

-- Both row and column equations for a factorization of the semidefinite lift.
def normalized {m : ℕ} (Z : Fin m → M) : Prop :=
  (∑ r, (Z r)ᵀ * Z r) = 1 ∧ (∑ r, Z r * (Z r)ᵀ) = 1

lemma sum_prices (t : ℝ) {m : ℕ} {Z : Fin m → M} (hn : normalized Z) :
    (∑ r, dS t (Z r)) = u t ∧ (∑ r, dK t (Z r)) = v t := by
  have rr (i : I4) : ∑ r, rowSq (Z r) i = 1 := by
    simpa [rowSq, sq, Matrix.sum_apply, Matrix.mul_apply] using
      congrArg (fun Y : M => Y i i) hn.2
  have cc (j : I4) : ∑ r, colSq (Z r) j = 1 := by
    simpa [colSq, sq, Matrix.sum_apply, Matrix.mul_apply] using
      congrArg (fun Y : M => Y j j) hn.1
  have row (w : I4 → ℝ) :
      (∑ r, ∑ i, w i ^ 2 * rowSq (Z r) i) = ∑ i, w i^2 := by
    rw [sum_comm]
    simp only [← Finset.mul_sum, rr, mul_one]
  have col (w : I4 → ℝ) :
      (∑ r, ∑ j, w j ^ 2 * colSq (Z r) j) = ∑ j, w j^2 := by
    rw [sum_comm]
    simp only [← Finset.mul_sum, cc, mul_one]
  constructor
  · simp only [dS, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, row, col]
    norm_num [u,h,l,Fin.sum_univ_four]
    ring
  · simp only [dK, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, row, col]
    norm_num [v,c,Fin.sum_univ_four]
    ring

def obj (t : ℝ) := bil (H t + S t) (K t + T t)
def feasible (t y : ℝ) : Prop := ∃ X, ortho X ∧ obj t X = y
def lifted (t y : ℝ) : Prop :=
  ∃ (m : ℕ) (Z : Fin m → M), normalized Z ∧ (∑ r, obj t (Z r)) = y

lemma embed {t y : ℝ} (hy : feasible t y) : lifted t y := by
  obtain ⟨X,hx,rfl⟩ := hy
  have hr : X * Xᵀ = 1 := mul_eq_one_comm.mp hx
  refine ⟨1,fun _ => X,?_,?_⟩
  · unfold ortho at hx
    simp [normalized,hx,hr]
  · simp

theorem bounds {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : lifted t y) :
    -v t ≤ y ∧ y ≤ u t + v t := by
  obtain ⟨m,Z,hn,rfl⟩ := hy
  obtain ⟨ps,pk⟩ := sum_prices t hn
  have pt (X : M) : -dK t X ≤ obj t X ∧ obj t X ≤ dS t X + dK t X := by
    rw [obj,(realization t X).2.2, f]
    have g := s_bounds ht X
    have w := k_bounds ht X
    constructor
    · linarith only [g.1,w.1]
    · linarith only [g.2,w.2,mul_nonneg (sq_nonneg t) (sq_nonneg (X 0 2))]
  rw [← ps, ← pk, ← sum_neg_distrib, ← sum_add_distrib]
  exact ⟨sum_le_sum fun r _ => (pt (Z r)).1, sum_le_sum fun r _ => (pt (Z r)).2⟩

lemma witnesses (t : ℝ) : feasible t (low t) ∧ feasible t (high t) := by
  obtain ⟨_,_,hd,he⟩ := scores t
  exact ⟨⟨D,d_orth,(realization t D).2.2.trans hd⟩,
    ⟨E,e_orth,(realization t E).2.2.trans he⟩⟩

lemma sandwich {t a b : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (ha : -v t ≤ a) (hl : a ≤ low t) (hh : high t ≤ b) (hb : b ≤ u t + v t) :
    a < b ∧ 2/3 < (u t-a)/(b-a) ∧ (u t-a)/(b-a) < 2/3+t := by
  have h1 : 2*(u t + v t) + low t < 3*u t := by
    unfold low u v
    linarith only [ht, sq_nonneg t]
  have h2 : u t < high t := by
    unfold u high
    linarith only [mul_le_mul_of_nonneg_left ht1 ht.le]
  have h3 : low t < u t := by
    unfold low u v
    linarith only [ht, sq_nonneg t]
  have hw : a < b := lt_trans (lt_of_le_of_lt hl h3) (lt_of_lt_of_le h2 hh)
  have hw' : 0 < high t + v t := by unfold high v; positivity
  refine ⟨hw, ?_, ?_⟩
  · apply (lt_div_iff₀ (sub_pos.mpr hw)).mpr
    linarith only [h1,hb,hl]
  · have cmp : (u t-a)/(b-a) ≤ (u t+v t)/(high t+v t) := by
      apply (div_le_div_iff₀ (sub_pos.mpr hw) hw').mpr
      have hv : 0 ≤ u t+v t := by unfold u v; positivity
      linarith only [mul_nonneg hv (sub_nonneg.mpr hh),
        mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h2.le)]
    apply lt_of_le_of_lt cmp
    apply (div_lt_iff₀ hw').mpr
    unfold u high v
    linarith only [ht, sq_nonneg t, mul_nonneg ht.le (sq_nonneg t),
      mul_nonneg ht.le (sq_nonneg (1-2*t))]


/-- All admissible sets of scores, including the two optimization ranges,
    are nonempty and bounded here. Suprema need no attainment hypothesis. -/
def ratioStatement (t ε : ℝ) (V : Set ℝ) : Prop :=
  sInf V < sSup V ∧ 2/3 < (u t - sInf V) / (sSup V - sInf V) ∧
    (u t - sInf V) / (sSup V - sInf V) < 2/3 + ε

theorem range_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (V : Set ℝ) (incl : ∀ y, feasible t y → y ∈ V) (rel : ∀ y ∈ V, lifted t y) :
    ratioStatement t t V := by
  have wl := incl (low t) (witnesses t).1
  have wh := incl (high t) (witnesses t).2
  have ne : V.Nonempty := ⟨low t, wl⟩
  have bl : ∀ y ∈ V, -v t ≤ y := fun y hy => (bounds ht (rel y hy)).1
  have bu : ∀ y ∈ V, y ≤ u t + v t := fun y hy => (bounds ht (rel y hy)).2
  exact sandwich ht ht1 (le_csInf ne bl) (csInf_le ⟨-v t, bl⟩ wl)
      (le_csSup ⟨u t + v t, bu⟩ wh) (csSup_le ne bu)

def selected (t : ℝ) (X : M) : Prop :=
  ortho X ∧ (top (bil (H t) (K t)) X ∨ top (bil (S t) (T t)) X)

lemma selected_iff (t : ℝ) (X : M) : selected t X ↔ chosen t X := by
  have e1 : bil (H t) (K t) = s t := funext fun Y => (realization t Y).1
  have e2 : bil (S t) (T t) = k t := funext fun Y => (realization t Y).2.1
  rw [selected, chosen, e1, e2]

def best (t : ℝ) : Prop :=
  (∃ X, selected t X ∧ obj t X = u t) ∧ (∀ X, selected t X → obj t X ≤ u t)

theorem quantitative {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    best t ∧ ratioStatement t t {y | feasible t y} ∧ ratioStatement t t {y | lifted t y} := by
  obtain ⟨hp,ep,all⟩ := exact_selection ht
  constructor
  · refine ⟨⟨P,(selected_iff t P).mpr hp,(realization t P).2.2.trans ep⟩,?_⟩
    intro X hx
    exact ((realization t X).2.2).trans_le (all X ((selected_iff t X).mp hx))
  · exact ⟨range_bound ht ht1 {y | feasible t y} (fun _ h => h) (fun _ h => embed h),
      range_bound ht ht1 {y | lifted t y} (fun _ h => embed h) (fun _ h => h)⟩

/-- A single four-dimensional instance works for both ranges. -/
theorem sharp (ε : ℝ) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ best t ∧
      ratioStatement t ε {y | feasible t y} ∧ ratioStatement t ε {y | lifted t y} := by
  let t := min ε 1
  have ht : 0 < t := lt_min he zero_lt_one
  have ht1 : t ≤ 1 := min_le_right _ _
  have hte : t ≤ ε := min_le_left _ _
  obtain ⟨hb, hf, hl⟩ := quantitative ht ht1
  have mono (V : Set ℝ) (hv : ratioStatement t t V) : ratioStatement t ε V :=
    ⟨hv.1, hv.2.1, lt_of_lt_of_le hv.2.2 (by linarith)⟩
  exact ⟨t,ht,ht1,hb,mono _ hf,mono _ hl⟩

#print axioms realization
#print axioms exact_selection
#print axioms bounds
#print axioms quantitative
#print axioms sharp

end TraceFour
