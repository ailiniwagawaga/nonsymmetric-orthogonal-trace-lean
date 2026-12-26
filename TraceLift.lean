module
/-
For the two-sided trace problem, a semidefinite lift with both partial traces
fixed is equivalent to a normalized finite family of real matrices. Entries
are indexed by (row, column). We prove the Gram factorization from positivity
of the real quadratic form, including singular pivots. No spectral assumption
is needed. The last theorem uses the actual lifted objective of Section 2
in the simultaneous sharpness theorem of Section 5.
-/
public import TraceFour

@[expose] public section
noncomputable section
namespace TraceLift
open Matrix Finset
open scoped Matrix

set_option maxHeartbeats 1000000
set_option maxRecDepth 2500

/- A short completeness argument keeps the proof independent of operator theory. -/
private lemma positive_root (a : ℝ) (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ r ^ 2 = a := by
  let S : Set ℝ := {z | 0 ≤ z ∧ z ^ 2 ≤ a}
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using ha.le⟩
  have hb : BddAbove S := by
    refine ⟨a + 1, ?_⟩
    intro y hy
    nlinarith [hy.2, sq_nonneg (y - 1)]
  let x := sSup S
  have hx : 0 ≤ x := le_csSup hb h0
  have hlo : a ≤ x ^ 2 := by
    by_contra! h
    let d := (a - x ^ 2) / (2 * x + 1 + (a - x ^ 2))
    have he : 0 < a - x ^ 2 := sub_pos.mpr h
    have hp : 0 < 2 * x + 1 + (a - x ^ 2) := by linarith
    have hd : 0 < d := div_pos he hp
    have hd1 : d < 1 := (div_lt_iff₀ hp).mpr (by linarith)
    have heq : d * (2 * x + 1 + (a - x ^ 2)) = a - x ^ 2 :=
      div_mul_cancel₀ _ hp.ne'
    have hs : x + d ∈ S := by
      refine ⟨by linarith, ?_⟩
      nlinarith only [heq, mul_pos hd he, mul_pos hd (sub_pos.mpr hd1)]
    have : x + d ≤ x := le_csSup hb hs
    linarith
  have hpos : 0 < x := lt_of_le_of_ne hx (by intro h; rw [← h] at hlo; norm_num at hlo; linarith)
  refine ⟨x, hpos, le_antisymm ?_ hlo⟩
  have hx' : x ≤ (a + x ^ 2) / (2 * x) := by
    refine csSup_le ⟨0, h0⟩ ?_
    intro y hy
    apply (le_div_iff₀ (by positivity : 0 < 2 * x)).mpr
    nlinarith only [hy.2, sq_nonneg (x - y)]
  nlinarith only [(le_div_iff₀ (by positivity : 0 < 2 * x)).mp hx']

section Gram
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev Sq (α : Type) := Matrix α α ℝ

def form (W : Sq α) (x y : α → ℝ) := ∑ i, ∑ j, x i * W i j * y j

/-- Standard positive semidefiniteness over the reals, written entrywise. -/
def PSD (W : Sq α) : Prop :=
  (∀ i j, W i j = W j i) ∧ (∀ x, 0 ≤ form W x x)

def atom (x : α → ℝ) : Sq α := Matrix.of fun i j => x i * x j

private def axis (p : α) (a : ℝ) : α → ℝ := fun i => if p = i then a else 0

private lemma axis_form (W : Sq α) (p : α) (a : ℝ) (x : α → ℝ) :
    form W (axis p a) x = a * ∑ j, W p j * x j := by
  simp [form, axis, Finset.mul_sum, mul_assoc, ite_mul]

omit [DecidableEq α] in
private lemma form_swap {W : Sq α} (h : ∀ i j, W i j = W j i) (x y : α → ℝ) :
    form W x y = form W y x := by
  unfold form
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

private lemma axis_diag (W : Sq α) (p : α) (a : ℝ) :
    form W (axis p a) (axis p a) = a ^ 2 * W p p := by
  rw [axis_form]
  simp [axis, mul_ite]
  ring

private lemma vary {W : Sq α} (h : PSD W) (p : α) (a : ℝ) (x : α → ℝ) :
    0 ≤ form W x x + 2 * a * (∑ j, W p j * x j) + a ^ 2 * W p p := by
  have expand :
      form W (x + axis p a) (x + axis p a) =
        form W x x + form W (axis p a) x + form W x (axis p a)
        + form W (axis p a) (axis p a) := by
    simp only [form, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
    ring
  have ht := h.2 (x + axis p a)
  rw [expand, form_swap h.1 x (axis p a), axis_diag, axis_form] at ht
  linarith only [ht]

private lemma vanishing {W : Sq α} (h : PSD W) (p : α) (hz : W p p = 0) (j : α) :
    W p j = 0 := by
  by_contra hj
  let a := -(W j j + 1) / (2 * W p j)
  have hr : a * (2 * W p j) = -(W j j + 1) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hj)
  have ht := vary h p a (axis j 1)
  rw [axis_diag, hz] at ht
  simp [axis, mul_ite] at ht
  linarith only [ht, hr]

omit [DecidableEq α] in
private lemma form_sub_atom (W : Sq α) (x u : α → ℝ) :
    form (W - atom u) x x = form W x x - (∑ i, u i * x i) ^ 2 := by
  simp only [form, Matrix.sub_apply, atom, Matrix.of_apply, mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  rw [sq, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- Remove one rank-one summand by a positive pivot. Zero columns stay zero. -/
private lemma pivot {W : Sq α} (h : PSD W) (p : α) (hp : 0 < W p p) :
    ∃ u : α → ℝ, PSD (W - atom u) ∧ (∀ j, (W - atom u) p j = 0) ∧
      (∀ i, (∀ j, W i j = 0) → ∀ j, (W - atom u) i j = 0) := by
  obtain ⟨a,ha,ha2⟩ := positive_root (W p p) hp
  let u : α → ℝ := fun j => W p j / a
  refine ⟨u, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    simp only [Matrix.sub_apply, atom, Matrix.of_apply]
    rw [h.1 i j, mul_comm (u i) (u j)]
  · intro x
    let z := ∑ j, W p j * x j
    have hu : (∑ j, u j * x j) = z / a := by
      simp only [u, z, div_eq_mul_inv, Finset.sum_mul]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [form_sub_atom, hu]
    have hq := vary h p (-z / a ^ 2) x
    have eq : form W x x + 2 * (-z / a ^ 2) * z + (-z / a ^ 2) ^ 2 * W p p =
        form W x x - (z / a) ^ 2 := by
      rw [← ha2]
      field_simp
      ring
    exact hq.trans_eq eq
  · intro j
    simp only [Matrix.sub_apply, atom, Matrix.of_apply, u]
    have hq : W p p / a = a := (div_eq_iff ha.ne').mpr (by rw [← sq, ha2])
    rw [hq]
    field_simp
    ring
  · intro i hi j
    simp only [Matrix.sub_apply, atom, Matrix.of_apply, u, h.1 p i, hi, zero_div, zero_mul,
      sub_zero]

/-- Induction on a set of possibly nonzero rows includes the singular case. -/
private lemma factor_on (s : Finset α) (W : Sq α) (h : PSD W)
    (hs : ∀ i, i ∉ s → ∀ j, W i j = 0) :
    ∃ (m : ℕ) (u : Fin m → α → ℝ), W = ∑ r, atom (u r) := by
  induction s using Finset.induction_on generalizing W with
  | empty =>
    refine ⟨0, fun _ _ => 0, ?_⟩
    ext i j
    simp [hs i (by simp)]
  | @insert i s _ ih =>
    have hii : 0 ≤ W i i := by
      have hq := h.2 (axis i 1)
      rw [axis_diag, one_pow, one_mul] at hq
      exact hq
    rcases eq_or_lt_of_le hii with hz|hp
    · refine ih W h ?_
      intro a ha
      by_cases he : a = i
      · subst a
        exact vanishing h i hz.symm
      · exact hs a (by simp [he,ha])
    · obtain ⟨v, hv, hi, hprev⟩ := pivot h i hp
      have fs : ∀ a, a ∉ s → ∀ j, (W - atom v) a j = 0 := by
        intro a ha
        by_cases he : a = i
        · subst a
          exact hi
        · exact hprev a (hs a (by simp [he,ha]))
      obtain ⟨m,u,hu⟩ := ih _ hv fs
      refine ⟨m+1, Fin.cons v u, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← hu]
      abel

theorem gram_decomposition {W : Sq α} (h : PSD W) :
    ∃ (m : ℕ) (u : Fin m → α → ℝ), W = ∑ r, atom (u r) :=
  factor_on univ W h (by simp)

omit [DecidableEq α] in
theorem psd_of_gram {m : ℕ} (u : Fin m → α → ℝ) : PSD (∑ r, atom (u r)) := by
  constructor
  · intro i j
    simp only [Matrix.sum_apply, atom, Matrix.of_apply]
    exact sum_congr rfl fun r _ => mul_comm _ _
  · intro x
    have hsum : form (∑ r, atom (u r)) x x = ∑ r, form (atom (u r)) x x := by
      simp only [form, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      rw [show (∑ r, ∑ i, ∑ j, x i * atom (u r) i j * x j) =
          ∑ i, ∑ r, ∑ j, x i * atom (u r) i j * x j from sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    rw [hsum]
    refine sum_nonneg fun r _ => ?_
    have he : form (atom (u r)) x x = (∑ j, u r j * x j)^2 := by
      simp only [form, atom, Matrix.of_apply]
      rw [sq, Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    exact he.symm ▸ sq_nonneg _

end Gram

section Relaxation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Lift (ι : Type) := Sq (ι × ι)
def vec (X : Sq ι) (p : ι × ι) : ℝ := X p.1 p.2

def columnTrace (W : Lift ι) : Sq ι := Matrix.of fun i j => ∑ a, W (a,i) (a,j)
def rowTrace (W : Lift ι) : Sq ι := Matrix.of fun i j => ∑ a, W (i,a) (j,a)

/-- Both lifted orthogonality equations are required. -/
def admissible (W : Lift ι) : Prop := PSD W ∧ columnTrace W = 1 ∧ rowTrace W = 1

/-- Entry ((i,j),(a,b)) of (Bᵀ ⊗ A + B ⊗ Aᵀ)/2 in columnwise vectorization. -/
def coefficient (A B : Sq ι) : Lift ι := Matrix.of fun p q =>
  (A p.1 q.1 * B q.2 p.2 + A q.1 p.1 * B p.2 q.2) / 2

/-- With coordinate (i,j) indexing row i of column j, j indexes the
    outer block and i indexes the position within that block. -/
def kron (B A : Sq ι) : Lift ι := Matrix.of fun p q => B p.2 q.2 * A p.1 q.1

omit [DecidableEq ι] [Fintype ι] in
theorem coefficient_eq (A B : Sq ι) :
    coefficient A B = ((1 : ℝ)/2) • (kron Bᵀ A + kron B Aᵀ) := by
  ext p q
  simp only [coefficient, kron, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

def inner (C W : Lift ι) : ℝ := ∑ p, ∑ q, C p q * W p q
def objective (A B X : Sq ι) : ℝ := trace (A * X * B * Xᵀ)
def values (A B : Sq ι) : Set ℝ :=
  {y | ∃ W, admissible W ∧ inner (coefficient A B) W = y}

def normalized {m : ℕ} (Z : Fin m → Sq ι) : Prop :=
  (∑ r, (Z r)ᵀ * Z r) = 1 ∧ (∑ r, Z r * (Z r)ᵀ) = 1

def lift {m : ℕ} (Z : Fin m → Sq ι) : Lift ι := ∑ r, atom (vec (Z r))

omit [DecidableEq ι] in
/-- The symmetrized coefficient represents the unmodified two-sided trace. -/
theorem objective_atom (A B X : Sq ι) :
    inner (coefficient A B) (atom (vec X)) = objective A B X := by
  let t (p q : ι × ι) := A p.1 q.1 * B q.2 p.2 * (vec X p * vec X q)
  have hsum : (∑ p, ∑ q, t p q) = objective A B X := by
    simp only [t, vec, Fintype.sum_prod_type, objective, trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    ring
  have hrev : (∑ p, ∑ q, t q p) = objective A B X := sum_comm.trans hsum
  have hpq (p q : ι × ι) :
      coefficient A B p q * atom (vec X) p q = (t p q + t q p) * (1/2 : ℝ) := by
    simp only [coefficient, Matrix.of_apply, atom, t]
    ring
  simp only [inner, hpq, ← Finset.sum_mul, Finset.sum_add_distrib, hsum, hrev]
  ring

omit [DecidableEq ι] in
theorem vectorized (A B X : Sq ι) :
    form (((1 : ℝ)/2) • (kron Bᵀ A + kron B Aᵀ)) (vec X) (vec X) = objective A B X := by
  rw [← coefficient_eq, ← objective_atom]
  simp only [form, inner, atom, Matrix.of_apply]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

omit [DecidableEq ι] in
theorem objective_lift {m : ℕ} (A B : Sq ι) (Z : Fin m → Sq ι) :
    inner (coefficient A B) (lift Z) = ∑ r, objective A B (Z r) := by
  simp only [← objective_atom, inner, lift, Matrix.sum_apply, Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin m)))]
  exact sum_congr rfl fun p _ => sum_comm

omit [DecidableEq ι] in
theorem column_lift {m : ℕ} (Z : Fin m → Sq ι) :
    columnTrace (lift Z) = ∑ r, (Z r)ᵀ * Z r := by
  ext i j
  simp only [columnTrace, Matrix.of_apply, lift, Matrix.sum_apply, atom, vec, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact sum_comm

omit [DecidableEq ι] in
theorem row_lift {m : ℕ} (Z : Fin m → Sq ι) :
    rowTrace (lift Z) = ∑ r, Z r * (Z r)ᵀ := by
  ext i j
  simp only [rowTrace, Matrix.of_apply, lift, Matrix.sum_apply, atom, vec, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact sum_comm

theorem admissible_lift_iff {m : ℕ} (Z : Fin m → Sq ι) :
    admissible (lift Z) ↔ normalized Z := by
  have hpsd : PSD (lift Z) := psd_of_gram fun r => vec (Z r)
  simp only [admissible, normalized, column_lift, row_lift, hpsd, true_and]

theorem factorization_iff (W : Lift ι) :
    admissible W ↔ ∃ (m : ℕ) (Z : Fin m → Sq ι), normalized Z ∧ W = lift Z := by
  constructor
  · intro h
    obtain ⟨m,u,hu⟩ := gram_decomposition h.1
    let Z (r : Fin m) : Sq ι := Matrix.of fun i j => u r (i,j)
    have he : W = lift Z := hu
    exact ⟨m,Z,(admissible_lift_iff Z).mp (he ▸ h),he⟩
  · rintro ⟨m,Z,hZ,rfl⟩
    exact (admissible_lift_iff Z).mpr hZ

theorem values_iff (A B : Sq ι) (y : ℝ) :
    y ∈ values A B ↔
      ∃ (m : ℕ) (Z : Fin m → Sq ι), normalized Z ∧ (∑ r, objective A B (Z r)) = y := by
  constructor
  · rintro ⟨W,hw,rfl⟩
    obtain ⟨m,Z,hZ,rfl⟩ := (factorization_iff W).mp hw
    exact ⟨m,Z,hZ,(objective_lift A B Z).symm⟩
  · rintro ⟨m,Z,hZ,rfl⟩
    exact ⟨lift Z,(admissible_lift_iff Z).mpr hZ,objective_lift A B Z⟩

theorem rank_one_embedding (A B X : Sq ι) (hx : Xᵀ * X = 1) :
    admissible (atom (vec X)) ∧ inner (coefficient A B) (atom (vec X)) = objective A B X := by
  refine ⟨?_,objective_atom A B X⟩
  have hr : X * Xᵀ = 1 := mul_eq_one_comm.mp hx
  have hn : normalized (fun _ : Fin 1 => X) := by simp [normalized, hx, hr]
  simpa [lift] using (admissible_lift_iff _).mpr hn

theorem contains_trace (A B X : Sq ι) (hx : Xᵀ * X = 1) :
    objective A B X ∈ values A B :=
  ⟨_,rank_one_embedding A B X hx⟩

theorem trace_lifted {W : Lift ι} (hw : admissible W) :
    trace W = (Fintype.card ι : ℝ) := by
  have h := congrArg Matrix.trace hw.2.2
  simpa [rowTrace, trace, Fintype.sum_prod_type] using h

end Relaxation

/-- Match the formerly factorized value set to the PSD problem of Section 2. -/
theorem four_values (t : ℝ) :
    values (TraceFour.H t + TraceFour.S t) (TraceFour.K t + TraceFour.T t) =
      {y | TraceFour.lifted t y} := by
  ext y
  exact values_iff _ _ y

/-- A single four-dimensional pair witnesses sharpness for the exact
    feasible objective range and for the original lifted semidefinite range. -/
theorem sharp_sdp (ε : ℝ) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ TraceFour.best t ∧
      TraceFour.ratioStatement t ε {y | TraceFour.feasible t y} ∧
      TraceFour.ratioStatement t ε
        (values (TraceFour.H t + TraceFour.S t) (TraceFour.K t + TraceFour.T t)) := by
  obtain ⟨t,ht,ht1,hb,hf,hr⟩ := TraceFour.sharp ε he
  exact ⟨t,ht,ht1,hb,hf,(four_values t).symm ▸ hr⟩

#print axioms gram_decomposition
#print axioms psd_of_gram
#print axioms factorization_iff
#print axioms coefficient_eq
#print axioms vectorized
#print axioms objective_lift
#print axioms values_iff
#print axioms rank_one_embedding
#print axioms trace_lifted
#print axioms four_values
#print axioms sharp_sdp

end TraceLift
