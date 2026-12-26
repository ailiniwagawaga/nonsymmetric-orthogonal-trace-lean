module
public import TraceAverage
public import TraceRange

@[expose] public section
noncomputable section
namespace TraceAlgorithm
open TraceAverage Matrix Finset
open scoped Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
/-- The two mixed summands vanish even away from the orthogonal group. -/
theorem split_trace (H K S T X : M ι)
    (hh : Hᵀ = H) (hk : Kᵀ = K) (hs : Sᵀ = -S) (ht : Tᵀ = -T) :
    F (H+S) (K+T) X = F H K X + F S T X := by
  have cross (A B : M ι) (ha : Aᵀ = A) (hb : Bᵀ = -B) :
      trace (A * X * B * Xᵀ) = 0 := by
    have e := trace_transpose (A * X * B * Xᵀ)
    rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, ha, hb,
        Matrix.neg_mul, Matrix.mul_neg, trace_neg, ← Matrix.mul_assoc B Xᵀ A,
        ← Matrix.mul_assoc X (B * Xᵀ) A, trace_mul_comm _ A] at e
    simp only [Matrix.mul_assoc] at e ⊢
    linarith
  have cross' : trace (S * X * K * Xᵀ) = 0 := by
    have e := trace_transpose (S * X * K * Xᵀ)
    rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hs, hk,
        Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_neg, trace_neg,
        ← Matrix.mul_assoc K Xᵀ S, ← Matrix.mul_assoc X (K * Xᵀ) S, trace_mul_comm _ S] at e
    simp only [Matrix.mul_assoc] at e ⊢
    linarith
  simp only [F,Matrix.add_mul,Matrix.mul_add,trace_add,cross H T hh ht,cross',zero_add,add_zero]

/-- Both benchmarks, the mixed estimate and the a posteriori certificate.
    q is the returned value. d is the value at the low comparison point.
    The ratio statements are deliberately guarded by positive widths. -/
def Bounds (u v q d lo hi L U : ℝ) : Prop :=
    2*(u+v)+d ≤ 3*q ∧ 2*U+lo ≤ 3*q ∧
    q-lo ≥ 2/3*(hi-lo) ∧ q-L ≥ 2/3*(U-L) ∧
    ∀ b, lo ≤ b → b ≤ d → b < u+v →
      (2:ℝ)/3 ≤ (q-b)/(u+v-b) ∧
      (lo < hi → (q-b)/(u+v-b) ≤ (q-lo)/(hi-lo)) ∧
      (L < U → (q-b)/(u+v-b) ≤ (q-L)/(U-L))

/-- Only the three point comparisons and the bounds of Section 2 are used.
    The estimate also handles constant objectives, without any division. -/
theorem from_three_points (u v h a c d lo hi L U : ℝ)
    (ha : u ≤ a) (hc : h + v ≤ c) (hd : d ≤ h - v)
    (hL : L ≤ lo) (hlo : lo ≤ d) (hhi : max a c ≤ hi)
    (hU : hi ≤ U) (hcap : U ≤ u+v) :
    Bounds u v (max a c) d lo hi L U := by
  have main : 2*(u+v)+d ≤ 3*max a c := by
    linarith only [ha,hc,hd,le_max_left a c,le_max_right a c]
  refine ⟨main, by linarith, by linarith, by linarith, ?_⟩
  intro b hb hd' gap
  have first : 2*(u+v)+b ≤ 3*max a c := by linarith
  refine ⟨(le_div_iff₀ (sub_pos.mpr gap)).mpr (by linarith), ?_, ?_⟩
  · intro hw
    exact (TraceRange.certificate _ _ _ _ _ first hb (hU.trans hcap) hhi hw gap).2
  · intro hw
    exact (TraceRange.certificate _ _ _ _ _ first (hL.trans hb) hcap (hhi.trans hU) hw gap).2

/-- Deterministically retain the first point on a tie. -/
def choose (A B X₀ Xp : M ι) : M ι :=
  if F A B Xp ≤ F A B X₀ then X₀ else Xp

theorem choose_value (A B X₀ Xp : M ι) (hx : O X₀) (hp : O Xp) :
    O (choose A B X₀ Xp) ∧ (choose A B X₀ Xp = X₀ ∨ choose A B X₀ Xp = Xp) ∧
    F A B (choose A B X₀ Xp) = max (F A B X₀) (F A B Xp) := by
  unfold choose
  split
  · rename_i h; exact ⟨hx, .inl rfl, (max_eq_left h).symm⟩
  · rename_i h; exact ⟨hp, .inr rfl, (max_eq_right (le_of_not_ge h)).symm⟩

/-- A direct matrix version of the main theorem in the manuscript, with
    its three spectral points and endpoint estimates as inputs. -/
theorem manuscript (A B X₀ Xp Xm : M ι) (u v h lo hi L U : ℝ)
    (hx : O X₀) (hp : O Xp) (hm : O Xm)
    (ha : u ≤ F A B X₀) (hc : h + v ≤ F A B Xp) (hd : F A B Xm ≤ h - v)
    (feas : ∀ Z, O Z → lo ≤ F A B Z ∧ F A B Z ≤ hi)
    (hL : L ≤ lo) (hU : hi ≤ U) (hcap : U ≤ u+v) :
    O (choose A B X₀ Xp) ∧ (choose A B X₀ Xp = X₀ ∨ choose A B X₀ Xp = Xp) ∧
    Bounds u v (F A B (choose A B X₀ Xp)) (F A B Xm) lo hi L U := by
  obtain ⟨ho,hch,hq⟩ := choose_value A B X₀ Xp hx hp
  refine ⟨ho,hch,?_⟩
  rw [hq]
  exact from_three_points u v h _ _ _ lo hi L U ha hc hd hL (feas Xm hm).1
    (max_le (feas X₀ hx).2 (feas Xp hp).2) hU hcap


/-- Property proved for either realization of the three candidate lemma. -/
def Result (H K S T : M ι) (u v lo hi L U : ℝ) : Prop :=
    ∃ X₀ Xp Xm : M ι, O X₀ ∧ O Xp ∧ O Xm ∧
      F H K X₀ = u ∧ 0 ≤ F S T X₀ ∧
      F S T Xp = v ∧ F S T Xm = -v ∧ F H K Xm ≤ F H K Xp ∧
      let A := H+S
      let B := K+T
      let Z := choose A B X₀ Xp
      O Z ∧ (F H K Z = u ∨ F S T Z = v) ∧
      Bounds u v (F A B Z) (F A B Xm) lo hi L U

/-- The endpoint assumptions are inequalities rather than attainment
    statements. Apply this to the feasible and SDP extrema of Section 2. -/
theorem from_components (H K S T X₀ Xp Xm : M ι) (u v lo hi L U : ℝ)
    (hh : Hᵀ = H) (hk : Kᵀ = K) (hs : Sᵀ = -S) (ht : Tᵀ = -T)
    (hx : O X₀) (hp : O Xp) (hm : O Xm)
    (hu : F H K X₀ = u) (hn : 0 ≤ F S T X₀)
    (hv : F S T Xp = v) (hv' : F S T Xm = -v) (he : F H K Xm ≤ F H K Xp)
    (feas : ∀ Z, O Z → lo ≤ F (H+S) (K+T) Z ∧ F (H+S) (K+T) Z ≤ hi)
    (hL : L ≤ lo) (hU : hi ≤ U) (hcap : U ≤ u+v) :
    Result H K S T u v lo hi L U := by
  have split (Z : M ι) := split_trace H K S T Z hh hk hs ht
  have ha : u ≤ F (H+S) (K+T) X₀ := by rw [split, hu]; linarith
  have hc : F H K Xp + v ≤ F (H+S) (K+T) Xp := by rw [split, hv]
  have hd : F (H+S) (K+T) Xm ≤ F H K Xp - v := by rw [split, hv']; linarith
  obtain ⟨ho,hch,hb⟩ := manuscript _ _ X₀ Xp Xm u v (F H K Xp) lo hi L U hx hp hm
    ha hc hd feas hL hU hcap
  refine ⟨X₀,Xp,Xm,hx,hp,hm,hu,hn,hv,hv',he,ho,?_,hb⟩
  rcases hch with hch | hch
  · exact .inl (by rw [hch,hu])
  · exact .inr (by rw [hch,hv])

/-- Finite sign-table construction. H is in its eigenbasis, V maps the
    canonical S-basis into that basis. X and V*Y are spectral maximizers.
    The explicit block identities are precisely those in TraceAverage. -/
theorem sign_table_algorithm [Nonempty ι] [Fintype κ] [Nonempty κ]
    (g : ι → κ) (H K S T V W J X Y : M ι) (lo hi L U : ℝ)
    (hh : Hᵀ = H) (hk : Kᵀ = K) (hs : Sᵀ = -S) (ht : Tᵀ = -T)
    (hd : block id H)
    (hv : O V) (hx : O X) (hy : O Y) (hw : O W) (hj : O J)
    (hb : block g (Vᵀ*S*V))
    (hc : Wᵀ*(Vᵀ*S*V)*W = Vᵀ*S*V) (hn : Jᵀ*(Vᵀ*S*V)*J = -(Vᵀ*S*V))
    (diagEq : ∀ i j, g i = g j →
      (Vᵀ*H*V + Wᵀ*(Vᵀ*H*V)*W) i j =
      (Jᵀ*(Vᵀ*H*V)*J + Wᵀ*(Jᵀ*(Vᵀ*H*V)*J)*W) i j)
    (feas : ∀ Z, O Z → lo ≤ F (H+S) (K+T) Z ∧ F (H+S) (K+T) Z ≤ hi)
    (hL : L ≤ lo) (hU : hi ≤ U) (hcap : U ≤ F H K X + F S T (V*Y)) :
    Result H K S T (F H K X) (F S T (V*Y)) lo hi L U := by
  have hz : ∀ i, S i i = 0 := by
    intro i
    have eq : S i i = -S i i := congrArg (fun A : M ι => A i i) hs
    linarith
  obtain ⟨X₀,Xp,Xm,ho,hp,hm,hu,hk₀,hv₁,hv₂,he,_⟩ :=
    TraceAverage.guarantee g H K S T V W J X Y U lo hd hz hv hx hy hw hj hb hc hn diagEq hcap
      (by intro Z hZ; rw [← split_trace H K S T Z hh hk hs ht]; exact (feas Z hZ).1)
  exact from_components H K S T X₀ Xp Xm _ _ lo hi L U hh hk hs ht ho hp hm hu hk₀
    hv₁ hv₂ he feas hL hU hcap


/-! Independent binary choices.  A node stores the sum of a centred
score over all completions of the bits already fixed.  Its children have
equal cardinality, so comparison of sums implements conditional
expectation. The construction below uses just the two child sums. -/

section Binary
variable {α : Type} [Fintype α] [DecidableEq α]

def subtotal (f : (α → Bool) → ℝ) (s : Finset α) (r : α → Bool) : ℝ :=
  ∑ t : α → Bool, if ∀ i ∈ s, t i = r i then f t else 0

theorem child_sum (f : (α → Bool) → ℝ) (s : Finset α) (r : α → Bool)
    (i : α) (hi : i ∉ s) :
    subtotal f s r =
      subtotal f (insert i s) (Function.update r i false) +
      subtotal f (insert i s) (Function.update r i true) := by
  unfold subtotal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have split (b : Bool) : (∀ j ∈ insert i s, t j = Function.update r i b j) ↔
      t i = b ∧ ∀ j ∈ s, t j = r j := by
    rw [Finset.forall_mem_insert, Function.update_self]
    refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hji]
  simp only [split]
  cases ht : t i <;> simp

def step (f : (α → Bool) → ℝ) (s : Finset α) (r : α → Bool) (i : α) : α → Bool :=
  let r₀ := Function.update r i false
  let r₁ := Function.update r i true
  if subtotal f (insert i s) r₀ < subtotal f (insert i s) r₁ then r₁ else r₀

theorem step_bound (f : (α → Bool) → ℝ) (s : Finset α) (r : α → Bool)
    (i : α) (hi : i ∉ s) :
    subtotal f s r ≤ 2 * subtotal f (insert i s) (step f s r i) := by
  have eq := child_sum f s r i hi
  unfold step
  dsimp only
  split <;> linarith

/-- A run records an ordering of the fixed bits and the deterministic
    comparison at each step, breaking ties in favour of false. -/
inductive Run (f : (α → Bool) → ℝ) : Finset α → (α → Bool) → Prop
| start : Run f ∅ (fun _ => false)
| next {s r i} : Run f s r → i ∉ s → Run f (insert i s) (step f s r i)

theorem conditional (f : (α → Bool) → ℝ) (h : 0 ≤ ∑ r, f r) :
    ∃ r, Run f univ r ∧ 0 ≤ f r := by
  have go (s : Finset α) : ∃ r, Run f s r ∧ 0 ≤ subtotal f s r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, .start, by simpa [subtotal] using h⟩
    | @insert i s hi ih =>
      obtain ⟨r,hr,hb⟩ := ih
      exact ⟨_, .next hr hi, by linarith only [hb,step_bound f s r i hi]⟩
  obtain ⟨r,hr,hb⟩ := go univ
  refine ⟨r,hr,?_⟩
  have e : subtotal f univ r = f r := by
    unfold subtotal
    have hfun (t : α → Bool) : (∀ i ∈ (univ : Finset α), t i = r i) ↔ t = r := by
      simp [funext_iff]
    simp only [hfun]
    simp
  rwa [← e]

def bitSign (r : α → Bool) (i : α) : ℝ := if r i then -1 else 1

def flip (i : α) : (α → Bool) ≃ (α → Bool) where
  toFun r j := if j = i then !(r j) else r j
  invFun r j := if j = i then !(r j) else r j
  left_inv r := by funext j; by_cases h : j = i <;> simp [h]
  right_inv r := by funext j; by_cases h : j = i <;> simp [h]

theorem all_signs (α : Type) [Fintype α] [DecidableEq α] : signs (@bitSign α) := by
  constructor
  · intro r i; cases h : r i <;> simp [bitSign,h]
  intro i j hij
  let f (r : α → Bool) := bitSign r i * bitSign r j
  have opposite (r : α → Bool) : f (flip i r) = -f r := by
    cases h : r i <;> cases h' : r j <;> simp [f,bitSign,flip,h,h',Ne.symm hij]
  have eq := (flip i).sum_comp f
  simp only [opposite,Finset.sum_neg_distrib] at eq
  change (∑ r, f r) = 0
  linarith

/-- The first branch of the manuscript with independent signs. -/
theorem sign_branch (H K S T X : M ι) (hd : block id H) (hz : ∀ i, S i i = 0)
    (hx : O X) :
    ∃ r : ι → Bool, Run (fun t => F S T (D id bitSign t * X)) univ r ∧
      O (D id bitSign r * X) ∧ F H K (D id bitSign r * X) = F H K X ∧
      0 ≤ F S T (D id bitSign r * X) := by
  have he : ∀ i j, id i = id j → S i j = (0 : M ι) i j := by
    intro i j eq
    change i = j at eq
    subst j
    exact hz i
  have avg := average_score T X (all_signs ι) he
  have nn : 0 ≤ ∑ r : ι → Bool, F S T (D id bitSign r * X) := by
    rw [avg]
    simp [F]
  obtain ⟨r,hr,hk⟩ := conditional _ nn
  exact ⟨r,hr,orth_mul (orth_D id (all_signs ι) r) hx,
    by rw [rotate,preserve hd (all_signs ι) r],hk⟩

/-- Fix all quarter-turn bits first, then all sign bits, to select
    from a product of independent block rotations. -/
theorem conditional_pair (f : (α → Bool) → (α → Bool) → ℝ)
    (h : 0 ≤ ∑ a, ∑ b, f a b) :
    ∃ a b, Run (fun t => ∑ r, f t r) univ a ∧ Run (f a) univ b ∧ 0 ≤ f a b := by
  obtain ⟨a,ha,hF⟩ := conditional (fun t => ∑ r, f t r) h
  obtain ⟨b,hb,hb'⟩ := conditional (f a) hF
  exact ⟨a,b,ha,hb,hb'⟩

end Binary

/-! Orthogonal actions in a canonical basis. Each two-dimensional plane
has an involutive exchange τ and two signs of product -1. The remaining
indices form the kernel block, on which both actions are the identity.
No canonical form existence theorem is assumed in the proof below
except for the input data supplied by the spectral decomposition. -/

section Planes
variable {g : ι → κ} {τ : ι → ι} {e : ι → ℝ} {S : M ι}

/-- Entrywise description of a real skew canonical basis.  Plane
    amplitudes are unrestricted. The third alternative permits a
    kernel of arbitrary dimension. -/
structure Planes (g : ι → κ) (τ : ι → ι) (e : ι → ℝ) (S : M ι) : Prop where
  inv : ∀ i, τ (τ i) = i
  label : ∀ i, g (τ i) = g i
  unit : ∀ i, e i ^ 2 = 1
  off : block g S
  inside : ∀ i j, g i = g j →
    i = j ∨ (τ i = j ∧ e i * e j = -1) ∨
    (τ i = i ∧ τ j = j ∧ e i = 1 ∧ e j = 1 ∧ S i j = 0)

def signed (p : ι → ι) (a : ι → ℝ) : M ι :=
  Matrix.of fun i j => if i = p j then a j else 0

theorem conjugate (A : M ι) (p : ι → ι) (a : ι → ℝ) (i j : ι) :
    ((signed p a)ᵀ * A * signed p a) i j = a i * a j * A (p i) (p j) := by
  simp [Matrix.mul_apply, signed, ite_mul, mul_ite]
  ring

theorem signed_orth (p : ι → ι) (a : ι → ℝ)
    (hp : ∀ i, p (p i) = i) (ha : ∀ i, a i ^ 2 = 1) :
    O (signed p a) := by
  suffices (signed p a)ᵀ * (1 : M ι) * signed p a = 1 by simpa [O] using this
  ext i j
  rw [conjugate]
  by_cases h : i = j
  · subst j; simp [← sq,ha]
  have hn : p i ≠ p j := fun hc => h (by rw [← hp i,hc,hp])
  simp [h,hn]

def Reflect (e : ι → ℝ) : M ι := signed id e

/-- The angle on each plane has two bits.  The first selects a quarter
    turn or the identity. The second (applied by D) is a half-turn. -/
def perm (g : ι → κ) (τ : ι → ι) (a : κ → Bool) (i : ι) : ι :=
  if a (g i) then τ i else i

def weight (g : ι → κ) (e : ι → ℝ) (a : κ → Bool) (i : ι) : ℝ :=
  if a (g i) then e i else 1

def Turn (g : ι → κ) (τ : ι → ι) (e : ι → ℝ) (a : κ → Bool) : M ι :=
  signed (perm g τ a) (weight g e a)

theorem actions (hs : Sᵀ = -S) (P : Planes g τ e S) (a : κ → Bool) :
    O (Reflect e) ∧ (Reflect e)ᵀ * S * Reflect e = -S ∧
    O (Turn g τ e a) ∧ (Turn g τ e a)ᵀ * S * Turn g τ e a = S := by
  have diag (i : ι) : S i i = 0 := by
    have eq : S i i = -S i i := congrArg (fun A : M ι => A i i) hs
    linarith
  have label (i : ι) : g (perm g τ a i) = g i := by
    unfold perm
    split <;> simp [P.label]
  refine ⟨signed_orth id e (fun _ => rfl) P.unit, ?_, ?_, ?_⟩
  · ext i j
    rw [Reflect,conjugate,id_eq,id_eq,Matrix.neg_apply]
    by_cases h : g i = g j
    · rcases P.inside i j h with rfl | ⟨_,he⟩ | ⟨_,_,_,_,hz⟩
      · simp [diag]
      · rw [he,neg_one_mul]
      · simp [hz]
    · simp [P.off i j h]
  · apply signed_orth
    · intro i
      cases hi : a (g i) <;> simp [perm,hi,P.label,P.inv]
    · intro i
      cases hi : a (g i) <;> simp [weight,hi,P.unit]
  · ext i j
    rw [Turn,conjugate]
    by_cases h : g i = g j
    · cases hi : a (g j)
      · simp [weight,perm,h,hi]
      · simp only [weight,perm,h,hi,ite_true]
        rcases P.inside i j h with rfl | ⟨ht,he⟩ | ⟨hti,htj,_,_,hz⟩
        · simp [diag]
        · have tj : τ j = i := by rw [← ht,P.inv]
          have eq : S j i = -S i j := congrArg (fun A : M ι => A i j) hs
          rw [he,ht,tj,eq]; ring
        · simp [hti,htj,hz]
    · have hn : g (perm g τ a i) ≠ g (perm g τ a j) := by rwa [label,label]
      rw [P.off _ _ hn,P.off _ _ h,mul_zero]

def opposite (κ : Type) : (κ → Bool) ≃ (κ → Bool) where
  toFun a i := !(a i)
  invFun a i := !(a i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

omit [Fintype ι] [DecidableEq ι] in
lemma opposite_apply (a : κ → Bool) (i : κ) : opposite κ a i = !(a i) := rfl

theorem diagonal_pair (H : M ι) (hh : Hᵀ = H)
    (P : Planes g τ e S) (a : κ → Bool) (i j : ι) (h : g i = g j) :
    let W := Turn g τ e a
    let W' := Turn g τ e (opposite κ a)
    let J := Reflect e
    (Wᵀ * H * W + W'ᵀ * H * W') i j =
      (Wᵀ * (Jᵀ * H * J) * W + W'ᵀ * (Jᵀ * H * J) * W') i j := by
  have eq : H j i = H i j := congrArg (fun A : M ι => A i j) hh
  dsimp only [Reflect,Turn]
  simp only [Matrix.add_apply, conjugate,id_eq]
  rcases P.inside i j h with hij | ⟨ht,he⟩ | ⟨hti,htj,ei,ej,_⟩
  · subst j
    simp only [← sq,P.unit,one_mul]
  · have tj : τ j = i := by rw [← ht,P.inv]
    have he' : e j * e i = -1 := by rw [mul_comm,he]
    cases hi : a (g j) <;>
      simp [weight,perm,opposite_apply,h,hi,ht,tj,eq,he,he']
  · cases hi : a (g j) <;>
      simp [weight,perm,opposite_apply,h,hi,hti,htj,ei,ej]

end Planes

section Skew
variable [Fintype κ] [DecidableEq κ]

def rotated (g : ι → κ) (τ : ι → ι) (e : ι → ℝ) (Y : M ι) (a b : κ → Bool) : M ι :=
  Turn g τ e a * (D g bitSign b * Y)

omit [DecidableEq ι] in
lemma add_pair (W V H K Z : M ι) :
    F (Wᵀ * H * W + Vᵀ * H * V) K Z = F H K (W*Z) + F H K (V*Z) := by
  rw [rotate H K Z W,rotate H K Z V]
  simp only [F,Matrix.add_mul,trace_add]

/-- Averaging independent quarter-turn and sign bits gives the same
    symmetric score before and after the reflection. Cross blocks are
    removed by signs, then complementary turns agree in diagonal blocks. -/
theorem twirl (H K S Y : M ι) (g : ι → κ) (τ : ι → ι) (e : ι → ℝ)
    (hh : Hᵀ = H) (P : Planes g τ e S) :
    (∑ a : κ → Bool, ∑ b : κ → Bool, F H K (rotated g τ e Y a b)) =
      ∑ a : κ → Bool, ∑ b : κ → Bool, F H K (Reflect e * rotated g τ e Y a b) := by
  let x (a : κ → Bool) := ∑ b : κ → Bool, F H K (rotated g τ e Y a b)
  let y (a : κ → Bool) := ∑ b : κ → Bool, F H K (Reflect e * rotated g τ e Y a b)
  have pair_sum (a : κ → Bool) : x a + x (opposite κ a) = y a + y (opposite κ a) := by
    let W := Turn g τ e a
    let V := Turn g τ e (opposite κ a)
    let J := Reflect e
    have he : ∀ i j, g i = g j →
        (Wᵀ*H*W + Vᵀ*H*V) i j = (Wᵀ*(Jᵀ*H*J)*W + Vᵀ*(Jᵀ*H*J)*V) i j :=
      fun i j h => diagonal_pair H hh P a i j h
    have eq := average_score K Y (all_signs κ) he
    simp only [add_pair,Finset.sum_add_distrib] at eq
    simp only [x, y, rotated, rotate H K _ (Reflect e)]
    exact eq
  have eq := Finset.sum_congr (s₁ := univ) rfl (fun a _ => pair_sum a)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
      (opposite κ).sum_comp x,(opposite κ).sum_comp y] at eq
  change (∑ a, x a) = ∑ a, y a
  linarith

/-- Compute the two selections independently by conditional expectations.
    We centre the sum by multiplying through by the number of assignments. -/
theorem separate_choices (f g : (κ → Bool) → (κ → Bool) → ℝ)
    (eq : (∑ a, ∑ b, f a b) = ∑ a, ∑ b, g a b) :
    ∃ a b c d, g c d ≤ f a b := by
  let n : ℝ := Fintype.card (κ → Bool)
  let t := ∑ a, ∑ b, f a b
  have hn : 0 < n := by
    unfold n
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (κ → Bool))
  have e : (∑ _ : κ → Bool, ∑ _ : κ → Bool, t) = n*n*t := by
    simp [n,nsmul_eq_mul,mul_assoc]
  have pos : 0 ≤ ∑ a, ∑ b, (n*n*f a b - t) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e]; exact le_of_eq (sub_self _).symm
  have neg : 0 ≤ ∑ a, ∑ b, (t - n*n*g a b) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e,← eq]; exact le_of_eq (sub_self _).symm
  obtain ⟨a,b,_,_,ha⟩ := conditional_pair (fun a b => n*n*f a b - t) pos
  obtain ⟨c,d,_,_,hb⟩ := conditional_pair (fun a b => t - n*n*g a b) neg
  exact ⟨a,b,c,d,le_of_mul_le_mul_left (by linarith only [ha,hb]) (mul_pos hn hn)⟩

theorem skew_branch (H K S T Y : M ι) (g : ι → κ) (τ : ι → ι) (e : ι → ℝ)
    (hh : Hᵀ = H) (hs : Sᵀ = -S) (hy : O Y) (P : Planes g τ e S) :
    ∃ Xp Xm, O Xp ∧ O Xm ∧ F S T Xp = F S T Y ∧ F S T Xm = -F S T Y ∧
      F H K Xm ≤ F H K Xp := by
  have valid (a b : κ → Bool) :
      O (rotated g τ e Y a b) ∧ F S T (rotated g τ e Y a b) = F S T Y := by
    obtain ⟨_,_,hw,hw'⟩ := actions hs P a
    refine ⟨orth_mul hw (orth_mul (orth_D g (all_signs κ) b) hy),?_⟩
    rw [rotated,rotate,hw',rotate,preserve P.off (all_signs κ) b]
  obtain ⟨a,b,c,d,he⟩ := separate_choices
    (fun a b => F H K (rotated g τ e Y a b))
    (fun a b => F H K (Reflect e * rotated g τ e Y a b))
    (twirl H K S Y g τ e hh P)
  obtain ⟨hj,hj',_,_⟩ := actions hs P c
  refine ⟨_,_,(valid a b).1,orth_mul hj (valid c d).1,(valid a b).2,?_,he⟩
  rw [rotate,hj',← (valid c d).2]
  simp only [F, Matrix.neg_mul,trace_neg]

end Skew

/-- Main constructive argument of Section 4 with the paper's independent
    sign and quarter-turn choices. H is diagonal. V is an orthogonal
    change to a canonical basis for S. The inputs X and V*Y have scores
    u and v respectively. The hypotheses on the endpoints, the basis
    and the starting points are those of the spectral step of Section 2.
    The cost of obtaining spectral data and the bit complexity of
    implementing the conditional sums are not asserted here. -/
theorem conditional_algorithm [Fintype κ] [DecidableEq κ]
    (g : ι → κ) (τ : ι → ι) (e : ι → ℝ)
    (H K S T V X Y : M ι) (lo hi L U : ℝ)
    (hh : Hᵀ = H) (hk : Kᵀ = K) (hs : Sᵀ = -S) (ht : Tᵀ = -T)
    (hd : block id H)
    (hv : O V) (hx : O X) (hy : O Y)
    (P : Planes g τ e (Vᵀ*S*V))
    (feas : ∀ Z, O Z → lo ≤ F (H+S) (K+T) Z ∧ F (H+S) (K+T) Z ≤ hi)
    (hL : L ≤ lo) (hU : hi ≤ U) (hcap : U ≤ F H K X + F S T (V*Y)) :
    Result H K S T (F H K X) (F S T (V*Y)) lo hi L U := by
  have hz : ∀ i, S i i = 0 := by
    intro i
    have eq : S i i = -S i i := congrArg (fun A : M ι => A i i) hs
    linarith
  have hh' : (Vᵀ*H*V)ᵀ = Vᵀ*H*V := by
    simp only [transpose_mul,transpose_transpose,hh,Matrix.mul_assoc]
  have hs' : (Vᵀ*S*V)ᵀ = -(Vᵀ*S*V) := by
    simp only [transpose_mul,transpose_transpose,hs,Matrix.mul_assoc,Matrix.neg_mul,Matrix.mul_neg]
  obtain ⟨r,_,hr,hu,hn⟩ := sign_branch H K S T X hd hz hx
  obtain ⟨Xp,Xm,hp,hm,hv₁,hv₂,he⟩ :=
    skew_branch _ K _ T Y g τ e hh' hs' hy P
  refine from_components H K S T _ (V*Xp) (V*Xm) _ _ lo hi L U hh hk hs ht hr
    (orth_mul hv hp) (orth_mul hv hm) hu hn ?_ ?_ ?_ feas hL hU hcap
  · rw [rotate,rotate]; exact hv₁
  · rw [rotate,rotate]; exact hv₂
  · rw [rotate,rotate]; exact he

#print axioms split_trace
#print axioms from_three_points
#print axioms manuscript
#print axioms sign_table_algorithm
#print axioms conditional
#print axioms twirl
#print axioms conditional_algorithm
end TraceAlgorithm
