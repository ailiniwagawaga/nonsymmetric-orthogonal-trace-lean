module
/-
  Finite signed averages for the two spectral branches.
  Each branch is written in its own orthonormal coordinates.
  The block cover, the orthogonal sign table and the starting spectral
  maximizers are inputs, not existence assertions about spectral theory.
-/
public import TraceCut
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace TraceAverage
open Finset Matrix
open scoped Matrix
variable {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype R]
abbrev M (ι : Type) := Matrix ι ι ℝ

def F (A B X : M ι) := trace (A * X * B * Xᵀ)
def O (X : M ι) := Xᵀ * X = 1
def D (g : ι → κ) (σ : R → κ → ℝ) (r : R) : M ι := diagonal fun i => σ r (g i)
def signs (σ : R → κ → ℝ) : Prop :=
  (∀ r i, (σ r i)^2 = 1) ∧ (∀ i j, i ≠ j → ∑ r, σ r i * σ r j = 0)
def block (g : ι → κ) (A : M ι) : Prop := ∀ i j, g i ≠ g j → A i j = 0

omit [DecidableEq ι] in
lemma rotate (A B X V : M ι) :
    F A B (V*X) = F (Vᵀ*A*V) B X := by
  unfold F
  rw [transpose_mul, ← Matrix.mul_assoc _ Xᵀ Vᵀ, trace_mul_comm _ Vᵀ]
  simp only [Matrix.mul_assoc]

lemma orth_mul {X Y : M ι} (hx : O X) (hy : O Y) : O (X*Y) := by
  unfold O at *
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X, hx, one_mul, hy]

variable {g : ι → κ} {σ : R → κ → ℝ}

omit [Fintype ι] in
lemma sign_diag (d : ι → ℝ) : (diagonal d)ᵀ = diagonal d := by
  ext i j
  by_cases h : i = j
  · subst j; rfl
  · simp [h, Ne.symm h]

lemma preserve {A : M ι} (hb : block g A) (hs : signs σ) (r : R) :
    (D g σ r)ᵀ * A * D g σ r = A := by
  ext i j
  simp only [D, sign_diag, mul_diagonal, diagonal_mul]
  by_cases h : g i = g j
  · rw [h]
    calc
      _ = (σ r (g j))^2 * A i j := by ring
      _ = _ := by rw [hs.1, one_mul]
  · rw [hb i j h, mul_zero, zero_mul]

lemma orth_D (g : ι → κ) (hs : signs σ) (r : R) : O (D g σ r) := by
  have h : block g (1 : M ι) := by
    intro i j hne
    have hij : i ≠ j := fun e => hne (congrArg g e)
    simp [hij]
  simpa [O] using preserve h hs r

/-- Equal diagonal blocks suffice, even with unrelated off-diagonal blocks. -/
theorem average {A A' : M ι} (hs : signs σ)
    (he : ∀ i j, g i = g j → A i j = A' i j) :
    (∑ r, (D g σ r)ᵀ * A * D g σ r) = ∑ r, (D g σ r)ᵀ * A' * D g σ r := by
  ext i j
  simp only [Matrix.sum_apply,D,sign_diag,mul_diagonal,diagonal_mul]
  by_cases h : g i = g j
  · rw [he i j h]
  · have step (x : ℝ) : (∑ r, σ r (g i)*x*σ r (g j)) = 0 := by
      calc
        _ = ∑ r, σ r (g i)*σ r (g j)*x := sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [← Finset.sum_mul, hs.2 _ _ h,zero_mul]
    rw [step,step]

lemma average_score {A A' : M ι} (B X : M ι) (hs : signs σ)
    (he : ∀ i j, g i = g j → A i j = A' i j) :
    (∑ r, F A B (D g σ r * X)) = ∑ r, F A' B (D g σ r * X) := by
  simp only [rotate A B X, rotate A' B X]
  unfold F
  simp only [← Matrix.trace_sum, ← Finset.sum_mul]
  rw [average hs he]

lemma pick [Nonempty R] (x y : R → ℝ) (h : (∑ r, x r) = ∑ r, y r) :
    ∃ r, y r ≤ x r := by
  by_contra hn
  have hlt : ∀ r, x r < y r := fun r => lt_of_not_ge (fun h => hn ⟨r,h⟩)
  exact (ne_of_lt (sum_lt_sum_of_nonempty univ_nonempty (fun r _ => hlt r))) h

/-- The signs preserve the first score and force a nonnegative second score. -/
theorem symmetric [Nonempty R] {σ : R → ι → ℝ} (hs : signs σ)
    (H K S T X : M ι) (hd : block id H) (hz : ∀ i, S i i = 0) (hx : O X) :
    ∃ r, O (D id σ r * X) ∧ F H K (D id σ r * X) = F H K X ∧
      0 ≤ F S T (D id σ r * X) := by
  have he : ∀ i j, id i = id j → S i j = (0 : M ι) i j := by
    intro i j eq
    change i = j at eq
    subst j
    exact hz i
  have eq := average_score T X hs he
  obtain ⟨r,hr⟩ := pick _ _ eq
  refine ⟨r,orth_mul (orth_D id hs r) hx,?_,?_⟩
  · rw [rotate, preserve hd hs r]
  · simpa [F] using hr

omit [DecidableEq ι] in
lemma pair (H K W X : M ι) :
    F (H + Wᵀ*H*W) K X = F H K X + F H K (W*X) := by
  rw [rotate H K X W]
  simp only [F, Matrix.add_mul, trace_add]

omit [DecidableEq ι] in
lemma compare_pair (H K W J X : M ι) :
    F (Jᵀ*H*J + Wᵀ*(Jᵀ*H*J)*W) K X =
      F H K (J*X) + F H K (J*(W*X)) := by
  rw [pair,rotate H K X J,rotate H K (W*X) J]

/-- Compare a plus point and its reflection using the same signs and the
    same choice of a quarter turn on all nonzero planes. -/
theorem skew [Nonempty R] (hs : signs σ) (H K S T W J Y : M ι)
    (hb : block g S) (hy : O Y) (hw : O W) (hj : O J)
    (hc : Wᵀ*S*W = S) (hn : Jᵀ*S*J = -S)
    (diagEq : ∀ i j, g i = g j →
      (H + Wᵀ*H*W) i j = (Jᵀ*H*J + Wᵀ*(Jᵀ*H*J)*W) i j) :
    ∃ r : R, ∃ X : M ι, (X = D g σ r * Y ∨ X = W * (D g σ r * Y)) ∧
      O X ∧ O (J*X) ∧ F S T X = F S T Y ∧ F S T (J*X) = -F S T Y ∧
      F H K (J*X) ≤ F H K X := by
  have avg := average_score K Y hs diagEq
  obtain ⟨r,hr⟩ := pick _ _ avg
  rw [pair H K W, compare_pair] at hr
  have hchoice : ∃ X, (X = D g σ r * Y ∨ X = W * (D g σ r * Y)) ∧ F H K (J*X) ≤ F H K X := by
    by_cases h : F H K (J*(D g σ r * Y)) ≤ F H K (D g σ r * Y)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, by linarith only [hr,h]⟩
  obtain ⟨X,hx,hsx⟩ := hchoice
  have ho : O (D g σ r * Y) := orth_mul (orth_D g hs r) hy
  have hv : F S T (D g σ r * Y) = F S T Y := by rw [rotate, preserve hb hs r]
  have good : O X ∧ F S T X = F S T Y := by
    rcases hx with rfl | rfl
    · exact ⟨ho,hv⟩
    · exact ⟨orth_mul hw ho, by rw [rotate S T _ W,hc,hv]⟩
  refine ⟨r,X,hx,good.1,orth_mul hj good.1,good.2,?_,hsx⟩
  rw [rotate,hn,← good.2]
  simp only [F,Matrix.neg_mul,trace_neg]

def Q : M (Fin 2) := Matrix.of ![![0,-1],![1,0]]
def J2 : M (Fin 2) := diagonal ![1,-1]
def C (a b d : ℝ) : M (Fin 2) := Matrix.of ![![a,b],![b,d]]

/-- The plane identity behind diagEq. Cross blocks need no constraints. -/
theorem plane (a b d : ℝ) :
    C a b d + Qᵀ*C a b d*Q =
      J2ᵀ*C a b d*J2 + Qᵀ*(J2ᵀ*C a b d*J2)*Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two] <;>
    norm_num [C,Q,J2,Matrix.diagonal_apply]


/-- The Sylvester recursion, with the second copy indexed by true. -/
def twice (σ : R → κ → ℝ) (r : R × Bool) (i : κ × Bool) : ℝ :=
  if r.2 && i.2 then -σ r.1 i.1 else σ r.1 i.1

lemma twice_ok (hs : signs σ) : signs (twice σ) := by
  constructor
  · rintro ⟨r,b⟩ ⟨i,c⟩
    cases b <;> cases c <;> simp [twice,hs.1]
  · rintro ⟨i,b⟩ ⟨j,c⟩ hn
    rw [Fintype.sum_prod_type]
    by_cases h : b = c
    · subst c
      have hij : i ≠ j := fun e => hn (by rw [e])
      cases b <;> simp [twice,← Finset.mul_sum,hs.2 i j hij, Finset.sum_add_distrib]
    · cases b <;> cases c <;> first | exact (h rfl).elim | simp [twice]

lemma square_table (d : ℕ) :
    ∃ σ : Fin (2^d) → Fin (2^d) → ℝ, signs σ := by
  induction d with
  | zero =>
    rw [pow_zero]
    refine ⟨fun _ _ => 1,by simp,?_⟩
    intro i j h
    exact (h (Subsingleton.elim i j)).elim
  | succ d ih =>
    obtain ⟨a,ha⟩ := ih
    let e : Fin (2^(d+1)) ≃ Fin (2^d) × Bool := Fintype.equivOfCardEq (by simp [pow_succ])
    have hb := twice_ok ha
    refine ⟨fun r i => twice a (e r) (e i),fun r i => hb.1 _ _,?_⟩
    intro i j h
    exact (e.sum_comp fun r => twice a r (e i) * twice a r (e j)).trans
      (hb.2 _ _ (fun he => h (e.injective he)))

/-- There is a sign table with at least one and strictly fewer than twice
    as many rows as columns. -/
theorem linear_table (α : Type) [Fintype α] [Nonempty α] :
    ∃ N : ℕ, 0 < N ∧ N < 2*Fintype.card α ∧ ∃ σ : Fin N → α → ℝ, signs σ := by
  let m := Fintype.card α
  have hp : 0 < m := Fintype.card_pos
  have ex : ∃ d : ℕ, m ≤ 2^d := ⟨m, Nat.lt_two_pow_self.le⟩
  have lo := Nat.find_spec ex
  have up : 2^(Nat.find ex) < 2*m := by
    cases he : Nat.find ex with
    | zero => simp only [pow_zero]; omega
    | succ d =>
      have h := Nat.find_min ex (show d < Nat.find ex by rw [he]; exact Nat.lt_succ_self d)
      rw [pow_succ]
      omega
  obtain ⟨a,ha⟩ := square_table (Nat.find ex)
  let e := (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb lo)
  refine ⟨_,lt_of_lt_of_le hp lo,up,fun r i => a r (e i),fun r i => ha.1 r (e i),?_⟩
  exact fun i j h => ha.2 (e i) (e j) (fun eq => h (e.injective eq))


/-- In H coordinates the columns of V are an S-adapted frame. Given that
    frame and its two block actions, construct all three matrices with
    a single certificate. The endpoint comparison only needs the displayed
    bounds, so the same statement covers the relaxed upper endpoint. -/
theorem guarantee [Nonempty ι] [Fintype κ] [Nonempty κ]
    (g : ι → κ) (H K S T V W J X Y : M ι) (U p : ℝ)
    (hd : block id H) (hz : ∀ i, S i i = 0)
    (hv : O V) (hx : O X) (hy : O Y) (hw : O W) (hj : O J)
    (hb : block g (Vᵀ*S*V))
    (hc : Wᵀ*(Vᵀ*S*V)*W = Vᵀ*S*V) (hn : Jᵀ*(Vᵀ*S*V)*J = -(Vᵀ*S*V))
    (diagEq : ∀ i j, g i = g j →
      (Vᵀ*H*V + Wᵀ*(Vᵀ*H*V)*W) i j =
      (Jᵀ*(Vᵀ*H*V)*J + Wᵀ*(Jᵀ*(Vᵀ*H*V)*J)*W) i j)
    (ceil : U ≤ F H K X + F S T (V*Y))
    (floor : ∀ Z, O Z → p ≤ F H K Z + F S T Z) :
    ∃ X₀ Xp Xm, O X₀ ∧ O Xp ∧ O Xm ∧
      F H K X₀ = F H K X ∧ 0 ≤ F S T X₀ ∧
      F S T Xp = F S T (V*Y) ∧ F S T Xm = -F S T (V*Y) ∧
      F H K Xm ≤ F H K Xp ∧
      2*U+p ≤ 3*max (F H K X₀ + F S T X₀) (F H K Xp + F S T Xp) := by
  obtain ⟨m,hm,_,a,ha⟩ := linear_table ι
  obtain ⟨n,hN,_,b,hh⟩ := linear_table κ
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hN⟩⟩
  obtain ⟨r,or0,eq0,pos⟩ := symmetric ha H K S T X hd hz hx
  obtain ⟨_,Z,_,op,om,ep,em,hs⟩ :=
    skew hh (Vᵀ*H*V) K (Vᵀ*S*V) T W J Y hb hy hw hj hc hn diagEq
  have pe : F S T (V*Z) = F S T (V*Y) := by rw [rotate S T Z V,rotate S T Y V,ep]
  have me : F S T (V*(J*Z)) = -F S T (V*Y) := by rw [rotate S T (J*Z) V,rotate S T Y V,em]
  have comp : F H K (V*(J*Z)) ≤ F H K (V*Z) := by
    rw [rotate H K (J*Z) V,rotate H K Z V]
    exact hs
  refine ⟨_,_,_,or0,orth_mul hv op,orth_mul hv om,eq0,pos,pe,me,comp,?_⟩
  let q₀ := F H K (D id a r*X) + F S T (D id a r*X)
  let qp := F H K (V*Z) + F S T (V*Z)
  have q0 := le_max_left q₀ qp
  have q1 := le_max_right q₀ qp
  dsimp only [q₀,qp] at q0 q1
  linarith only [q0,q1,eq0,pos,pe,me,comp,ceil,floor _ (orth_mul hv om)]

#print axioms guarantee

#print axioms linear_table
#print axioms average
#print axioms symmetric
#print axioms plane
#print axioms skew

end TraceAverage
