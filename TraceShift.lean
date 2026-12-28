module
/- Translation of the objective, and a 3 x 3 family for Appendix A. -/
public import TraceLift
public import TraceOriginal
public import TraceSpectral
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
namespace TraceShift
open Matrix Finset TraceLift
open scoped Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def shift (A : Sq ι) (c : ℝ) : Sq ι := A + c • (1 : Sq ι)

theorem translate (A B X : Sq ι) (c : ℝ) :
    objective (shift A c) B X = objective A B X + c * trace (B*(Xᵀ*X)) := by
  simp only [objective,shift,Matrix.add_mul,Matrix.smul_mul,one_mul,trace_add,trace_smul,
    smul_eq_mul]
  rw [Matrix.mul_assoc X B,trace_mul_comm X (B*Xᵀ),Matrix.mul_assoc B]

theorem on_group (A B X : Sq ι) (c : ℝ) (hx : Xᵀ * X = 1) :
    objective (shift A c) B X = objective A B X + c * trace B := by
  rw [translate,hx,Matrix.mul_one]

theorem on_lift (A B : Sq ι) (c : ℝ) {y : ℝ} (hy : y ∈ values A B) :
    y + c * trace B ∈ values (shift A c) B := by
  obtain ⟨m,Z,hz,rfl⟩ := (values_iff A B y).mp hy
  refine (values_iff _ _ _).mpr ⟨m,Z,hz,?_⟩
  simp only [translate, sum_add_distrib, ← Finset.mul_sum, ← Matrix.trace_sum,
    hz.1, Matrix.mul_one]

theorem bounded (A B : Sq ι) : BddAbove (values A B) := by
  refine ⟨∑ i, ∑ j, |coefficient A B i j|,?_⟩
  rintro y ⟨W,hw,rfl⟩
  obtain ⟨m,Z,hz,hW⟩ := (factorization_iff W).mp hw
  have h (i : ι × ι) : (∑ r, vec (Z r) i ^ 2) ≤ 1 := by
    have e := congrArg (fun X : Sq ι => X i.1 i.1) hz.2
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at e
    rw [← e]
    apply sum_le_sum
    intro r _
    simp only [vec,sq]
    exact single_le_sum (f:=fun j => Z r i.1 j * Z r i.1 j)
      (fun _ _ => mul_self_nonneg _) (mem_univ i.2)
  have ent (i j : ι × ι) : |W i j| ≤ 1 := by
    have c : W i j = ∑ r, vec (Z r) i * vec (Z r) j := by
      simp only [hW,lift,Matrix.sum_apply,atom,Matrix.of_apply]
    rw [c]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ r, (vec (Z r) i ^ 2 + vec (Z r) j ^ 2) * (1/2))
    · refine sum_le_sum fun r _ => ?_
      rw [abs_le]
      constructor
      · linarith only [sq_nonneg (vec (Z r) i + vec (Z r) j)]
      · linarith only [sq_nonneg (vec (Z r) i - vec (Z r) j)]
    · rw [← Finset.sum_mul,sum_add_distrib]
      linarith only [h i,h j]
  unfold inner
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (ent i j)

abbrev F3 := Fin 3
abbrev graph : TraceOriginal.Graph 3 := @TraceOriginal.full 3
def A := TraceOriginal.A 0 graph
def B := TraceOriginal.B 3 0
def P := TraceOriginal.opt 0 graph

def diag3 (x y z : ℝ) : Sq F3 := diagonal ![x,y,z]
def Z : Fin 6 → Sq F3 :=
  let a := diag3 (1/2) (-1/2) 0
  let b := diag3 (1/2) 0 (-1/2)
  let c := diag3 0 (1/2) (-1/2)
  ![a,a,b,b,c,c]

lemma normal : normalized Z := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [normalized,Z,diag3,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,
      Matrix.diagonal_apply,Fin.sum_univ_succ]

open TraceOriginal in
lemma score3 (x y z : ℝ) :
    objective TraceShift.A TraceShift.B (diag3 x y z) =
      325*(x^2+4*y^2+9*z^2)-2*(x*y+x*z+y*z) := by
  norm_num [objective,TraceShift.A,TraceShift.B,TraceOriginal.A,TraceOriginal.B,graph,M,D,d,S,T,full,TraceCut.skew,
    Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.diagonal_apply,diag3,Fin.sum_univ_three]
  ring

theorem witness : (4553:ℝ) ∈ values A B := by
  refine (values_iff _ _ _).mpr ⟨6,Z,normal,?_⟩
  norm_num [Z, Fin.sum_univ_succ,score3]

lemma hu : TraceOriginal.upper graph := fun _ _ e => of_decide_eq_true e

lemma cut_le (s : F3 → Bool) : TraceCut.cutSize graph s ≤ 2 := by
  simp only [TraceCut.cutSize, graph, TraceOriginal.full, Fin.sum_univ_three]
  cases h : s 0 <;> cases h' : s 1 <;> cases h'' : s 2 <;>
    norm_num [h,h',h'']

lemma level3 (r : ℕ) : TraceOriginal.level 0 graph r = 4544+4*(r:ℝ) := by
  have eg : TraceCut.edges graph = 3 := by decide
  norm_num [eg,TraceOriginal.level,TraceOriginal.M,TraceOriginal.D,TraceOriginal.d,
     Matrix.trace,diag_apply,sq,
     Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_three]

lemma upper : P < 4553 := by
  obtain ⟨s,_,_,h⟩ := TraceOriginal.optimal_gap 0 graph hu
  rw [level3] at h
  have k : (TraceCut.cutSize graph s:ℝ) ≤ 2 := by exact_mod_cast cut_le s
  unfold P
  linarith only [k,h]

lemma trB : trace B = 6 := by
  norm_num [B,TraceOriginal.B,TraceOriginal.D,TraceOriginal.T,TraceOriginal.S,
    TraceOriginal.full,TraceOriginal.d,TraceCut.skew,Matrix.trace,diag_apply,Fin.sum_univ_three]

def ordinary (A B : Sq ι) : Set ℝ := {y | ∃ X, Xᵀ*X = 1 ∧ y = objective A B X}
lemma nonempty (A B : Sq ι) : (ordinary A B).Nonempty := ⟨_,1,by simp,rfl⟩

lemma sub (A B : Sq ι) : ordinary A B ⊆ values A B := by
  rintro y ⟨X,hx,rfl⟩
  exact contains_trace A B X hx

theorem translate_opt (A B : Sq ι) (c : ℝ) :
    sSup (ordinary (shift A c) B) = sSup (ordinary A B) + c * trace B := by
  have b := (bounded A B).mono (sub A B)
  have bs := (bounded (shift A c) B).mono (sub _ _)
  apply le_antisymm
  · apply csSup_le (nonempty _ _)
    rintro y ⟨X,hx,rfl⟩
    rw [on_group _ _ _ _ hx]
    exact add_le_add (le_csSup b ⟨X,hx,rfl⟩) le_rfl
  · apply (le_sub_iff_add_le).mp
    apply csSup_le (nonempty _ _)
    rintro y ⟨X,hx,rfl⟩
    rw [le_sub_iff_add_le,← on_group _ _ _ _ hx]
    exact le_csSup bs ⟨X,hx,rfl⟩

def perturbed (t : ℝ) := shift A ((t-P)/6)

theorem translated_gap (t : ℝ) :
    sSup (ordinary (perturbed t) B) = t ∧ t + (4553 - P) ≤ sSup (values (perturbed t) B) := by
  have pe : sSup (ordinary A B) = P := rfl
  constructor
  · rw [perturbed,translate_opt,pe,trB]; ring
  · have e := le_csSup (bounded (perturbed t) B) (on_lift A B ((t-P)/6) witness)
    rw [trB] at e
    linarith only [e]

theorem no_constant (γ : ℝ) (hγ : 0 < γ) :
    ∃ t : ℝ, 0 < sSup (ordinary (perturbed t) B) ∧
      sSup (ordinary (perturbed t) B) / sSup (values (perturbed t) B) < γ := by
  let gap := 4553 - P
  have hg : 0 < gap := sub_pos.mpr upper
  let t := γ * gap
  have ht : 0 < t := mul_pos hγ hg
  obtain ⟨h,k⟩ := translated_gap t
  refine ⟨t,?_,?_⟩
  · exact h.symm ▸ ht
  · change t + gap ≤ _ at k
    apply (div_lt_iff₀ (lt_of_lt_of_le (add_pos ht hg) k)).mpr
    rw [h]
    have hmul := mul_le_mul_of_nonneg_left k hγ.le
    have he : t = γ * gap := rfl
    linarith only [hmul,he,mul_pos hγ ht]

#print axioms translate_opt
#print axioms translated_gap
#print axioms no_constant

#print axioms on_group
#print axioms on_lift
#print axioms bounded
#print axioms witness
#print axioms upper
end TraceShift
