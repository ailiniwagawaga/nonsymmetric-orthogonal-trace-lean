module
/- The main inequality with the actual feasible and semidefinite endpoints.
   Orthogonal spectral decompositions and canonical-plane coordinates are
   explicit inputs. No extremum bounds or candidate scores are assumed. -/
public import TraceSpectral
public import TraceLift
public import TraceAlgorithm

@[expose] public section
noncomputable section
namespace TracePaper
open Matrix Finset TraceAverage
open scoped Matrix
set_option maxHeartbeats 2500000
variable {n : ℕ}
abbrev I (n : ℕ) := Fin n
abbrev Sq (n : ℕ) := M (I n)

def feasible (A B : Sq n) : Set ℝ := {y | ∃ X, O X ∧ F A B X = y}

theorem endpoints (A B : Sq n) (l u : ℝ)
    (b : ∀ y ∈ TraceLift.values A B, l ≤ y ∧ y ≤ u) :
    let V := feasible A B
    let W := TraceLift.values A B
    l ≤ sInf W ∧ sInf W ≤ sInf V ∧ sSup V ≤ sSup W ∧ sSup W ≤ u ∧
      ∀ X, O X → sInf V ≤ F A B X ∧ F A B X ≤ sSup V := by
  let V := feasible A B
  let W := TraceLift.values A B
  have sub : V ⊆ W := by
    rintro y ⟨X,hx,rfl⟩
    exact TraceLift.contains_trace A B X hx
  have nv : V.Nonempty := ⟨_,1,by simp [O],rfl⟩
  have nw : W.Nonempty := nv.mono sub
  have bw : BddBelow W := ⟨l,fun _ hy => (b _ hy).1⟩
  have aw : BddAbove W := ⟨u,fun _ hy => (b _ hy).2⟩
  have bv : BddBelow V := bw.mono sub
  have av : BddAbove V := aw.mono sub
  refine ⟨le_csInf nw (fun y hy => (b _ hy).1),le_csInf nv (fun y hy => csInf_le bw (sub hy)),
    csSup_le nv (fun y hy => le_csSup aw (sub hy)), csSup_le nw (fun y hy => (b _ hy).2),?_⟩
  intro X hx
  have hy : F A B X ∈ V := ⟨X,hx,rfl⟩
  exact ⟨csInf_le bv hy,le_csSup av hy⟩

lemma align (A B X P Q : Sq n) :
    F A B (P*X*Qᵀ) = F (Pᵀ*A*P) (Qᵀ*B*Q) X := by
  rw [Matrix.mul_assoc P X,rotate]
  simp only [F,transpose_mul,transpose_transpose,Matrix.mul_assoc]

lemma transO {P : Sq n} (hp : O P) : O Pᵀ := by
  simp only [O,transpose_transpose]; exact mul_eq_one_comm.mp hp

/-- Output of standard real spectral decompositions. The columns of P,Q
    diagonalize H,K. The columns of R,W put S,T into 2 x 2 rotation blocks.
    The permutation p swaps partners in each plane; d records reflections. -/
structure Spectra (H K S T : Sq n) where
  P : Sq n
  Q : Sq n
  R : Sq n
  W : Sq n
  h : I n → ℝ
  k : I n → ℝ
  a : I n → ℝ
  b : I n → ℝ
  p : Equiv.Perm (I n)
  d : I n → ℝ
  hp : O P
  hq : O Q
  hr : O R
  hw : O W
  sh : Antitone h
  sk : Antitone k
  eh : Pᵀ * H * P = diagonal h
  ek : Qᵀ * K * Q = diagonal k
  ha : ∀ i, |a (p i)| = |a i|
  hb : ∀ j, |b (p j)| = |b j|
  sa : Antitone (fun i => |a i|)
  sb : Antitone (fun i => |b i|)
  es : Rᵀ * S * R = TraceSpectral.rowM p a
  et : Wᵀ * T * W = TraceSpectral.colM p b
  signs : ∀ i, a i * b i = -(|a i| * |b i|)
  hd : ∀ i, d i ^ 2 = 1
  flip : ∀ i, a i * b i ≠ 0 → d (p i) * d i = -1

variable {H K S T : Sq n}

def u (D : Spectra H K S T) := ∑ i, D.h i * D.k i
def l (D : Spectra H K S T) := ∑ i, D.h i * D.k i.rev
def v (D : Spectra H K S T) := ∑ i, |D.a i| * |D.b i|

theorem sdp_bound (D : Spectra H K S T)
    (hh : Hᵀ = H) (hk : Kᵀ = K) (hs : Sᵀ = -S) (ht : Tᵀ = -T) :
    ∀ y ∈ TraceLift.values (H+S) (K+T), l D - v D ≤ y ∧ y ≤ u D + v D := by
  intro y hy
  obtain ⟨m,Z,hz,rfl⟩ := (TraceLift.values_iff _ _ _).mp hy
  exact TraceSpectral.spectral_bounds (Z:=Z) hz hh hk hs ht D.hp D.hq D.hr D.hw
    D.sh D.sk D.eh D.ek D.p D.a D.b D.ha D.hb D.sa D.sb D.es D.et

theorem witnesses (D : Spectra H K S T) :
    (∃ X, O X ∧ F H K (D.P * X) = u D) ∧
    (∃ Y, O Y ∧ F S T (D.R * Y) = v D) ∧
    (∃ Z, O Z ∧ F H K Z = l D) ∧ (∃ Z, O Z ∧ F S T Z = -v D) := by
  have sym (p : Equiv.Perm (Fin n)) : O (TraceSpectral.permMat p * D.Qᵀ) ∧
      F H K (D.P * (TraceSpectral.permMat p * D.Qᵀ)) = ∑ i, D.h i * D.k (p i) := by
    refine ⟨orth_mul (TraceSpectral.perm_orth p) (transO D.hq),?_⟩
    rw [← Matrix.mul_assoc,align,D.eh,D.ek]
    exact TraceSpectral.perm_score D.h D.k p
  have a := sym (Equiv.refl _)
  have b := sym Fin.revPerm
  have h := TraceSpectral.paired D.p D.a D.b D.signs D.d D.hd D.flip
  refine ⟨⟨_,a.1,a.2⟩, ⟨_,orth_mul h.1 (transO D.hw),?_⟩,⟨_,orth_mul D.hp b.1,b.2⟩,
    ⟨D.R * 1 * D.Wᵀ,orth_mul (orth_mul D.hr (by simp [O])) (transO D.hw),?_⟩⟩
  · rw [← Matrix.mul_assoc,align,D.es,D.et]
    exact h.2.1
  · rw [align,D.es,D.et]
    exact h.2.2

/-- The chosen points are in the original coordinates. The extremal values
    are taken over the original matrix problem and the PSD problem. -/
theorem two_thirds {κ : Type} [Fintype κ] [DecidableEq κ]
    (D : Spectra H K S T) (hh : Hᵀ = H) (hk : Kᵀ = K) (hs : Sᵀ = -S) (ht : Tᵀ = -T)
    (g : I n → κ) (τ : I n → I n) (e : I n → ℝ)
    (planes : TraceAlgorithm.Planes g τ e (D.Rᵀ * S * D.R)) :
    let V := feasible (H+S) (K+T)
    let W := TraceLift.values (H+S) (K+T)
    TraceAlgorithm.Result H K S T (u D) (v D) (sInf V) (sSup V) (sInf W) (sSup W) := by
  have ends := endpoints _ _ _ _ (sdp_bound D hh hk hs ht)
  obtain ⟨⟨X,hx,sx⟩,⟨Y,hy,sy⟩,_,_⟩ := witnesses D
  have ss (Z : Sq n) : (Zᵀ * S * Z)ᵀ = -(Zᵀ * S * Z) := by
    simp only [transpose_mul,transpose_transpose,hs,Matrix.mul_assoc,Matrix.mul_neg,Matrix.neg_mul]
  have hh' : (D.Rᵀ * H * D.R)ᵀ = D.Rᵀ * H * D.R := by
    simp only [transpose_mul,transpose_transpose,hh,Matrix.mul_assoc]
  have diag : block id (D.Pᵀ * H * D.P) := by
    rw [D.eh]
    intro i j hij
    exact Matrix.diagonal_apply_ne _ hij
  have dz (i : I n) : (D.Pᵀ * S * D.P) i i = 0 := by
    have q : (D.Pᵀ * S * D.P) i i = -(D.Pᵀ * S * D.P) i i :=
      congrArg (fun A : Sq n => A i i) (ss D.P)
    linarith
  obtain ⟨Z,_,hz,hu,hn⟩ :=
    TraceAlgorithm.sign_branch _ K _ T X diag dz hx
  obtain ⟨A,B,ha,hb,hp,hm,he⟩ :=
    TraceAlgorithm.skew_branch _ K _ T Y g τ e hh' (ss D.R) hy planes
  rw [rotate] at sx sy
  refine TraceAlgorithm.from_components H K S T (D.P * (TraceAverage.D id TraceAlgorithm.bitSign Z * X)) (D.R * A) (D.R * B)
    (u D) (v D) _ _ _ _ hh hk hs ht (orth_mul D.hp hz) (orth_mul D.hr ha)
    (orth_mul D.hr hb) ?_ ?_ ?_ ?_ ?_ ends.2.2.2.2 ends.2.1 ends.2.2.1 ends.2.2.2.1
  · rw [rotate]; exact hu.trans sx
  · rw [rotate]; exact hn
  · rw [rotate]; exact hp.trans sy
  · rw [rotate,hm,sy]
  · rw [rotate,rotate]; exact he


/-- The two inequalities in the statement of the approximation theorem. -/
theorem benchmarks {κ : Type} [Fintype κ] [DecidableEq κ]
    (D : Spectra H K S T) (hh : Hᵀ = H) (hk : Kᵀ = K) (hs : Sᵀ = -S) (ht : Tᵀ = -T)
    (g : I n → κ) (τ : I n → I n) (e : I n → ℝ)
    (planes : TraceAlgorithm.Planes g τ e (D.Rᵀ * S * D.R)) :
    let V := feasible (H+S) (K+T)
    let W := TraceLift.values (H+S) (K+T)
    ∃ Z, O Z ∧ (F H K Z = u D ∨ F S T Z = v D) ∧
      F (H+S) (K+T) Z - sInf V ≥ 2/3 * (sSup V - sInf V) ∧
      F (H+S) (K+T) Z - sInf W ≥ 2/3 * (sSup W - sInf W) := by
  obtain ⟨x,y,z,_,_,_,_,_,_,_,_,hz,hs',b⟩ := two_thirds D hh hk hs ht g τ e planes
  exact ⟨_,hz,hs',b.2.2.1,b.2.2.2.1⟩

theorem fit_range (A B X : Sq n) (ho : O X) (lo hi : ℝ)
    (h : F A B X - lo ≥ 2/3*(hi-lo)) :
    let c := TraceCut.frobSq A + TraceCut.frobSq B
    TraceCut.frobSq (Aᵀ-X*B*Xᵀ) - (c-2*hi) ≤ ((c-2*lo)-(c-2*hi))/3 := by
  have t := TraceSpectral.procrustes A B X ho
  change TraceCut.frobSq (Aᵀ-X*B*Xᵀ) =
    TraceCut.frobSq A + TraceCut.frobSq B - 2 * F A B X at t
  dsimp only
  linarith only [h,t]

#print axioms sdp_bound
#print axioms endpoints
#print axioms witnesses
#print axioms two_thirds
#print axioms benchmarks
#print axioms fit_range
end TracePaper
