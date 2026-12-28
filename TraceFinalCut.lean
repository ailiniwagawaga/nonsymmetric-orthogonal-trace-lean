module
/- The two-matrix reduction, with the offset r used in TraceOriginal.
   The graph threshold is k.  The statements below concern exact witnesses
   and diagonal bounds, not machine models or complexity classes. -/
public import TraceOriginal

@[expose] public section
noncomputable section
namespace TraceFinalCut
open Matrix Finset TraceCut TraceOriginal
open scoped Matrix

variable {n : ℕ}
abbrev Sq (n : ℕ) := Mat (Fin n)

/-- Membership in the full set of maximizers of a single component. -/
def maximizes (U V X : Sq n) : Prop :=
  Xᵀ * X = 1 ∧ ∀ Y : Sq n, Yᵀ * Y = 1 → F U V Y ≤ F U V X

def selectable (r : ℕ) (e : Graph n) (X : Sq n) : Prop :=
  maximizes (M n • D n r) (D n r) X ∨ maximizes (S e) (T n) X

theorem signs_maximize (r : ℕ) (s : Fin n → Bool) :
    maximizes (M n • D n r) (D n r) (Q s) := by
  refine ⟨Q_orth s, ?_⟩
  intro Y hy
  have hq := diagonal_loss (d r) (Q s) (Q_orth s)
  rw [no_tax, zero_div] at hq
  have hY := diagonal_loss (d r) Y hy
  have ht : 0 ≤ tax (gapWeight (d r)) Y := by
    unfold tax gapWeight
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hf : F (D n r) (D n r) Y ≤ F (D n r) (D n r) (Q s) := by
    unfold D
    linarith only [hY,hq,ht]
  have h := mul_le_mul_of_nonneg_left hf (show 0 ≤ M n by unfold M; positivity)
  simpa only [F, smul_mul_assoc, trace_smul, smul_eq_mul] using h

variable [NeZero n]

/-- The YES witness is in the symmetric branch. The NO estimate holds
    everywhere on the orthogonal group and hence on both branches. -/
theorem selected_gap (r : ℕ) (e : Graph n) (hu : upper e) (k : ℕ) :
    ((∃ s, k ≤ cutSize e s) → ∃ X, selectable r e X ∧
      (threshold r e k : ℝ) + 2 ≤ val r e X) ∧
    ((∀ s, cutSize e s < k) → ∀ X, selectable r e X →
      val r e X < (threshold r e k : ℝ) - 1) := by
  rw [cast_threshold]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨Q s, Or.inl (signs_maximize r s), ?_⟩
    rw [sign_score r e hu]
    have hc : (k : ℝ) ≤ cutSize e s := by exact_mod_cast h
    unfold level
    linarith only [hc]
  · intro h X hx
    have ho : Xᵀ * X = 1 := hx.elim (fun f => f.1) (fun f => f.1)
    linarith only [(decision_gap r e hu k).2 h X ho]

/-- The full integer trace objective at a maximizer of either component. -/
theorem selected_decision (r : ℕ) (e : Graph n) (hu : upper e) (k : ℕ) :
    (∃ s, k ≤ cutSize e s) ↔
      ∃ X, selectable r e X ∧
        (threshold r e k : ℝ) ≤
          trace ((Matrix.of fun i j => (entry ((4 * (n : ℤ)^4 + 1)) r e i j : ℝ)) * X *
            (Matrix.of fun i j => (entry 1 r (@full n) i j : ℝ)) * Xᵀ) := by
  constructor
  · intro h
    obtain ⟨X,hx,hv⟩ := (selected_gap r e hu k).1 h
    refine ⟨X,hx,?_⟩
    rw [cast_A, cast_B]
    change (threshold r e k : ℝ) ≤ val r e X
    linarith only [hv]
  · rintro ⟨X,hx,hv⟩
    exact (integer_decision r e hu k).mpr
      ⟨X, hx.elim (fun f => f.1) (fun f => f.1), hv⟩

/-- The symmetric part is diagonal, positive and attains both bounds.
    Thus its spectral condition number is the displayed endpoint ratio. -/
def diagonalCertificate (H : Sq n) (m : ℝ) (r : ℕ) (ε : ℝ) : Prop :=
  let C := (1/2 : ℝ) • (H + Hᵀ)
  let lo := m * ((r : ℝ) + 1)
  let hi := m * ((r : ℝ) + n)
  0 < lo ∧ hi / lo < 1 + ε ∧
    (∀ i j, i ≠ j → C i j = 0) ∧
    (∀ i, lo ≤ C i i ∧ C i i ≤ hi) ∧
    (∃ i, C i i = lo) ∧ (∃ i, C i i = hi)

lemma shifted_diagonal (e : Graph n) (m : ℝ) (hm : 0 < m)
    (a : ℕ) (ε : ℝ) (he : 0 < ε) (ha : 1 / ε < (a : ℝ)) :
    diagonalCertificate (m • D n (a*n) + S e) m (a*n) ε := by
  let r := a*n
  have hmat : (1/2 : ℝ) • ((m • D n r + S e) + (m • D n r + S e)ᵀ) = m • D n r := by
    rw [transpose_add, skewT]
    have ht : (m • D n r)ᵀ = m • D n r := by simp [D]
    rw [ht]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  change diagonalCertificate (m • D n r + S e) m r ε
  unfold diagonalCertificate
  rw [hmat]
  have hlo : 0 < m * ((r : ℝ)+1) := by positivity
  have heq (i : Fin n) : (m • D n r) i i = m * ((r : ℝ) + i.val + 1) := by
    simp [D,d]
  refine ⟨hlo, (div_lt_iff₀ hlo).mpr ?_, ?_, ?_, ?_, ?_⟩
  · have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
    have hw := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp ha) hn
    have hi : (r : ℝ) + n < (1 + ε) * ((r : ℝ)+1) := by
      simp only [r,Nat.cast_mul]
      linarith only [hw,he]
    linarith only [mul_lt_mul_of_pos_left hi hm]
  · intro i j h
    simp [D,h]
  · intro i
    rw [heq]
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α:=ℝ) i.val]) hm.le,
      mul_le_mul_of_nonneg_left (by linarith only [hi]) hm.le⟩
  · exact ⟨0, by simp [heq]⟩
  · have hn := NeZero.pos n
    let last : Fin n := ⟨n-1,by omega⟩
    have hh : (last.val : ℝ)+1 = n := by
      have hv : last.val + 1 = n := by change n - 1 + 1 = n; omega
      exact_mod_cast hv
    refine ⟨last, ?_⟩
    rw [heq]
    congr 1
    linarith only [hh]

/-- One shift multiplier works for every dimension, graph and threshold. -/
theorem uniform_shift (ε : ℝ) (he : 0 < ε) :
    ∃ a : ℕ, 1 / ε < (a : ℝ) ∧
      ∀ (N : ℕ) [NeZero N] (e : Graph N), upper e → ∀ k : ℕ,
        diagonalCertificate (A (a*N) e) (M N) (a*N) ε ∧
        diagonalCertificate (B N (a*N)) 1 (a*N) ε ∧
        ((∃ s, k ≤ cutSize e s) ↔
          ∃ X : Sq N, Xᵀ * X = 1 ∧
            (threshold (a*N) e k : ℝ) ≤ val (a*N) e X) ∧
        ((∃ s, k ≤ cutSize e s) ↔
          ∃ X, selectable (a*N) e X ∧
            (threshold (a*N) e k : ℝ) ≤ val (a*N) e X) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (1/ε)
  refine ⟨a,ha,?_⟩
  intro N inst e hu k
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  refine ⟨shifted_diagonal e (M N) (by unfold M; positivity) a ε he ha,
    by simpa [B,T] using shifted_diagonal (@full N) 1 (by norm_num) a ε he ha, ?_, ?_⟩
  · rw [cast_threshold]; exact decision (a*N) e hu k
  · have hs := selected_decision (a*N) e hu k
    rw [cast_A,cast_B] at hs
    exact hs

#print axioms signs_maximize
#print axioms selected_gap
#print axioms selected_decision
#print axioms shifted_diagonal
#print axioms uniform_shift
end TraceFinalCut
