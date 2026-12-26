module
/- Arithmetic consequences of inequalities in Sections 3 and 6 and Appendix A.
   The hypotheses below are explicit. The convex duality and probabilistic
   rounding theorems in Appendix A are not formalized here. -/
public import TraceOriginal
public import TraceRange

@[expose] public section
noncomputable section
namespace TraceConsequences

/-- The midpoint threshold tolerates every fixed additive error after scaling.
    p is the original optimum, z approximates the scaled optimum, and a is
    the positive integer multiplier. -/
theorem additive (yes : Prop) (p τ δ z : ℝ) (a : ℕ)
    (hδ : 0 < δ) (ha : δ ≤ (a : ℝ))
    (left : yes → τ + 2 ≤ p) (right : ¬yes → p ≤ τ - 7/4)
    (err : |z - a*p| ≤ δ) : yes ↔ (a : ℝ)*τ ≤ z := by
  have hp : (0 : ℝ) < a := lt_of_lt_of_le hδ ha
  obtain ⟨hl, hr⟩ := abs_le.mp err
  constructor
  · intro h
    linarith only [mul_le_mul_of_nonneg_left (left h) hp.le, hl, ha, hp]
  · intro h
    by_contra hn
    linarith only [mul_le_mul_of_nonneg_left (right hn) hp.le, hr, ha, hp,h]

/-- Equation (38). q is the value for f and z the value for -f. -/
theorem gaps (l p L U q z : ℝ) (hl : L ≤ l) (hu : p ≤ U)
    (hq : q ≤ p) (hz : z ≤ -l) (fwd : 2*U+l ≤ 3*q)
    (rev : 2*(-L)-p ≤ 3*z) :
    (0 ≤ U-p ∧ U-p ≤ (p-l)/2) ∧ (0 ≤ l-L ∧ l-L ≤ (p-l)/2) ∧
      U-L ≤ 2*(p-l) := by
  exact ⟨⟨sub_nonneg.mpr hu,by linarith⟩, ⟨sub_nonneg.mpr hl,by linarith⟩,
    by linarith⟩

/-- Equation (39), including any value q satisfying the mixed inequality. -/
theorem ratios (l p L U q : ℝ) (hl : L ≤ l) (hu : p ≤ U) (hp : l < p)
    (h : 2*U+l ≤ 3*q) :
    2/3 + 2*(U-p)/(3*(p-l)) ≤ (q-l)/(p-l) ∧
    2/3 + (l-L)/(3*(U-L)) ≤ (q-L)/(U-L) := by
  have a : 0 < p-l := sub_pos.mpr hp
  have b : 0 < U-L := by linarith
  constructor
  · apply (le_div_iff₀ a).mpr
    have eq : 2*(U-p)/(3*(p-l))*(p-l) = 2*(U-p)/3 := by
      field_simp
    rw [add_mul,eq]
    linarith
  · apply (le_div_iff₀ b).mpr
    have eq : (l-L)/(3*(U-L))*(U-L) = (l-L)/3 := by
      field_simp
    rw [add_mul,eq]
    linarith

/-- Finite epsilon bounds yielding both necessary conditions in (40). -/
theorem near_sharp (l p L U q ε : ℝ) (hl : L ≤ l) (hu : p ≤ U) (hp : l < p)
    (h : 2*U+l ≤ 3*q) (hw : U-L ≤ 2*(p-l)) (he : 0 ≤ ε)
    (hf : (q-l)/(p-l) ≤ 2/3 + ε) (hs : (q-L)/(U-L) ≤ 2/3 + ε) :
    (0 ≤ (U-p)/(p-l) ∧ (U-p)/(p-l) ≤ 3*ε/2) ∧
    (0 ≤ (l-L)/(p-l) ∧ (l-L)/(p-l) ≤ 6*ε) := by
  have a : 0 < p-l := sub_pos.mpr hp
  have b : 0 < U-L := by linarith
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hu) a.le,(div_le_iff₀ a).mpr ?_⟩,
    ⟨div_nonneg (sub_nonneg.mpr hl) a.le,(div_le_iff₀ a).mpr ?_⟩⟩
  · linarith only [h, (div_le_iff₀ a).mp hf]
  · linarith only [h, (div_le_iff₀ b).mp hs, mul_le_mul_of_nonneg_left hw he]

/-- Appendix A: the value identity, conditional on a dual certificate. -/
theorem shift_identity {α : Type} (V : Set α) (F D : α → ℝ) (L U : ℝ)
    (shift : ∀ x ∈ V, D x = F x - L) (w : α) (hw : w ∈ V)
    (hopt : ∀ x ∈ V, F x ≤ F w) (hU : F w = U) :
    D w = U-L ∧ ∀ x ∈ V, D x ≤ D w := by
  refine ⟨by rw [shift w hw,hU],?_⟩
  intro x hx
  rw [shift x hx,shift w hw]
  linarith only [hopt x hx]

open TraceOriginal TraceCut in
/-- Section 3. Connect the additive estimate directly to the graph, the
    integer threshold and the supremum of the constructed trace objective. -/
theorem graph_additive {n : ℕ} [NeZero n] (r : ℕ) (e : Graph n)
    (hu : upper e) (k : ℕ) (δ z : ℝ) (a : ℕ) (hδ : 0 < δ) (ha : δ ≤ (a : ℝ))
    (herr : |z - a * opt r e| ≤ δ) :
    (∃ s, k ≤ cutSize e s) ↔ (a : ℝ) * (threshold r e k : ℝ) ≤ z := by
  obtain ⟨s, hm, hmin, hmax⟩ := optimal_gap r e hu
  rw [cast_threshold]
  apply additive _ (opt r e) _ δ z a hδ ha _ _ herr
  · rintro ⟨t,ht⟩
    have hc : (k : ℝ) ≤ cutSize e s := by exact_mod_cast ht.trans (hm t)
    unfold level at hmin ⊢
    linarith only [hc,hmin]
  · intro h
    have hlt : cutSize e s < k := lt_of_not_ge fun hks => h ⟨s,hks⟩
    have hc : (cutSize e s : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
    unfold level at hmax ⊢
    linarith only [hc,hmax]

/-- Equation (40), directly in epsilon-N form. Since the ratios are bounded
    below by 2/3, convergence from above suffices in the hypothesis. -/
theorem gap_limits (l p L U q : ℕ → ℝ)
    (bounds : ∀ i, L i ≤ l i ∧ p i ≤ U i ∧ l i < p i ∧
      2*U i + l i ≤ 3*q i ∧ U i-L i ≤ 2*(p i-l i))
    (sharp : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N,
      (q i-l i)/(p i-l i) ≤ 2/3 + ε ∧ (q i-L i)/(U i-L i) ≤ 2/3 + ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N,
      |(U i-p i)/(p i-l i)| < ε ∧ |(l i-L i)/(p i-l i)| < ε := by
  intro ε he
  have hn : 0 < ε/7 := by linarith
  obtain ⟨N,hN⟩ := sharp (ε/7) hn
  refine ⟨N, ?_⟩
  intro i hi
  obtain ⟨hl,hu,hp,hq,hw⟩ := bounds i
  obtain ⟨hf,hs⟩ := hN i hi
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := near_sharp _ _ _ _ _ _ hl hu hp hq hw hn.le hf hs
  rw [abs_of_nonneg a,abs_of_nonneg c]
  constructor
  · linarith only [b,he]
  · linarith only [d,he]

#print axioms graph_additive
#print axioms gap_limits
#print axioms additive
#print axioms gaps
#print axioms ratios
#print axioms near_sharp
#print axioms shift_identity
end TraceConsequences
