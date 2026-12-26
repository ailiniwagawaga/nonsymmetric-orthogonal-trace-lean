module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace TraceRange
open Finset
theorem certificate (q b M lo hi : ℝ)
    (h : 2*M+b ≤ 3*q) (left : lo ≤ b) (right : hi ≤ M)
    (hq : q ≤ hi) (width : lo < hi) (gap : b < M) :
    (2:ℝ)/3 ≤ (q-b)/(M-b) ∧ (q-b)/(M-b) ≤ (q-lo)/(hi-lo) := by
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr gap)).mpr
    linarith
  · apply (div_le_div_iff₀ (sub_pos.mpr gap) (sub_pos.mpr width)).mpr
    have h1 := mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr (hq.trans right))
    have h2 := mul_nonneg (sub_nonneg.mpr right) (show 0 ≤ q-b by linarith)
    linarith

#print axioms certificate
end TraceRange
