module
/- A single pair of component candidates works for every intermediate
   interval. A single four-dimensional instance gives quantitative
   sharpness for all intermediate intervals at once. -/
public import TracePaper

@[expose] public section
noncomputable section
namespace TraceNested
open Matrix TraceAverage TracePaper
open scoped Matrix
set_option maxHeartbeats 2400000

variable {n : ℕ} {H K S T : Sq n}

/-- A single selected point covers every interval between the feasible
    and SDP intervals. Only the two indicated bounds are needed.
    The inequality remains valid for zero length. -/
theorem simultaneous {κ : Type} [Fintype κ] [DecidableEq κ]
    (D : Spectra H K S T) (hh : Hᵀ = H) (hk : Kᵀ = K) (hs : Sᵀ = -S) (ht : Tᵀ = -T)
    (g : I n → κ) (τ : I n → I n) (e : I n → ℝ)
    (planes : TraceAlgorithm.Planes g τ e (D.Rᵀ * S * D.R)) :
    let V := feasible (H+S) (K+T)
    let W := TraceLift.values (H+S) (K+T)
    ∃ Z, O Z ∧ (F H K Z = u D ∨ F S T Z = v D) ∧
      ∀ a b : ℝ, a ≤ sInf V → b ≤ sSup W →
        F (H+S) (K+T) Z - a ≥ 2/3 * (b-a) := by
  obtain ⟨x,y,z,_,_,_,_,_,_,_,_,hz,hsel,hb⟩ := two_thirds D hh hk hs ht g τ e planes
  refine ⟨_,hz,hsel,?_⟩
  intro a b ha hbb
  have hm := hb.2.1
  linarith only [ha,hbb,hm]

/-- For every t in (0,1], every interval containing the feasible range
    and contained in the SDP range has best-component ratio in
    (2/3, 2/3+t) for the very same matrices. -/
theorem sharp_all {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    let V : Set ℝ := {y | TraceFour.feasible t y}
    let W := TraceLift.values (TraceFour.H t + TraceFour.S t) (TraceFour.K t + TraceFour.T t)
    TraceFour.best t ∧
      ∀ a b : ℝ, sInf W ≤ a → a ≤ sInf V → sSup V ≤ b → b ≤ sSup W →
        a < b ∧ 2/3 < (TraceFour.u t-a)/(b-a) ∧
          (TraceFour.u t-a)/(b-a) < 2/3+t := by
  dsimp only
  rw [TraceLift.four_values]
  refine ⟨(TraceFour.quantitative ht ht1).1, ?_⟩
  intro a b hLa hal hhb hbU
  have hl := (TraceFour.witnesses t).1
  have hh := (TraceFour.witnesses t).2
  have hW : Set.Nonempty {y | TraceFour.lifted t y} :=
    ⟨_, TraceFour.embed hl⟩
  have hlo : -TraceFour.v t ≤ sInf {y | TraceFour.lifted t y} :=
    le_csInf hW (fun _ hy => (TraceFour.bounds ht hy).1)
  have hhi : sSup {y | TraceFour.lifted t y} ≤ TraceFour.u t + TraceFour.v t :=
    csSup_le hW (fun _ hy => (TraceFour.bounds ht hy).2)
  have hVlo : BddBelow {y | TraceFour.feasible t y} :=
    ⟨_,fun _ hy => (TraceFour.bounds ht (TraceFour.embed hy)).1⟩
  have hVhi : BddAbove {y | TraceFour.feasible t y} :=
    ⟨_,fun _ hy => (TraceFour.bounds ht (TraceFour.embed hy)).2⟩
  exact TraceFour.sandwich ht ht1 (hlo.trans hLa)
    (hal.trans (csInf_le hVlo hl)) ((le_csSup hVhi hh).trans hhb) (hbU.trans hhi)

#print axioms simultaneous
#print axioms sharp_all
end TraceNested
