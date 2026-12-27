-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Extract

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

variable {χ : Space d → ℝ} {ν : Space d} {β : ℝ}

lemma recover {r : ℝ} (hr : 0 < r) (hs : ContDiff ℝ ∞ χ)
    (hχ : ∀ x ∈ unitBall d, χ x = 1) (p : Space d) {x : Space d} (hx : x ∈ unitBall d)
    (i : Fin j) :
    (focus (center D p) F χ r).value i x = (blowUp D F p r).value i x ∧
    ∀ a, (focus (center D p) F χ r).grad i a x = (blowUp D F p r).grad i a x := by
  have h₁ : χ =ᶠ[𝓝 x] fun _ => 1 := (Metric.isOpen_ball.eventually_mem hx).mono hχ
  constructor
  · rw [zoom_value _ _ hr,hχ _ hx,one_smul]
    simp only [center,blowUp,add_comm _ p]
  · intro a
    simp only [focus,zoom,blowUp,whole,id_eq,zero_add,trim,Cutoff.trim,lift,
      Function.comp_apply,center,rescale_at hs r,inv_smul_smul₀ hr.ne',h₁.fderiv_eq,
      fderiv_const_apply,zero_apply,mul_zero,zero_smul,add_zero]
    simp only [rescale,inv_smul_smul₀ hr.ne',hχ _ hx,one_smul,add_comm _ p]

lemma choose_cut (d : Dim) :
    ∃ χ : Space d → ℝ, InteriorTest (Metric.ball 0 2) χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ unitBall d, χ x = 1) := by
  obtain ⟨χ,hχ,hc,ht,he,hn⟩ := OAI.Bernoulli.exists_cutoff
    (isCompact_closedBall (0 : Space d) 1) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 2))
  exact ⟨χ,⟨hχ,hc,ht⟩,fun x => (hn x).1,fun x hx =>
    he.self_of_nhdsSet x (Metric.ball_subset_closedBall hx)⟩

end Contact

end HubbardRegion
