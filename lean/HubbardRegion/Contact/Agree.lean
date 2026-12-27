-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Spin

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

variable {G : Field d (Space d) j}

lemma RadialProfile.agrees (h : RadialProfile χ ν β G)
    (hχ : ∀ x ∈ unitBall d, χ x = 1) (hβ : 0 < β) (hν : ‖ν‖ = 1) :
    ∃ (g : EuclideanSpace ℂ (Fin j)) (w : Spinor), ‖g‖ = 1 ∧ ‖w‖ = 1 ∧
      ∀ᵐ x ∂volume.restrict (unitBall d), ∀ i,
        G.value i x = (profile ν β g w).value i x ∧
        ∀ a, G.grad i a x = (profile ν β g w).grad i a x := by
  obtain ⟨g,w,hg,hw,he⟩ := h.spin hχ hβ hν
  have hzero : Vanish volume G := vanish_of_components (D := whole d)
    (fun i a => chart_zero chart_whole (h.sobolev i).1 ((h.sobolev i).2 a).1
      (interior_zero isOpen_univ (lift_interior chart_whole h.sobolev) i a))
  refine ⟨g,w,hg,hw,?_⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet (unitBall d) from Metric.isOpen_ball.measurableSet),
    ae_restrict_of_ae ((ae_restrict_iff' (half_open ν).measurableSet).mp he),
    ae_restrict_of_ae (h.on_half hχ hβ),ae_restrict_of_ae h.modulus,
    ae_restrict_of_ae hzero] with x hx he' hd hm hz
  intro i
  by_cases hn : ⟪x,ν⟫_ℝ < 0
  · have hmem : x ∈ half ν := ⟨hx,hn⟩
    have hs : slope ν β x = β * negativePart ν x := by
      simp [slope,negativePart,max_eq_left (neg_pos.mpr hn).le]
    constructor
    · rw [he' hmem,hs]; rfl
    intro a
    rw [(hd hmem).2,he' hmem,smul_smul,div_mul_cancel₀ _ (half_slope hβ hmem).ne']
    simp [profile,hn]
  · have hneg : negativePart ν x = 0 := max_eq_right (neg_nonpos.mpr (le_of_not_gt hn))
    have hv : x ∉ phase G := by
      have hh : magnitude G x = 0 := by rw [← hm,ramp,hneg,mul_zero,mul_zero]
      exact fun hp => (Real.sqrt_pos.mpr (show 0 < density G x from hp)).ne' hh
    simp [profile,hneg,hn,zero_off_phase G hv,hz hv]

lemma restrict_strong {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B : Set Y}
    {f g : ℕ → Y → Spinor} {u v : Y → Spinor} (hf : StrongL2 μ f u)
    (he : ∀ n, f n =ᵐ[μ.restrict B] g n) (hu : u =ᵐ[μ.restrict B] v) :
    StrongL2 (μ.restrict B) g v := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
    (fun _ => zero_le) (fun n => ?_)
  rw [← eLpNorm_congr_ae ((he n).sub hu)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end Contact

end HubbardRegion
