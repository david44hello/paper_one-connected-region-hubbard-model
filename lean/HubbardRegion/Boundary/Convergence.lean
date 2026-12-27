-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Integral

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

variable {U : Set (Space d)} {M K c : ℝ} {dv : Space d → Space d}

variable {a t α : ℝ}


variable {β δ ε : ℝ}


variable (h : Setup ν κ m R c C M K U v)
include h

lemma Setup.integral_small (hv : MemLp v 2 (volume.restrict U))
    (hβ : 0 < β) (hb : ∀ b ∈ Slopes ν κ m R v, β ≤ b)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ b ∈ Slopes ν κ m R v, b < β + ε)
    {q : ℝ} (hq : 0 < q) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (∫ x, ‖errorAt ν β v r x‖^2 ∂measure2 d) < q := by
  obtain ⟨ε,hε,hε',he⟩ := choose_tolerance (half_pos hq) one_pos
    (4*(β+1) * (measure2 d).real Set.univ * (3*(β+1)))
  obtain ⟨A,a,hA,ha,ha',hcap⟩ := choose_cap h.ext.unit hε
  have hc := h.small.slope
  obtain ⟨δ,hδ,hδs,hd⟩ := choose_tolerance (half_pos hq) (lt_min hε
    (by positivity : 0 < c/4)) (4*(β+1)*(6*K*A^d.toNat*A))
  obtain ⟨b,ρ,hρ,hρ',hu,hb₀,hb₁,hb₂,hz⟩ :=
    h.signal hb hnear ha hδ (hδs.trans (min_le_right _ _))
  have hA' : 0 < A := by linarith
  have hk := h.small.curve_pos
  have hm := h.small.margin
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ρ/(6*A)),
    Ioo_mem_nhdsGT (by positivity : 0 < ε/(4*κ)),
    Ioo_mem_nhdsGT (by positivity : 0 < ε/(16*m))] with r hr hs ht
  have hr₀ := hr.1
  have hs₁ := (lt_div_iff₀' (by positivity)).mp hs.2
  have ht₁ := (lt_div_iff₀' (by positivity)).mp ht.2
  have hr₁ : 6*(A*r) ≤ ρ := by
    rw [← mul_assoc]
    exact ((lt_div_iff₀' (by positivity)).mp hr.2).le
  have hr₂ := hr₁.trans hρ'
  have hu' : Bound ν κ m v b (3*(A*r)) := fun x hx => hu x (by nlinarith)
  obtain ⟨z,hzn,hzg⟩ := hz _ (mul_pos hA' hr₀) hr₁
  obtain ⟨hgi,hgn,hgv⟩ := h.defect_bound hv hr₀ hA' ha ha' hr₂ hδ hb₀ hu' hzn hzg
  have hl := error_mem h.open_set h.inside hv hr₀ (by nlinarith : 2*r ≤ R) ν β
  have hpt (x : Space d) (hx : x ∈ ball2 d) := h.point hr₀ hA ha hcap hβ hb₁
    (hb₂.trans (by linarith [hδs.trans (min_le_left _ _)] : β+δ ≤ β+ε)) hε hε'
    (x := x) (by simpa [ball2] using (Metric.ball_subset_closedBall hx))
    hr₂ hs₁.le ht₁.le hu' (hgn x)
  refine (integrate_error hl hgi hgn hβ hpt).trans_lt ?_
  linarith only [he,hd,mul_le_mul_of_nonneg_left hgv (by positivity : 0 ≤ 4*(β+1))]

lemma Setup.limit (hv : MemLp v 2 (volume.restrict U)) :
    ∃ β : ℝ, 0 < β ∧ Tendsto (fun r => eLpNorm (errorAt ν β v r) 2 (measure2 d))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨β,hβ,hb,hnear⟩ := h.least
  have hp := (half_pos h.small.slope).trans_le hβ
  have hl : Tendsto (fun r => ∫ x, ‖errorAt ν β v r x‖^2 ∂measure2 d)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_order.mpr ⟨fun _ hq => Eventually.of_forall fun _ =>
      hq.trans_le (integral_nonneg fun _ => sq_nonneg _),
      fun _ hq => h.integral_small hv hp hb hnear hq⟩
  have ht := ENNReal.tendsto_ofReal hl.sqrt
  rw [Real.sqrt_zero,ENNReal.ofReal_zero] at ht
  refine ⟨β,hp,ht.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos h.small.pos)] with r hr
  have he := error_mem h.open_set h.inside hv hr.1 (by linarith [hr.2] : 2*r ≤ R) ν β
  rw [he.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp [Real.sqrt_eq_rpow]

end Boundary

end HubbardRegion
