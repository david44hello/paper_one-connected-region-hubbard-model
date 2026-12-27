-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Divide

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

lemma half_exists (hν : ‖ν‖ = 1) : (half ν).Nonempty := by
  refine ⟨(-1/2:ℝ) • ν,?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right,norm_smul,hν,Real.norm_eq_abs]
    norm_num
  · change ⟪(-1/2:ℝ) • ν,ν⟫_ℝ < 0
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hν]
    norm_num

lemma rank_decomposition (v : Fin j → Spinor) (hv : (∑ i, ‖v i‖^2) = 1)
    (w : Spinor) (hw : ‖w‖ = 1) (hr : ∀ i, ∃ z : ℂ, v i = z • w) :
    ∃ g : EuclideanSpace ℂ (Fin j), ‖g‖ = 1 ∧ ∀ i, v i = g i • w := by
  choose z hz using hr
  refine ⟨WithLp.toLp 2 z,?_,hz⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,one_pow]
  simpa only [hz,norm_smul,hw,mul_one,PiLp.toLp_apply] using hv

variable {G : Field d (Space d) j}

lemma RadialProfile.spin (h : RadialProfile χ ν β G) (hχ : ∀ x ∈ unitBall d, χ x = 1)
    (hβ : 0 < β) (hν : ‖ν‖ = 1) :
    ∃ (g : EuclideanSpace ℂ (Fin j)) (w : Spinor), ‖g‖ = 1 ∧ ‖w‖ = 1 ∧
      ∀ᵐ x ∂volume.restrict (half ν), ∀ i,
        G.value i x = slope ν β x • (g i • w) := by
  choose v hv using fun i => weak_constant (half_open ν) (half_convex ν)
    (ratio_mem h hχ hβ i) (ratio_stationary h hχ hβ i)
  have he : ∀ᵐ x ∂volume.restrict (half ν), ∀ i,
      G.value i x = slope ν β x • v i := by
    filter_upwards [ae_all_iff.mpr hv,ae_restrict_mem (half_open ν).measurableSet] with x hx hmem
    intro i
    rw [← hx i,ratio,Set.indicator_of_mem hmem,normalize,
      smul_inv_smul₀ (half_slope hβ hmem).ne']
  have hpos : volume (half ν) ≠ 0 := ((half_open ν).measure_pos volume (half_exists hν)).ne'
  let : NeZero ((volume : Measure (Space d)).restrict (half ν)) :=
    ⟨fun heq => hpos (by
      rw [← Measure.restrict_apply_univ,heq,Measure.coe_zero,Pi.zero_apply])⟩
  have hr : ∀ᵐ x ∂volume, ∃ w, LineAt G x w := h.rank
  obtain ⟨x,hv',hx,hmem,hline⟩ := (he.and ((ae_restrict_of_ae (h.on_half hχ hβ)).and
    ((ae_restrict_mem (half_open ν).measurableSet).and (ae_restrict_of_ae hr)))).exists
  have hm := (hx hmem).1
  have hp := half_slope hβ hmem
  have hg : x ∈ phase G := Real.sqrt_pos.mp (hm.trans_gt hp)
  obtain ⟨w,hw⟩ := hline
  obtain ⟨w,hw,hw'⟩ := line_unit hg hw
  have hu : (∑ i, ‖v i‖^2) = 1 := by
    have ha := Variation.sq_magnitude G x
    rw [hm,density] at ha
    simp only [hv',norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← Finset.mul_sum] at ha
    exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne') (ha.symm.trans (mul_one _).symm)
  have hvw (i) : ∃ z : ℂ, v i = z • w := by
    obtain ⟨z,hz⟩ := hw' i
    refine ⟨↑((slope ν β x)⁻¹) * z,?_⟩
    have hi : v i = (slope ν β x)⁻¹ • G.value i x := by rw [hv',inv_smul_smul₀ hp.ne']
    rw [hi,hz,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul]
    rfl
  obtain ⟨g,hg,hgw⟩ := rank_decomposition v hu w hw hvw
  exact ⟨g,w,hg,hw,he.mono fun y hy i => by rw [hy i,hgw i]⟩

end Contact

end HubbardRegion
