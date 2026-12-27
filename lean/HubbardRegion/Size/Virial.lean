-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Scale
public import HubbardRegion.Size.Shape

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

lemma energy_scale (hf : Competitor (whole d) F) (hr : 0 < r) :
    energy (whole d) (inflate F r) =
      r^2 * kinetic (whole d) F + (exchangeDensity d.toNat * (volume (phase F)).toReal) /
        r^d.toNat := by
  rw [energy,Direct.kinetic_eq Closure.chart_whole (zoom_tuple hf.1.1 hr),
    Direct.kinetic_eq Closure.chart_whole hf.1.1,phase_scale F hr]
  simp only [whole,dilation_volume hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (r^d.toNat)⁻¹)]
  simp_rw [kinetic_scale F hr]
  rw [integral_const_mul,Contact.scale_integral hr (kineticDensity F),smul_eq_mul]
  field_simp

lemma virial_calc {a v : ℝ} (k : ℕ) (h : ∀ r : ℝ, 0 < r → a+v ≤ r^2*a + v/r^k) :
    2*a = (k:ℝ)*v := by
  have hm : IsLocalMin (fun r : ℝ => r^2*a+v/r^k) 1 := by
    filter_upwards [lt_mem_nhds (one_pos : (0:ℝ) < 1)] with r hr
    simpa using h r hr
  have hid := hasDerivAt_id' (1:ℝ)
  have he := hm.hasDerivAt_eq_zero (((hid.pow 2).mul_const a).add
    ((hasDerivAt_const (1:ℝ) v).div (hid.pow k) (by simp)))
  norm_num at he
  linarith

theorem virial (hf : Minimizes (whole d) F) :
    exchangeDensity d.toNat * (volume (phase F)).toReal =
      2 / (d.toReal+2) * cost (whole d) j := by
  let q := kinetic (whole d) F
  let v := exchangeDensity d.toNat * (volume (phase F)).toReal
  have hl : ∀ r : ℝ, 0 < r → q+v ≤ r^2*q + v/r^d.toNat := by
    intro r hr
    change q+v ≤ r^2 * kinetic (whole d) F + (exchangeDensity d.toNat * (volume (phase F)).toReal) / r^d.toNat
    rw [← energy_scale hf.1 hr]
    exact hf.2.trans_le (cost_le (dilated_competitor hf.1 hr))
  have hm : q+v = cost (whole d) j := hf.2
  have ht := virial_calc _ hl
  have hd : d.toReal = (d.toNat:ℝ) := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
  change v = _
  rw [hd,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linarith only [hm,ht]

def volumeFactor (d : Dim) (C : ℝ) := (2 / (d.toReal+2)) * C / exchangeDensity d.toNat

theorem precise_volume {c C : ℝ} (h : Bounds d c C) (hj : 1 ≤ j) (hf : Minimizes (whole d) F) :
    |(volume (phase F)).toReal - (rhoStarConst d)⁻¹ * j| ≤ volumeFactor d C * skin d j := by
  have hd := dim_toReal_pos d
  have ha := exchangeDensity_pos d
  have hq : 0 < 2 / (d.toReal+2) := by positivity
  have hs : 0 ≤ skin d j := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h0 := mul_nonneg h.pos.le hs
  have hh := (le_add_of_nonneg_right h0).trans (h.low j hj)
  have h1 := mul_le_mul_of_nonneg_left hh hq.le
  have h2 := mul_le_mul_of_nonneg_left (h.high j hj) hq.le
  unfold bulk at h1 h2
  have he : exchangeDensity d.toNat * (rhoStarConst d)⁻¹ = (2/(d.toReal+2))*kappaConst d := by
    rw [← div_eq_mul_inv,exchangeDensity_div_rhoStar]
  have ht := virial hf
  have hp : (volume (phase F)).toReal - (rhoStarConst d)⁻¹ * j ≥ 0 := by
    apply nonneg_of_mul_nonneg_right _ ha
    linarith only [congrArg (fun x => x * (j:ℝ)) he,h1,ht]
  rw [abs_of_nonneg hp,volumeFactor,div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [congrArg (fun x => x * (j:ℝ)) he,h2,ht]

end Size

end HubbardRegion
