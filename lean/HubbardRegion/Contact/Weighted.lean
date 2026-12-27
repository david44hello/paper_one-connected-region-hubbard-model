-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.RampEnergy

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

lemma weighted_sq {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
  have hi : 0 ≤ ∫ x, ‖f x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hi]
  simp only [Real.norm_eq_abs,sq_abs]

lemma weighted_tendsto {μ : Measure X} {f : ℕ → X → ℝ} {g w : X → ℝ}
    (hg : MemLp g 2 μ) (hw : MemLp w ∞ μ)
    (hl : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w x ^ 2 * f n x ^ 2 ∂μ) atTop
      (𝓝 (∫ x, w x ^ 2 * g x ^ 2 ∂μ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually_lt_const ENNReal.zero_lt_top)
  have hf (n : ℕ) : MemLp (f (n+N)) 2 μ := by
    have he := hN (n+N) (Nat.le_add_left _ _)
    have h : MemLp (f (n+N) - g) 2 μ := he
    simpa using h.add hg
  have ht := (tendsto_add_atTop_iff_nat N).mpr hl
  have h' : Tendsto (fun n => eLpNorm (w • f (n+N) - w • g) 2 μ) atTop (𝓝 0) := by
    have hm := ENNReal.Tendsto.const_mul (a := eLpNorm w ∞ μ) ht (Or.inr hw.eLpNorm_ne_top)
    rw [mul_zero] at hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => zero_le) (fun n => ?_)
    rw [← smul_sub]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => hw.smul (hf n)) _
    (hw.smul hg)).mpr h'
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [weighted_sq,smul_eq_mul,Pi.mul_apply,mul_pow] using hlim.norm.pow 2

end Contact

end HubbardRegion
