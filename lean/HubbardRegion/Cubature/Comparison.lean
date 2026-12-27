-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Forms

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

open HubbardDoping.Spin

section
open HubbardTexture
variable [HubbardTexture.Tuning]

lemma cubic_form (s : Sample) (c : Cut .d3 (s.R .d3) k) (ha : c.coeff = slopeA)
    (sg : T3 s.L → T3 s.L → ℝ) (f : Finset (T3 s.L) → ℂ)
    (χ : T3 s.L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) :
    raw (s := s) c sg f (fun x => vec (χ x)) =
      s.R .d3 ^ 2 * ∑ Y, sharp_torQbar c.blocks c.step χ
        (fun x i => χ x i * amp sg f Y x) := by
  unfold raw sharp_torQbar
  congr 1
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun i _ => ?_
  rw [scale_cubic]
  congr 1
  funext t
  simp only [sharp_torQ,bond,ha,vec_shift,edge,← Pi.single_smul',nsmul_eq_mul,mul_one,
    ← Finset.sum_div]
  rw [div_div,one_div,inv_mul_eq_div]
  refine congrArg (· / (2 * (t:ℝ)^2)) (Finset.sum_congr rfl fun x _ => ?_)
  exact congrArg₂ (· + ·) (local_cubic (hχ x) _) (local_cubic (hχ _) _)

end

section
open HubbardPlane
variable [HubbardPlane.Tuning]

lemma plane_form (s : Sample) (c : Cut .d2 (s.R .d2) k) (ha : c.coeff = slopeA)
    (δ : ℝ) (sg : T2 s.L → T2 s.L → ℝ) (f : Finset (T2 s.L) → ℂ)
    (χ : T2 s.L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) :
    raw (s := s) c sg f (fun x => vec (χ x)) ≤
      s.R .d2 ^ 2 * ∑ Y, sharp_torQbar δ c.blocks c.step χ
        (fun x i => χ x i * amp sg f Y x) := by
  unfold raw sharp_torQbar
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Y _ =>
    Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
  have hscale : ∀ g, HubbardPlane.scaleAvg c.blocks c.step g = blockAverage c.blocks c.step g :=
    fun g => (scale_cubic _ _ g).symm
  rw [hscale]
  apply block_mono
  intro t _
  simp only [sharp_torQ,one_div,inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
  simp only [bond,ha,vec_shift,← Pi.single_smul',nsmul_eq_mul,mul_one]
  exact local_plane δ (hχ x) (hχ _) _

end

end Cubature

end HubbardRegion
