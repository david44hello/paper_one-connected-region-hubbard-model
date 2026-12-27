-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Charge

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation HubbardSurface.Sec1
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {d : Dim} {j m : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {p : Fin j → ℝ} {i : Fin j}

open HubbardSurface
variable {c C V W : ℝ}

lemma power_tangent (d : Dim) (hw : 0 < W) {x : ℝ} (hx : 0 ≤ x) :
    x^exponent d ≤ W^exponent d + W^(exponent d - 1)*x := by
  rcases le_total x W with h|h
  · exact (Real.rpow_le_rpow hx h (exponent_pos d).le).trans (le_add_of_nonneg_right
      (by positivity))
  have hp := hw.trans_le h
  have he : exponent d - 1 ≤ 0 := by
    have hd := dim_toReal_pos d
    unfold exponent
    linarith [show 0 < 1/d.toReal by positivity]
  have hh := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hw h he) hx
  rw [Real.rpow_sub_one hp.ne',div_mul_cancel₀ _ hp.ne'] at hh
  exact hh.trans (le_add_of_nonneg_left (by positivity))

lemma cost_tangent (h : Bounds d c C) (hw : 0 < W) (j : ℕ) :
    cost (whole d) j ≤ (kappaConst d + C*W^(exponent d - 1))*j + C*W^exponent d := by
  have hC := h.pos.trans h.large
  by_cases hj : 1 ≤ j
  · have hx := h.high j hj
    change cost (whole d) j ≤ kappaConst d*j+C*(j:ℝ)^exponent d at hx
    linarith only [hx,mul_le_mul_of_nonneg_left (power_tangent d hw (Nat.cast_nonneg j)) hC.le]
  rw [show j = 0 by omega,cost_zero,Nat.cast_zero,mul_zero,zero_add]
  positivity

theorem replace_energy [NeZero j] (h : Bounds d c C) (hi : Refill D j)
    (hf : Minimizes D F) (hg : SobolevTuple D G) (hs : Shrinks D F G)
    (hw : 0 < W) (hm : (∫ x, density F x - density G x ∂D.vol) ≤ V^2*W) :
    energy D F ≤ energy D G + kappaConst d * (∫ x, density F x - density G x ∂D.vol) +
      C*(1+V^2)*W^exponent d := by
  let μ := kappaConst d + C*W^(exponent d - 1)
  have hC := h.pos.trans h.large
  have hh := gram_difference hf.1.1.1 hg hs
  rw [hf.1.1.2.1] at hh
  obtain ⟨n,hn,he⟩ := charge hg (hs.rank hf.1.1.2.2)
    (ne_top_of_le_ne_top hf.1.2.1 (measure_mono_ae hs.phase_le)) hh μ
  have hx := (hi n hn).trans (add_le_add le_rfl (cost_tangent h hw (j-n)))
  rw [Nat.cast_sub hn] at hx
  have hl : (∫ x, density F x - density G x ∂D.vol) = (j:ℝ) - (gram D G).trace.re := by
    rw [integral_sub (density_integrable hf.1.1.1) (density_integrable hg),
      ← trace_gram hf.1.1.1,← trace_gram hg,hf.1.1.2.1]
    simp
  have ht := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ C*W^(exponent d - 1))
  have hv : W^(exponent d - 1)*W = W^exponent d := by
    rw [Real.rpow_sub_one hw.ne',div_mul_cancel₀ _ hw.ne']
  rw [hl] at ht
  rw [hl,hf.2]
  unfold μ at he
  linarith only [he,hx,ht,congrArg (fun y => C*V^2*y) hv]

end Size

end HubbardRegion
