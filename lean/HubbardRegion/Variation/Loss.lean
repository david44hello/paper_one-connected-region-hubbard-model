-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.Trace
public import HubbardRegion.Gram.Integral

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variation
open Ortho
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Matrix
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

lemma density_integrable (hs : SobolevTuple D F) : Integrable (density F) D.vol :=
  integrable_finsetSum _ fun i _ => (hs i).1.integrable_norm_pow (p := 2) (by decide)

lemma trace_gram (hs : SobolevTuple D F) :
    (gram D F).trace.re = ∫ x, density F x ∂D.vol := by
  unfold density
  rw [Matrix.trace, Complex.re_sum, integral_finsetSum _
    (fun i _ => (hs i).1.integrable_norm_pow (p := 2) (by decide))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := integral_re (pairing (hs i).1 (hs i).1)
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re] at he
  change (∫ x, ⟪F.value i x,F.value i x⟫_ℂ ∂D.vol).re = _
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
  exact he.symm

/-- Pointwise scalar contraction, uniform across orbitals. -/
def Shrinks (D : Geometry d X) (F G : Field d X j) : Prop :=
  ∃ a : X → ℝ, AEMeasurable a D.vol ∧
    ∀ᵐ x ∂D.vol, a x ∈ Set.Icc (0:ℝ) 1 ∧ ∀ i, G.value i x = a x • F.value i x

lemma gram_difference (hf : SobolevTuple D F) (hg : SobolevTuple D G)
    (h : Shrinks D F G) : (gram D F - gram D G).PosSemidef := by
  obtain ⟨a,ha,hx⟩ := h
  let b := fun x => Real.sqrt (1 - a x ^ 2)
  have hsq : ∀ᵐ x ∂D.vol, b x ^ 2 = 1 - a x ^ 2 ∧ b x ≤ 1 := by
    filter_upwards [hx] with x h
    have h1 := h.1
    exact ⟨Real.sq_sqrt (by nlinarith [h1.1,h1.2]),
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg (a x)]⟩⟩
  let v := fun i x => (b x : ℂ) • F.value i x
  have hv (i) : MemLp (v i) 2 D.vol := by
    have hm : AEMeasurable (fun x => (b x : ℂ)) D.vol :=
      Complex.continuous_ofReal.measurable.comp_aemeasurable
        (Real.continuous_sqrt.measurable.comp_aemeasurable (aemeasurable_const.sub (ha.pow_const 2)))
    apply (hf i).1.mono (hm.aestronglyMeasurable.smul (hf i).1.aestronglyMeasurable)
    filter_upwards [hsq] with x hb
    change ‖(b x : ℂ) • F.value i x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.2
  have hid : gram D F - gram D G = Matrix.gram ℂ (fun i => (hv i).toLp (v i)) := by
    ext i k
    rw [Matrix.sub_apply, gram, gram, Matrix.of_apply, Matrix.of_apply, Matrix.gram_apply,
      L2.inner_def, ← integral_sub (pairing (hf i).1 (hf k).1) (pairing (hg i).1 (hg k).1)]
    apply integral_congr_ae
    filter_upwards [hx,hsq,(hv i).coeFn_toLp,(hv k).coeFn_toLp] with x he hb hi hk
    simp only [hi,hk,v,he.2,RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hb' : (b x : ℂ) ^ 2 = 1 - (a x : ℂ)^2 := by exact_mod_cast hb.1
    linear_combination -⟪F.value i x, F.value k x⟫_ℂ * hb'
  rw [hid]
  exact Matrix.posSemidef_gram _ _

theorem loss_norm (hf : Admissible D F) (hg : SobolevTuple D G) (h : Shrinks D F G) :
    ‖gram D G - 1‖ ≤ ∫ x, density F x - density G x ∂D.vol := by
  have ht := norm_le_trace (gram_difference hf.1 hg h)
  rw [Matrix.trace_sub, Complex.sub_re, trace_gram hf.1, trace_gram hg, hf.2.1, norm_sub_rev] at ht
  rw [integral_sub (density_integrable hf.1) (density_integrable hg)]
  exact ht

end Variation

end HubbardRegion
