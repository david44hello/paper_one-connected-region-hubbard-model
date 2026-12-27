-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.Derivative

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

def shift (F H : Field d X j) (t : ℝ) : Field d X j where
  value i x := F.value i x - t • H.value i x
  grad i a x := F.grad i a x - t • H.grad i a x

lemma sobolev_shift {H : Field d X j} (hf : SobolevTuple D F)
    (hh : SobolevTuple D H) (t : ℝ) : SobolevTuple D (shift F H t) := by
  intro i
  refine ⟨(hf i).1.sub ((hh i).1.const_smul t), fun a =>
    ⟨((hf i).2 a).1.sub (((hh i).2 a).1.const_smul t), ?_⟩⟩
  have hw := weak_add ((hf i).2 a).2 (weak_smul ((hh i).2 a).2 (-(t:ℂ)))
  simpa only [shift, Function.comp_def, sub_eq_add_neg, neg_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal] using hw

def weighted (F : Field d X j) (b : X → ℝ) (db : Fin d.toNat → X → ℝ) :
    Field d X j where
  value i x := b x • F.value i x
  grad i a x := b x • F.grad i a x + db a x • F.value i x

omit [MeasurableSpace X] in
lemma sq_magnitude (F : Field d X j) (x : X) : magnitude F x ^ 2 = density F x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [MeasurableSpace X] in
lemma scaled_density {x : X} {c : ℝ} (h : ∀ i, G.value i x = c • F.value i x) :
    density G x = c^2 * density F x := by
  simp [density, h, norm_smul, mul_pow, Finset.mul_sum]

lemma contract {H : Field d X j} {b : X → ℝ} {M : ℝ} (hf : SobolevTuple D F)
    (hh : SobolevTuple D H) (hv : ∀ i x, H.value i x = b x • F.value i x)
    (hb : AEMeasurable b D.vol) (hM : ∀ x, b x ∈ Set.Icc 0 M)
    {m : X → ℝ} (hm : Integrable m D.vol) (hl : ∀ x, b x * density F x ≤ m x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ G, Deforms D F H G t ∧
      (∫ x, density F x - density G x ∂D.vol) ≤ 2*t*∫ x, m x ∂D.vol := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin, (hid.mul_const M).eventually_lt_const
    (show 0 * M < 1 by simp)] with t ht ht'
  change 0 < t at ht
  let G := shift F H t
  have hs := sobolev_shift hf hh t
  have he (x : X) (i : Fin j) : G.value i x = (1-t*b x) • F.value i x := by
    simp [G, shift, hv, sub_smul, mul_smul]
  have hp (x : X) : 0 < 1-t*b x := sub_pos.mpr
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM x).2 ht.le) ht')
  refine ⟨G, ⟨hs, ⟨fun x => 1 - t*b x,
    aemeasurable_const.sub (aemeasurable_const.mul hb),
    Eventually.of_forall fun x => ⟨⟨(hp x).le,sub_le_self _ (mul_nonneg ht.le (hM x).1)⟩,
      he x⟩⟩, Eventually.of_forall fun x => ⟨⟨_,(hp x).ne',he x⟩,fun _ _ => rfl⟩⟩, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono ((density_integrable hf).sub (density_integrable hs))
    (hm.const_mul _) fun x => ?_
  change density F x - density G x ≤ 2*t*m x
  rw [scaled_density (he x)]
  have hz : 0 ≤ density F x := (sq_magnitude F x) ▸ sq_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_left (hl x) ht.le,
    mul_nonneg (sq_nonneg (t*b x)) hz]

end Variation

end HubbardRegion
