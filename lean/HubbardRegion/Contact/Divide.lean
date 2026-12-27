-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Quotient
public import HubbardRegion.Contact.Constant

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
def ratio (ν : Space d) (β : ℝ) (G : Field d (Space d) j) (i : Fin j) :=
  (half ν).indicator (normalize ν β (G.value i))

lemma ratio_mem (h : RadialProfile χ ν β G) (hχ : ∀ x ∈ unitBall d, χ x = 1)
    (hβ : 0 < β) (i : Fin j) : MemLp (ratio ν β G i) 2 volume := by
  have ho := (half_open ν).measurableSet
  let : IsFiniteMeasure (volume.restrict (half ν)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Set.inter_subset_left : half ν ⊆ Metric.ball 0 1)).trans_lt
      measure_ball_lt_top⟩
  have hs := (slope_smooth ν β).continuous.measurable.inv
  have hf : MemLp (G.value i) 2 volume := (h.sobolev i).1
  have hm : AEStronglyMeasurable (normalize ν β (G.value i)) volume :=
    hs.aestronglyMeasurable.smul hf.aestronglyMeasurable
  apply (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr
  apply MemLp.of_bound hm.restrict 1
  filter_upwards [ae_restrict_mem ho,ae_restrict_of_ae (h.on_half hχ hβ)] with x hx he
  rw [normalize,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (half_slope hβ hx),
    inv_mul_le_iff₀ (half_slope hβ hx),mul_one]
  exact (Variation.component_le G x i).trans_eq (he hx).1

lemma quotient_axis (h : RadialProfile χ ν β G) (hχ : ∀ x ∈ unitBall d, χ x = 1)
    (hβ : 0 < β) (i : Fin j) {φ : Space d → ℝ} (ht : InteriorTest (half ν) φ)
    (a : Fin d.toNat) :
    (∫ x, fderiv ℝ φ x (axis (d := d) a) • ratio ν β G i x) = 0 := by
  obtain ⟨ψ,hψ,rfl⟩ := divide_test hβ ht
  let v := axis (d := d) a
  have hw : WeakPartial v (G.value i) (G.grad i a) := ((h.sobolev i).2 a).2
  have hi := hw.2.1.integrable_smul_left_of_hasCompactSupport hψ.1.continuous hψ.2.1
  have hj := hw.1.integrable_smul_left_of_hasCompactSupport
    ((hψ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v)))
    (hψ.2.1.fderiv_apply ℝ v)
  have he := hw.2.2 ψ hψ.1 hψ.2.1
  refine Eq.trans (integral_congr_ae (g := fun x => ψ x • G.grad i a x +
    fderiv ℝ ψ x v • G.value i x) ?_) ?_
  · filter_upwards [h.on_half hχ hβ] with x hx
    by_cases hp : x ∈ half ν
    · rw [ratio,Set.indicator_of_mem hp,(hx hp).2 i a]
      exact quotient_identity hψ.1 hβ hp a _
    have hn : x ∉ tsupport ψ := fun hx => hp (hψ.2.2 hx)
    simp [ratio,Set.indicator_of_notMem hp,image_eq_zero_of_notMem_tsupport hn,
      fderiv_of_notMem_tsupport ℝ hn]
  rw [integral_add hi hj,he,neg_add_cancel]

lemma ratio_stationary (h : RadialProfile χ ν β G) (hχ : ∀ x ∈ unitBall d, χ x = 1)
    (hβ : 0 < β) (i : Fin j) : Stationary (half ν) (ratio ν β G i) := by
  intro φ ht v
  let e := EuclideanSpace.basisFun (Fin d.toNat) ℝ
  have hv := (ratio_mem h hχ hβ i).locallyIntegrable (by norm_num)
  have hi (a) := hv.integrable_smul_left_of_hasCompactSupport
    ((ht.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e a)))
    (ht.2.1.fderiv_apply ℝ (e a))
  have he (a) : (∫ x, fderiv ℝ φ x (e a) • ratio ν β G i x) = 0 := by
    simp only [e,EuclideanSpace.basisFun_apply]
    exact quotient_axis h hχ hβ i ht a
  rw [← e.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_smul,mul_smul]
  rw [integral_finsetSum]
  · simp_rw [integral_smul,he,smul_zero,Finset.sum_const_zero]
  · exact fun a _ => (hi a).smul (e.repr v a)

end Contact

end HubbardRegion
