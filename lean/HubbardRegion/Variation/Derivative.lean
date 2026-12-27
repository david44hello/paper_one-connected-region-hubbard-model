-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.First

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

open Closure

def Deforms (D : Geometry d X) (F H G : Field d X j) (t : ℝ) : Prop :=
  SobolevTuple D G ∧ Shrinks D F G ∧
    ∀ᵐ x ∂D.vol, (∃ c : ℝ, c ≠ 0 ∧ ∀ i, G.value i x = c • F.value i x) ∧
      ∀ i a, G.grad i a x = F.grad i a x - t • H.grad i a x

lemma Deforms.same_phase {H : Field d X j} {t : ℝ} (h : Deforms D F H G t) :
    phase G =ᵐ[D.vol] phase F := by
  filter_upwards [h.2.1.phase_le,h.2.2] with x hx hz
  obtain ⟨c,hc,hv⟩ := hz.1
  refine propext ⟨hx,fun hp => ?_⟩
  by_contra hn
  have hm (i : Fin j) : F.value i x = 0 :=
    (smul_eq_zero.mp ((hv i).symm.trans (zero_off_phase G hn i))).resolve_left hc
  simp [phase, density, hm] at hp

lemma kinetic_expansion {H : Field d X j} {t : ℝ} (hf : SobolevTuple D F)
    (hh : SobolevTuple D H) (h : Deforms D F H G t) :
    kinetic D G = kinetic D F - 2*t*(∫ x in phase F, mixedK F H x ∂D.vol) +
      t^2 * ∫ x in phase F, fixedK F H x ∂D.vol := by
  have he : kineticDensity G =ᵐ[D.vol]
      fun x => kineticDensity F x - 2*t*mixedK F H x + t^2*fixedK F H x := by
    filter_upwards [h.2.2] with x hx
    obtain ⟨c,hc,hv⟩ := hx.1
    exact perturbed hc hv hx.2
  have hk := integrable_cost hf
  have hm := (mixedK_integrable hf hh).const_mul (2*t)
  have ha := (fixedK_integrable hf hh).const_mul (t^2)
  unfold kinetic
  rw [Measure.restrict_congr_set h.same_phase, integral_congr_ae (ae_restrict_of_ae he)]
  have hsub : Integrable (fun x => kineticDensity F x - 2*t*mixedK F H x) D.vol := hk.sub hm
  rw [integral_add hsub.integrableOn ha.integrableOn, integral_sub hk.integrableOn hm.integrableOn,
    integral_const_mul, integral_const_mul]

/-- Infinitesimal comparison for a common scalar contraction, using
the one-sided loss bound on the perturbed Gram matrix. -/
theorem first_variation [NeZero j] {H : Field d X j} {Λ m : ℝ}
    (hf : MinimalInside D F Λ) (hh : SobolevTuple D H)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ G, Deforms D F H G t ∧
      (∫ x, density F x - density G x ∂D.vol) ≤ 2*t*m) :
    (∫ x in phase F, mixedK F H x ∂D.vol) ≤ Λ * m := by
  let q := ∫ x in phase F, fixedK F H x ∂D.vol
  let p := ∫ x in phase F, mixedK F H x ∂D.vol
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 2*t*m < 1/2 :=
    ((hid.const_mul 2).mul_const m).eventually_lt_const (by norm_num)
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * p ≤ 2 * Λ * m + t * q := by
    filter_upwards [h,hsmall,self_mem_nhdsWithin] with t ht htm ht0
    obtain ⟨G,hg,hm⟩ := ht
    have hle := (sharp_variation hf hg.1 hg.2.1 hm htm.le).1
    rw [kinetic_expansion hf.1.1.1 hh hg] at hle
    apply (mul_le_mul_iff_right₀ (show 0 < t from ht0)).mp
    unfold p q
    linarith only [hle]
  have hle := ge_of_tendsto ((hid.mul_const q).const_add (2*Λ*m)) hb
  change p ≤ _
  linarith only [hle]

end Variation

end HubbardRegion
