-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Near

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation Growth HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F G H : Field d (Space d) j}
  {y : Space d} {r s t g L K δ : ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c C M : ℝ}

def tailMass (F : Field d (Space d) j) (r : ℝ) :=
  ∫ x in (Metric.ball (0 : Space d) r)ᶜ, density F x

lemma outside_kinetic (hf : Competitor (whole d) F) (B : diskCut y r K) :
    kinetic (whole d) (B.rest F) ≤ energy (whole d) F + slopeCost d K*j := by
  have h := B.kinetic_le (whole_atlas d) hf.1
  rw [Fin.sum_univ_one,Fin.sum_univ_one] at h
  have hp : 0 ≤ kinetic (whole d) (B.piece F 0) := integral_nonneg (kineticDensity_nonneg _)
  have hw := disk_error B hf
  have hm : 0 ≤ localMass F y r := integral_nonneg (density_nonneg _)
  have hk := mul_le_mul_of_nonneg_left
    ((sub_le_self _ hm).trans (localMass_le hf y (r+1))) (slope_nonneg d K)
  have hv := mul_nonneg (exchangeDensity_pos d).le
    (ENNReal.toReal_nonneg (a := (whole d).vol (phase F)))
  unfold energy
  exact (le_add_of_nonneg_right hp).trans (h.trans (add_le_add
    (le_add_of_nonneg_right hv) (hw.trans hk)))

lemma outside_pressure [NeZero j] (hb : Bounds d c C) (hf : Competitor (whole d) F)
    (B : diskCut (0 : Space d) r K) {μ : ℝ} (hm : 0 < μ) :
    μ * tailMass F (r+1) ≤ energy (whole d) F + slopeCost d K*j +
      pressureCost d μ * volume.real (phase F \ Metric.ball 0 r) := by
  have ha := whole_atlas d
  have hr := B.rest_h1 ha hf.1.1
  have hs := B.shrinks ha F
  have hg := gram_difference hf.1.1 hr hs
  rw [hf.1.2.1] at hg
  have hsub : phase (B.rest F) ⊆ phase F \ Metric.ball 0 r := by
    intro x hx
    refine ⟨Contact.weighted_subset _ _ _ hx,fun hh => ?_⟩
    rw [← Slab.whole_ball] at hh
    have hi := B.at_piece (i := 0) (Bundle.local_mono _ _ hh)
    have hz := hi.1
    rw [(B.pair 0).right.inner _ hh,sub_self] at hz
    simp [phase,Bundle.rest,weighted,hz,density] at hx
  have hv : volume (phase F \ Metric.ball 0 r) ≠ ⊤ :=
    measure_ne_top_of_subset Set.sdiff_subset hf.2.1
  have hl := pressure hb hr (hs.rank hf.1.2.2) (measure_ne_top_of_subset hsub hv) hg hm
  rw [trace_gram hr] at hl
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le)
    (hl.trans (add_le_add (outside_kinetic hf B) (mul_le_mul_of_nonneg_left
      (measureReal_mono hsub hv) (pressure_pos d hm).le)))
  refine le_trans ?_ (setIntegral_le_integral (density_integrable hr)
    (s := (Metric.ball (0 : Space d) (r+1))ᶜ) (Eventually.of_forall (density_nonneg _)))
  change (∫ x in (Metric.ball (0 : Space d) (r+1))ᶜ, density F x) ≤
    ∫ x in (Metric.ball (0 : Space d) (r+1))ᶜ, density (B.rest F) x
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
  have hz := B.outside (x := x) (fun i => by rw [Slab.whole_ball]; exact hx)
  simp [Bundle.rest,density,weighted,hz.1]

end Size

end HubbardRegion
