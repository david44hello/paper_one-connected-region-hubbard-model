-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Bipart

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation Growth HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F G H : Field d (Space d) j}
  {y : Space d} {r s t g L K δ : ℝ}

lemma ball_gap [NeZero j] (h : ShellCut d L) (hf : Competitor (whole d) F)
    (hh : DivisionGap d j g) (hz : δ ≤ g) (hr : 0 ≤ r)
    (hi : δ ≤ exchangeDensity d.toNat * localPhase F y r)
    (ho : δ ≤ exchangeDensity d.toNat * volume.real (phase F \ Metric.ball y (r+1))) :
    cost (whole d) j + δ ≤ energy (whole d) F +
      slopeCost d (Real.pi/2*L)*(localMass F y (r+1) - localMass F y r) +
      exchangeDensity d.toNat * (localPhase F y (r+1) - localPhase F y r) := by

  obtain ⟨B⟩ := disk_cut h y hr
  have hA := whole_atlas d
  have ha := exchangeDensity_pos d
  have hP := B.piece_h1 hA hf.1.1 0
  have hQ := B.rest_h1 hA hf.1.1
  have hP' := ((B.pair 0).left.shrinks hA F).rank hf.1.2.2
  have hQ' := (B.shrinks hA F).rank hf.1.2.2
  have hfin := measure_ne_top_of_subset (Contact.weighted_subset F (B.inner 0) (B.di 0)) hf.2.1
  have hfin' := measure_ne_top_of_subset (Contact.weighted_subset F B.weight B.diff) hf.2.1
  obtain ⟨hv,hv'⟩ := B.piece_volume hA hf 0
  have hdiv := division hh hz hP hQ hP' hQ' hfin hfin' (gram_cut B hf.1)
    (hi.trans (mul_le_mul_of_nonneg_left hv ha.le))
    (ho.trans (mul_le_mul_of_nonneg_left (far_volume B hf) ha.le))
  have hk := B.kinetic_le hA hf.1
  have hs := B.residual_volume hA hf
  rw [Fin.sum_univ_one,Fin.sum_univ_one] at hk
  rw [Fin.sum_univ_one] at hs
  have hw := disk_error B hf
  unfold energy at hdiv ⊢
  dsimp only [localPhase,measureReal_def,whole] at hdiv hk hw hs hv' ⊢
  linarith only [hdiv,hk,hw,mul_le_mul_of_nonneg_left hs ha.le,mul_le_mul_of_nonneg_left hv' ha.le]

lemma localPhase_mono (hf : Competitor (whole d) F) (y : Space d) :
    Monotone (localPhase F y) := fun _ _ h => mass_le hf _ h

lemma localMass_mono (hf : Competitor (whole d) F) (y : Space d) :
    Monotone (localMass F y) := fun _ _ h =>
  setIntegral_mono_set (density_integrable hf.1.1).integrableOn
    (Eventually.of_forall (density_nonneg _))
    (Eventually.of_forall fun _ hx => Metric.ball_subset_ball h hx)

lemma localMass_le (hf : Competitor (whole d) F) (y : Space d) (s : ℝ) :
    localMass F y s ≤ (j:ℝ) := by
  refine (setIntegral_le_integral (show Integrable (density F) volume from density_integrable hf.1.1)
    (Eventually.of_forall (density_nonneg F))).trans_eq ?_
  simpa only [sq_magnitude,whole] using magnitude_mass hf.1

lemma localPhase_le (hf : Competitor (whole d) F) (y : Space d) (s : ℝ) :
    exchangeDensity d.toNat * localPhase F y s ≤ energy (whole d) F := by
  refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg (kineticDensity_nonneg F)))
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hf.2.1 (measure_mono Set.inter_subset_left)) (exchangeDensity_pos _).le


def shellMeasure (F : Field d (Space d) j) (K : ℝ) (y : Space d) (t : ℝ) :=
  slopeCost d K * localMass F y t + exchangeDensity d.toNat * localPhase F y t

lemma slope_nonneg (d : Dim) (K : ℝ) : 0 ≤ slopeCost d K := by unfold slopeCost; positivity

lemma phase_outside (hf : Competitor (whole d) F) (y : Space d) (s : ℝ) :
    volume.real (phase F \ Metric.ball y s) + localPhase F y s = volume.real (phase F) := by
  rw [localPhase,phaseVolume,Slab.whole_ball]
  exact measureReal_sdiff_add_inter Metric.isOpen_ball.measurableSet hf.2.1

lemma alternative [NeZero j] (h : ShellCut d L) (hf : Competitor (whole d) F)
    (hh : DivisionGap d j g) (hz : δ ≤ g) (hr : 4 ≤ r) (hd : 0 < δ)
    (he : energy (whole d) F < cost (whole d) j + δ/2)
    (hs : slopeCost d (Real.pi/2*L) * j + energy (whole d) F ≤ r/4 * (δ/2)) (y : Space d) :
    exchangeDensity d.toNat * localPhase F y (r/2) < δ ∨
      exchangeDensity d.toNat * volume.real (phase F \ Metric.ball y r) < δ := by
  let K := Real.pi/2*L
  have ha := exchangeDensity_pos d
  have h₀ (t) : 0 ≤ shellMeasure F K y t :=
    add_nonneg (mul_nonneg (slope_nonneg _ _) (integral_nonneg (density_nonneg _)))
      (mul_nonneg ha.le ENNReal.toReal_nonneg)
  obtain ⟨t,ht,htr,hm⟩ := shell_sum hr _ h₀ (fun t _ => add_le_add
    (mul_le_mul_of_nonneg_left (localMass_le hf y t) (slope_nonneg d K)) (localPhase_le hf y t))
  have hsmall := le_of_mul_le_mul_left (hm.trans hs) (by linarith : 0 < r/4)
  by_contra! hn
  have h₁ := hn.1.trans (mul_le_mul_of_nonneg_left (localPhase_mono hf _ ht) ha.le)
  have h₂ := hn.2.trans (mul_le_mul_of_nonneg_left (measureReal_mono
    (Set.sdiff_subset_sdiff_right (Metric.ball_subset_ball htr))
    (measure_ne_top_of_subset Set.sdiff_subset hf.2.1)) ha.le)
  have hbad := ball_gap h hf hh hz (by linarith) h₁ h₂
  unfold shellMeasure K at hsmall
  linarith only [hsmall,hbad,he]

end Size

end HubbardRegion
