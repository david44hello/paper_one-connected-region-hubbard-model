-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Fibre
public import HubbardRegion.Smooth.Homogeneous
public import HubbardRegion.Variation.Radial

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

lemma moment_smooth : ContDiff ℝ ∞ (moment (j := j)) := by
  unfold moment
  exact ContDiff.sum (fun i _ => bloch_smooth.comp (contDiff_apply ℝ _ i))

lemma mass_smooth : ContDiff ℝ ∞ (mass (j := j)) := by
  unfold mass
  exact ContDiff.sum (fun i _ => (contDiff_apply ℝ _ i).norm_sq ℂ)

lemma score_smooth {p : Cone j} (hp : p ≠ 0) : ContDiffAt ℝ ∞ score p := by
  have hm : ContDiff ℝ ∞ (fun q : Cone j => ‖moment q.2‖^2) :=
    (moment_smooth.comp contDiff_snd).norm_sq ℝ
  have hr : ContDiff ℝ ∞ (radiusSq (j := j)) :=
    (contDiff_fst.pow 2).add (mass_smooth.comp contDiff_snd)
  exact hm.contDiffAt.div (hr.pow 2).contDiffAt (pow_ne_zero _ (radius_pos hp).ne')

lemma polar_smooth {v : Fibre j} (hv : moment v ≠ 0) : ContDiffAt ℝ ∞ polar v :=
  ((moment_smooth.contDiffAt.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul
    moment_smooth.contDiffAt

lemma retract_off {p : Cone j} (h : score p ≤ 1/2) : retract p = 0 := by
  have he : weight p = 0 :=
    Real.smoothTransition.zero_of_nonpos (show 4*score p - 2 ≤ 0 by linarith)
  ext
  simp [retract,he]

lemma retract_smooth {p : Cone j} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ retract p := by
  have hs := score_smooth hp
  by_cases hg : 1/4 < score p
  · have hw : ContDiffAt ℝ ∞ weight p :=
      Real.smoothTransition.contDiff.contDiffAt.comp p
        ((contDiffAt_const.mul hs).sub contDiffAt_const)
    have hd : ContDiffAt ℝ ∞ (fun q : Cone j => polar q.2) p :=
      (polar_smooth (moment_ne hg)).comp p contDiffAt_snd
    apply contDiffAt_pi.mpr
    intro i
    have hi : ContDiffAt ℝ ∞ (fun q : Cone j => q.2 i) p :=
      ((contDiff_apply ℝ (fun _ : Fin j => Spinor) i).comp contDiff_snd).contDiffAt
    have hm : ContDiffAt ℝ ∞ (fun q : Cone j => (polar q.2, q.2 i)) p := hd.prodMk hi
    have hn := proj_smooth.contDiffAt.comp p hm
    have hw' := hw.smul hn
    exact hw'
  · apply (contDiffAt_const (c := (0 : Fibre j))).congr_of_eventuallyEq
    filter_upwards [hs.continuousAt.eventually
      (gt_mem_nhds (show score p < 1/2 by linarith))] with q hq
    exact retract_off (le_of_lt hq)

theorem retract_bound (j : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : Cone j, p ≠ 0 → ‖fderiv ℝ retract p‖ ≤ M :=
  bounded_derivative (fun p _ ht => retract_scale p ht) (fun _ hp =>
    (retract_smooth hp).contDiffWithinAt)

omit [MeasurableSpace X] in
lemma retract_line {x : X} (hx : x ∈ phase F) (hr : ∃ w, LineAt F x w) :
    let v := fun i => F.value i x
    moment v ≠ 0 ∧ retract (0,v) = v ∧ pauliProject (polar v) = project F x := by
  let v := fun i => F.value i x
  obtain ⟨w,hw⟩ := hr
  obtain ⟨w,hunit,hline⟩ := line_unit hx hw
  have hm : 0 < mass v := hx
  have he : moment v = mass v • bloch w := moment_line hunit hline
  have hn : ‖moment v‖ = mass v := by
    rw [he,norm_smul,bloch_norm w hunit,Real.norm_eq_abs,abs_of_pos hm,mul_one]
  have hpol : polar v = bloch w := by
    rw [polar,hn,he,inv_smul_smul₀ hm.ne']
  have hp : pauliProject (polar v) = project F x := by
    funext z
    rw [hpol,bloch_project w hunit,projected_unit hx hunit hline]
  have hs : score (0,v) = 1 := by
    simp only [score,radiusSq,hn,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
    exact div_self (pow_ne_zero 2 hm.ne')
  have hwt : weight (0,v) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [hs]; norm_num)
  refine ⟨norm_ne_zero_iff.mp (hn.trans_ne hm.ne'),?_,hp⟩
  funext i
  change weight (0,v) • pauliProject (polar v) (F.value i x) = F.value i x
  rw [hwt,one_smul,hp,Variation.fixes hx ⟨_,hline⟩]

end Smooth

end HubbardRegion
