-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Inequality

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
open Contact
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

open Boundary
variable {w : Space d → ℝ}

lemma canonical_max (ho : IsOpen U) (h : WeakLower U v dv C)
    (hw : Canonical U (U.indicator v) w) (he : v =ᵐ[volume.restrict U] w)
    (hq : ContDiff ℝ ∞ q) (hz : z ∈ U) (hm : IsLocalMax (w - q) z) :
    -C ≤ Boundary.lap q z := by
  by_contra! hn
  have h₁ : Tendsto (fun t : ℝ => Boundary.lap q z - (-t)*(2*d.toNat)) (𝓝[>] 0)
      (𝓝 (Boundary.lap q z)) := by
    have hc : Continuous (fun t : ℝ => Boundary.lap q z - (-t)*(2*d.toNat)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,ht,hlt⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h₁.eventually_lt_const hn)).exists
  let p := q - (-t) • sqDist (-z)
  have hp : ContDiff ℝ ∞ p := hq.sub (smooth_scale (sqDist_smooth _) _)
  have hl : Boundary.lap p z < -C := by
    rw [show p = q - (-t) • sqDist (-z) from rfl,lap_sub hq (smooth_scale (sqDist_smooth _) _),
      lap_scale (sqDist_smooth _),lap_sqDist]
    exact hlt
  have hnear : ∀ᶠ x in 𝓝 z, x ∈ U ∧ Boundary.lap p x < -C ∧ (w - q) x ≤ (w - q) z :=
    (ho.eventually_mem hz).and ((((lap_cont hp).tendsto z).eventually_lt_const hl).and hm)
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  have hs (x) (hx : x ∈ Metric.closedBall z r) :
      x ∈ U ∧ Boundary.lap p x < -C ∧ (w - q) x ≤ (w - q) z := hb hx
  obtain ⟨hi,ha⟩ := canonical_mean ho h hw he hp hr (fun x hx => (hs x hx).1)
    (fun x hx => (hs x hx).2.1.le)
  have hx := measure_setAverage_le_pos (Metric.measure_ball_pos volume z hr).ne'
    measure_ball_lt_top.ne hi
  have hz' : (volume : Measure (Space d)) {z} = 0 := by
    let a : Fin d.toNat := ⟨0,by cases d <;> decide⟩
    refine measure_mono_null (Set.singleton_subset_iff.mpr ?_)
      (Measure.addHaar_sphere_of_ne_zero volume (z + axis a) one_ne_zero)
    rw [Metric.mem_sphere,dist_comm,dist_eq_norm,add_sub_cancel_left]
    simp [axis]
  rw [← measure_sdiff_null hz'] at hx
  obtain ⟨x,⟨hx,hx'⟩,hne⟩ := nonempty_of_measure_ne_zero hx.ne'
  have hxz : x ≠ z := hne
  have hn' := mul_pos ht (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)) 2)
  have he' := ha.trans hx'
  have hm' := (hs x (Metric.ball_subset_closedBall hx)).2.2
  simp only [Pi.sub_apply,p,Pi.smul_apply,smul_eq_mul,sqDist,add_neg_cancel,
    norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,← sub_eq_add_neg] at he' hm'
  linarith only [he',hm',hn']

theorem weak_submean (d : Dim) : WeakSubmean d := by
  intro U ho v dv C M hc hv hM
  obtain ⟨w,he,hw,hc'⟩ := rep_exists ho hv hc (hM.mono fun _ hx => hx.1)
  exact ⟨w,Radial.unitVol d,he,Radial.unitVol_pos d,hw,canonical_bound ho hv hM hc',
    fun _ => canonical_zero hc' he,fun _ hq _ hz => canonical_max ho hv hc' he hq hz,
    fun _ hq _ _ hr hb hd => canonical_integral ho hv hc' he hq hr hb fun x hx => (hd x hx).2⟩

end Mean

end HubbardRegion
