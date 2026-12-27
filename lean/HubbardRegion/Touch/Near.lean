-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Ridge

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

lemma strong_part [TopologicalSpace X] [AddCommGroup X]
    (hd : Atlas D R) (hR : 0 < R) (h : Additive D)
    (hv : Nearest D A B v) (hp : D.cover p ∈ A)
    (hf : SobolevTuple D F) (he : phase F =ᵐ[D.vol] A ∪ B)
    {H : Field d (Space d) j} (hs : Tendsto s atTop (𝓝[>] 0))
    (hl : strongH1Ball (fun n => blowUp D F p (s n)) H) :
    strongH1Ball (fun n => blowUp D (part F A) p (s n)) H := by
  have hz := pull_ae hd hR (zero_outside hd hf he)
  have hh : ∀ᶠ n in atTop, ∀ᵐ x ∂ballVol d,
      Matches (blowUp D (part F A) p (s n)) (blowUp D F p (s n)) x x := by
    filter_upwards [hs.eventually self_mem_nhdsWithin,
      (tendsto_nhdsWithin_iff.mp hs).1.eventually_lt_const hv.1] with n hn hsmall
    change 0 < s n at hn
    have hsm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) hn.ne'
    have ha := (measurePreserving_add_left (volume : Measure (Space d)) p).quasiMeasurePreserving
    filter_upwards [ae_restrict_mem (show MeasurableSet (unitBall d) from Metric.isOpen_ball.measurableSet),
      ae_restrict_of_ae (hsm.ae (ha.ae hz))] with x hx hx'
    have hb : D.cover (p+s n • x) ∉ B := by
      intro hy
      have he' := hv.separates h hp hy
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hn] at he'
      rw [unitBall,Metric.mem_ball,dist_zero_right] at hx
      exact (mul_lt_of_lt_one_right hn hx).not_ge (hsmall.le.trans he')
    by_cases hm : D.cover (p+s n • x) ∈ A
    · simp [Matches,blowUp,part,hm]
    have hw := hx' (show D.cover (p+s n • x) ∉ A ∪ B by simp [hm,hb])
    simp [Matches,blowUp,part,hm,hw.1,hw.2]
  intro i
  constructor
  · refine (hl i).1.congr' ?_
    filter_upwards [hh] with n hn
    apply eLpNorm_congr_ae
    filter_upwards [hn] with x hx
    simp only [Pi.sub_apply,hx.1]
  intro a
  refine ((hl i).2 a).congr' ?_
  filter_upwards [hh] with n hn
  apply eLpNorm_congr_ae
  filter_upwards [hn] with x hx
  simp only [Pi.sub_apply,hx.2]

lemma blow_assemble [AddCommGroup X] (h : Additive D) (F : Field d X j)
    (A B : Set X) (p v : Space d) (r : ℝ) (V : Rotation) :
    blowUp D (assemble F A B (D.cover v) V) p r =
    plus (blowUp D (part F A) p r) (transform (spin V) (blowUp D (part F B) (p+v) r)) := by
  have he (x : Space d) : D.cover (p + r • x) + D.cover v = D.cover (p+v+r • x) := by
    rw [← h,add_right_comm]
  unfold blowUp assemble plus transform moved
  congr 1
  · funext i x
    simp only [Function.comp_apply,smul_add,he,real_map]
  · funext i a x
    simp [he]

lemma paired_sequence (ha : AtContact D F p ν) (hb : AtContact D F (p+v) (-ν)) :
    ∃ (s : ℕ → ℝ) (β γ : ℝ) (g h : EuclideanSpace ℂ (Fin j)) (χ η : Spinor),
      Tendsto s atTop (𝓝[>] 0) ∧ 0 < β ∧ 0 < γ ∧ ‖g‖ = 1 ∧ ‖h‖ = 1 ∧ ‖χ‖ = 1 ∧ ‖η‖ = 1 ∧
      strongH1Ball (fun n => blowUp D F p (s n)) (ray ν (vector β g χ)) ∧
      strongH1Ball (fun n => blowUp D F (p+v) (s n)) (ray (-ν) (vector γ h η)) := by
  obtain ⟨β,hβ,H⟩ := ha
  obtain ⟨γ,hγ,H'⟩ := hb
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => show 0 < r n by
      unfold r; positivity⟩
  obtain ⟨k,g,χ,hk,hg,hχ,h₁,_⟩ := H r hr
  obtain ⟨m,h,η,hm,hh,hη,h₂,_⟩ := H' (r ∘ k) (hr.comp hk.tendsto_atTop)
  rw [profile_ray] at h₁ h₂
  refine ⟨r ∘ k ∘ m,β,γ,g,h,χ,η,hr.comp (hk.comp hm).tendsto_atTop,hβ,hγ,hg,hh,hχ,hη,?_,h₂⟩
  exact fun i => ⟨(h₁ i).1.comp hm.tendsto_atTop,fun a => ((h₁ i).2 a).comp hm.tendsto_atTop⟩

end Touch

end HubbardRegion
