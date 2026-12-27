-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Maximum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Growth
open Ortho Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {x : X}

lemma ball_inclusion {x y : Space d} {r : ℝ} (h : y ∈ Metric.ball x r) :
    localBall D y r ⊆ localBall D x (2*r) := by
  apply Set.image_mono
  intro z hz
  rw [Metric.mem_ball] at h hz ⊢
  linarith [dist_triangle z y x]

lemma small_on_ball {u : X → ℝ} (he : u =ᵐ[D.vol] magnitude F)
    {S : Set X} (hs : MeasurableSet S) {m : ℝ} (hu : ∀ x ∈ S, u x ≤ m) :
    ∀ᵐ x ∂D.vol.restrict S, magnitude F x ≤ m := by
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem hs] with x hx hx'
  exact hx ▸ hu x hx'

variable [TopologicalSpace X] [OpensMeasurableSpace X]
  {U : Set (Space d)} {u : X → ℝ} {c R : ℝ}

omit [OpensMeasurableSpace X] in
lemma reduce_radius (hd : Density.Domain D U)
    (hf : SobolevTuple D F) (he : u =ᵐ[D.vol] magnitude F)
    {C r : ℝ} (hC : 0 < C) (hc : 0 < c) (hr : 0 < r)
    {p : Space d} (hm : ∀ᵐ x ∂D.vol.restrict (localBall D p r), magnitude F x ≤ c*r)
    (hp : C / (r/4)^d.toNat * D.vol.real (localBall D p (r/2) ∩ phase F) ≤ 1/4)
    (hmean : ∀ y, u (D.cover y) ≤ C / (r/4)^d.toNat *
      ∫ x in localBall D y (r/4), u x ∂D.vol) :
    ∀ x ∈ localBall D p (r/4), u x ≤ c*(r/4) := by
  rintro _ ⟨y,hy,rfl⟩
  have hsub : localBall D y (r/4) ⊆ localBall D p (r/2) := by
    rw [show r/2 = 2*(r/4) by ring]
    exact ball_inclusion hy
  have hsub' : localBall D y (r/4) ⊆ localBall D p r := hsub.trans
    (Set.image_mono (Metric.ball_subset_ball (by linarith)))
  have hu : ∀ᵐ x ∂D.vol.restrict (localBall D y (r/4)), u x ≤ c*r := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae_restrict_of_subset hsub' hm]
      with x hx hx'
    exact hx.trans_le hx'
  have hi := Density.integral_upper hf he (hd.locallyFinite y (r/4)) hu
  have hvol := measureReal_mono (μ := D.vol)
    (Set.inter_subset_inter hsub (Set.Subset.rfl : phase F ⊆ phase F))
    ((measure_mono Set.inter_subset_left).trans_lt (hd.locallyFinite _ _)).ne
  refine (hmean y).trans ((mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_right hvol (mul_pos hc hr).le)) (by positivity)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hp (mul_pos hc hr).le]

lemma iterate (hd : Density.Domain D U) (he : u =ᵐ[D.vol] magnitude F)
    (hu : ∀ x, 0 ≤ u x)
    (hstep : ∀ (p : Space d) (r : ℝ), 0 < r → r ≤ R →
      (∀ᵐ x ∂D.vol.restrict (localBall D p r), magnitude F x ≤ c*r) →
      ∀ x ∈ localBall D p (r/4), u x ≤ c*(r/4))
    (p : Space d) (r : ℝ) (hr : 0 < r) (hr' : r ≤ R)
    (hm : ∀ᵐ x ∂D.vol.restrict (localBall D p r), magnitude F x ≤ c/2*r) :
    ∀ᵐ x ∂D.vol.restrict (localBall D p (r/2)), magnitude F x = 0 := by
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (hd.measurable _ _)] with x hx hm'
  rw [← hx]
  obtain ⟨y,hy,rfl⟩ := hm'
  let s := fun n : ℕ => (r/2) * (1/4:ℝ)^n
  have hs (n) : 0 < s n := by unfold s; positivity
  have hs' (n) : s n ≤ R :=
    (mul_le_of_le_one_right (half_pos hr).le (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (by linarith)
  have hsuc (n : ℕ) : s (n+1) = s n / 4 := by unfold s; rw [pow_succ]; ring
  have hsmall (n) : ∀ᵐ x ∂D.vol.restrict (localBall D y (s n)), magnitude F x ≤ c*s n := by
    induction n with
    | zero =>
      have hi : localBall D y (r/2) ⊆ localBall D p r := by
        simpa only [mul_div_cancel₀ r (by norm_num : (2:ℝ) ≠ 0)] using ball_inclusion (D := D) hy
      simpa only [s,pow_zero,mul_one,show c/2*r = c*(r/2) by ring] using
        ae_restrict_of_ae_restrict_of_subset hi hm
    | succ n ih =>
      rw [hsuc]
      exact small_on_ball he (hd.measurable _ _) (hstep y _ (hs n) (hs' n) ih)
  have hle (n : ℕ) : u (D.cover y) ≤ c * (s n / 4) :=
    hstep y _ (hs n) (hs' n) (hsmall n) _ (Set.mem_image_of_mem _ (Metric.mem_ball_self
      (div_pos (hs n) (by norm_num))))
  have ht : Tendsto (fun n => c * (s n / 4)) atTop (𝓝 0) := by
    simpa only [s,mul_zero,zero_div] using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)).const_mul (r/2)).div_const 4).const_mul c
  exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall hle)) (hu _)

end Growth

end HubbardRegion
