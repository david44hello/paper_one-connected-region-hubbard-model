-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Gap

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation Growth HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F G H : Field d (Space d) j}
  {y : Space d} {r s t g L K δ : ℝ}

def coverConstant (d : Dim) (N : ℕ) :=
  ∀ (ν : Measure (Space d)) [IsFiniteMeasure ν] (x : Space d) (r a δ : ℝ), 0 < r → 0 < a →
    (∀ z, a*ν.real (Metric.ball z r) < δ) →
    a*ν.real (Metric.ball x (4*r)) ≤ N*δ

lemma cover_exists (d : Dim) : ∃ N, coverConstant d N := by
  classical
  obtain ⟨S,_,hs,h⟩ := (isCompact_closedBall (0 : Space d) 4).finite_cover_balls
    (by norm_num : (0:ℝ)<1)
  refine ⟨hs.toFinset.card,?_⟩
  intro ν _ x r a δ hr ha hb
  let b (z : Space d) := Metric.ball (x+r • z) r
  have hsub : Metric.ball x (4*r) ⊆ ⋃ z ∈ hs.toFinset, b z := by
    intro y hy
    let v := r⁻¹ • (y-x)
    have hv : v ∈ Metric.closedBall (0 : Space d) 4 := by
      rw [Metric.mem_closedBall,dist_zero_right,show v = r⁻¹ • (y-x) from rfl,norm_smul,
        norm_inv,Real.norm_eq_abs,abs_of_pos hr,inv_mul_le_iff₀ hr,← dist_eq_norm]
      linarith [Metric.mem_ball.mp hy]
    obtain ⟨z,hz,hd⟩ := Set.mem_iUnion₂.mp (h hv)
    refine Set.mem_iUnion₂.mpr ⟨z,hs.mem_toFinset.mpr hz,Metric.mem_ball.mpr ?_⟩
    have he : y - (x+r • z) = r • (v-z) := by
      unfold v
      rw [smul_sub,smul_inv_smul₀ hr.ne']
      abel
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos hr,← dist_eq_norm]
    exact mul_lt_of_lt_one_right hr (Metric.mem_ball.mp hd)
  refine le_trans (mul_le_mul_of_nonneg_left ((measureReal_mono hsub (measure_ne_top ν _)).trans
    (measureReal_biUnion_finset_le _ _)) ha.le) ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun z _ => (hb (x+r • z)).le)).trans_eq (by
    rw [Finset.sum_const,nsmul_eq_mul])

lemma ball_full (ν : Measure (Space d)) [IsFiniteMeasure ν] (a : ℝ) :
    Tendsto (fun n : ℕ => a * ν.real (Metric.ball 0 (n:ℝ))) atTop (𝓝 (a * ν.real Set.univ)) := by
  have hm : Monotone (fun n : ℕ => Metric.ball (0 : Space d) (n:ℝ)) :=
    fun _ _ h => Metric.ball_subset_ball (Nat.cast_le.mpr h)
  have hh := tendsto_measure_iUnion_atTop (μ := ν) hm
  rw [Metric.iUnion_ball_nat] at hh
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp hh).const_mul _


lemma one_center {N : ℕ} (hN : coverConstant d N) (ν : Measure (Space d))
    [IsFiniteMeasure ν] {a : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 0 < δ)
    (ht : ((N:ℝ)+2)*δ ≤ a*ν.real Set.univ)
    (halt : ∀ s ≥ r, ∀ y, a*ν.real (Metric.ball y (s/2)) < δ ∨
      a * (ν.real Set.univ - ν.real (Metric.ball y s)) < δ) :
    ∃ y, δ ≤ a*ν.real (Metric.ball y r) := by
  by_contra! hn
  have hi (n : ℕ) : ∀ y, a*ν.real (Metric.ball y ((2:ℝ)^n*r)) < δ := by
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      intro y
      have hp : r ≤ (2:ℝ)^n*r := le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
      have hl := hN ν y _ _ _ (hr.trans_le hp) ha ih
      rcases halt (4*(2^n*r)) (by linarith) y with h|h
      · rwa [show (2:ℝ)^(n+1)*r = 4*(2^n*r)/2 by rw [pow_succ]; ring]
      linarith only [ht,hl,h,hd]
  have hx : a*ν.real Set.univ ≤ δ := by
    apply le_of_tendsto (ball_full ν a)
    refine Eventually.of_forall fun n => ?_
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((n:ℝ)/r) (by norm_num : (1:ℝ)<2)
    exact le_trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (Metric.ball_subset_ball ((div_lt_iff₀ hr).mp hk).le) (measure_ne_top ν _)) ha.le) (hi k 0).le
  linarith only [ht,hx,hd,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hd.le]

end Size

end HubbardRegion
