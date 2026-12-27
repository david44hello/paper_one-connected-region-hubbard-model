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

def rise (x : Space d) := (1:ℝ)/16 - ‖x‖ ^ 2
def bump (x : Space d) := expNegInvGlue (rise x)
def weight (x : Space d) := 2 * ((rise x)⁻¹ ^ 2 * bump x)

lemma bump_test (d : Dim) : InteriorTest (Metric.ball (0 : Space d) (1/2)) bump := by
  have hs : tsupport (bump (d := d)) ⊆ Metric.closedBall 0 (1/4) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hn
    exact hx (expNegInvGlue.zero_of_nonpos (by unfold rise; nlinarith))
  exact ⟨expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Metric.closedBall_subset_ball (by norm_num))⟩

lemma weight_nonneg (x : Space d) : 0 ≤ weight x :=
  mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))

lemma weight_pos {x : Space d} (hx : ‖x‖ < 1/4) : 0 < weight x := by
  have hr : 0 < rise x := by unfold rise; nlinarith [norm_nonneg x]
  exact mul_pos (by norm_num) (mul_pos (by positivity) (expNegInvGlue.pos_of_pos hr))

lemma partial_bump (x : Space d) (a : Fin d.toNat) :
    partialχ bump a x = -(weight x * x a) := by
  have he : HasDerivAt expNegInvGlue ((rise x)⁻¹ ^ 2 * bump x) (rise x) := by
    simpa [bump] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (rise x)
  have hr := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub ((1:ℝ)/16))
  have hh := he.comp_hasFDerivAt x hr
  change HasFDerivAt bump _ x at hh
  rw [partialχ,hh.fderiv]
  simp [weight,axis,EuclideanSpace.inner_single_right]
  ring

lemma axis_sum (x ν : Space d) : (∑ a, ν a * x a) = ⟪x,ν⟫_ℝ := by
  simp [PiLp.inner_apply]

def spike (i : Fin j) (y : Spinor) (b : X → ℝ) (db : Fin d.toNat → X → ℝ) :
    Field d X j where
  value k x := if k = i then b x • y else 0
  grad k a x := if k = i then db a x • y else 0

def testField (d : Dim) (i : Fin j) (y : Spinor) : Field d (Space d) j :=
  spike i y bump (partialχ bump)

def pairingGrad (F G : Field d X j) (x : X) := ∑ k, ∑ a, ⟪F.grad k a x,G.grad k a x⟫_ℝ

lemma ray_pair (ν : Space d) (u : Fin j → Spinor) (i : Fin j) (y : Spinor) (x : Space d) :
    pairingGrad (ray ν u) (testField d i y) x = if ⟪x,ν⟫_ℝ < 0 then
      weight x * ⟪x,ν⟫_ℝ * ⟪u i,y⟫_ℝ else 0 := by
  unfold pairingGrad
  rw [Finset.sum_eq_single i]
  · by_cases h : ⟪x,ν⟫_ℝ < 0
    · simp only [ray,h,ite_true,testField,spike,partial_bump,real_inner_smul_left,real_inner_smul_right]
      rw [← axis_sum x ν,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [ray,h]
  · intro k _ hn
    simp [testField,spike,hn]
  · simp

end Touch

end HubbardRegion
