-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.PairCut

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

open Variation Ortho Contact Radial HubbardSurface.Sec1
variable {Λ K V C c : ℝ} {u : X → ℝ}

open Closure
variable {U : Set (Space d)} {χ : X → ℝ} {dχ : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c' C' μ : ℝ}

variable {η : X → ℝ} {dη : Fin d.toNat → X → ℝ}

lemma Localizer.flat (h : Localizer D p r s K χ dχ) (ha : Atlas D R)
    (x : X) (hx : x ∈ localBall D p s) (k : Fin d.toNat) : dχ k x = 0 := by
  obtain ⟨z,hz,rfl⟩ := hx
  have he : χ ∘ D.cover =ᶠ[𝓝 z] fun _ => 1 :=
    Eventually.mono (Metric.isOpen_ball.mem_nhds hz) fun _ hy => h.inner _ (Set.mem_image_of_mem _ hy)
  rw [h.smooth.derivative,he.fderiv_eq,fderiv_const_apply]
  rfl

lemma PairCut.derivative (h : PairCut D p r s K χ dχ η dη) (ha : Atlas D R)
    (x : X) (k : Fin d.toNat) :
    χ x * dχ k x = (1-η x)*dη k x := by
  obtain ⟨z,rfl⟩ := ha.onto x
  let f := χ ∘ D.cover
  let g := η ∘ D.cover
  have hf : DifferentiableAt ℝ f z := h.left.smooth.smooth.differentiable (by simp) z
  have hg : DifferentiableAt ℝ g z := h.right.smooth.smooth.differentiable (by simp) z
  have hb : DifferentiableAt ℝ (fun y => 1-g y) z := hg.const_sub 1
  have he : (fun y => (f y)^2 + (1-g y)^2) = fun _ => 1 := funext fun y => h.partition _
  have hx := congrArg (fun w : Space d → ℝ => fderiv ℝ w z (axis (d := d) k)) he
  simp only [pow_two,fderiv_fun_add (hf.fun_mul hf) (hb.fun_mul hb),fderiv_fun_mul hf hf,
    fderiv_fun_mul hb hb,fderiv_const_sub,add_apply,smul_apply,neg_apply,smul_eq_mul,
    fderiv_const_apply,zero_apply] at hx
  rw [h.left.smooth.derivative,h.right.smooth.derivative]
  unfold f g at hx
  simp only [Function.comp_apply] at hx
  linarith only [hx]

lemma paired_Q {x : X} (v w : Spinor) (hw : project G x w = w)
    {a b e f : ℝ} (hab : a^2+b^2=1) (hef : a*e+b*f=0) :
    Q G x (a • v + e • w) + Q G x (b • v + f • w) =
      Q G x v + (e^2 + f^2)*‖w‖^2 := by
  rw [square_identity _ _ _ _ hw,square_identity _ _ _ _ hw, pairingQ_eq, pairingQ_eq]
  have he : a^2 • v + (2*a*e) • w + (b^2 • v + (2*b*f) • w) = v := by
    rw [add_add_add_comm,← add_smul,← add_smul,hab,show 2*a*e + 2*b*f = 0 by linarith,
      one_smul,zero_smul,add_zero]
  rw [add_add_add_comm,← inner_add_right,he,← pairingQ_eq,add_mul]
  simp [pairingQ,Q]

lemma pair_formula {x : X} (hx : x ∈ phase G) (hr : ∃ w, LineAt G x w)
    (hab : χ x^2 + η x^2 = 1) (hef : ∀ k, χ x*dχ k x + η x*dη k x = 0) :
    fixedK G (weighted G χ dχ) x + fixedK G (weighted G η dη) x =
      kineticDensity G x + (gradientSq (d := d) dχ x + gradientSq (d := d) dη x)*density G x := by
  unfold fixedK kineticDensity density gradientSq
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => paired_Q _ _ (fixes hx hr i) hab (hef k)

end Size

end HubbardRegion
