-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.Radial
public import HubbardRegion.Variation.Compare
public import HubbardRegion.Closed.Integral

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

def pairingQ (F : Field d X j) (x : X) (v w : Spinor) :=
  ⟪project F x v,project F x w⟫_ℝ +
    alpha d * ⟪v - project F x v,w - project F x w⟫_ℝ

omit [MeasurableSpace X] in
lemma pairingQ_eq (F : Field d X j) (x : X) (v w : Spinor) :
    pairingQ F x v w = ⟪testVec F x v,w⟫_ℝ := by
  unfold testVec pairingQ
  rw [inner_add_left, adjoint F x (Z F x v)]
  simp only [Z,inner_sub_right,inner_sub_left,real_inner_smul_left]
  ring

lemma pairingQ_integrable (hf : SobolevTuple D F) {u v : X → Spinor}
    (hu : MemLp u 2 D.vol) (hv : MemLp v 2 D.vol) :
    Integrable (fun x => pairingQ F x (u x) (v x)) D.vol := by
  have hs : Square D.vol F := ⟨fun i => (hf i).1, fun i a => ((hf i).2 a).1⟩
  simp_rw [pairingQ_eq]
  exact intReal (hs.test hu) hv

omit [MeasurableSpace X] in
lemma expandQ (F : Field d X j) (x : X) (u v : Spinor) (t : ℝ) :
    Q F x (u - t • v) = Q F x u - 2 * t * pairingQ F x u v + t ^ 2 * Q F x v := by
  have he : project F x (u - t • v) = project F x u - t • project F x v := by
    simpa [sub_eq_add_neg] using projected_mul_add F x u v 1 (-t)
  unfold Q pairingQ
  rw [he, show u - t • v - (project F x u - t • project F x v) =
      (u - project F x u) - t • (v - project F x v) by rw [smul_sub]; abel]
  rw [norm_sub_sq_real (project F x u), norm_sub_sq_real (u - project F x u)]
  simp only [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

def mixedK (F H : Field d X j) (x : X) :=
  ∑ i, ∑ a, pairingQ F x (F.grad i a x) (H.grad i a x)

def fixedK (F H : Field d X j) (x : X) :=
  ∑ i, ∑ a, Q F x (H.grad i a x)

lemma mixedK_integrable (hf : SobolevTuple D F) (hg : SobolevTuple D G) :
    Integrable (mixedK F G) D.vol :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
    pairingQ_integrable hf ((hf i).2 a).1 ((hg i).2 a).1

lemma fixedK_integrable (hf : SobolevTuple D F) (hg : SobolevTuple D G) :
    Integrable (fixedK F G) D.vol := by
  have hs : Square D.vol F := ⟨fun i => (hf i).1, fun i a => ((hf i).2 a).1⟩
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
    hs.integrableQ ((hg i).2 a).1

omit [MeasurableSpace X] in
lemma perturbed {x : X} {H : Field d X j} {t c : ℝ} (hc : c ≠ 0)
    (hv : ∀ i, G.value i x = c • F.value i x)
    (hg : ∀ i a, G.grad i a x = F.grad i a x - t • H.grad i a x) :
    kineticDensity G x = kineticDensity F x - 2*t*mixedK F H x + t^2*fixedK F H x := by
  change (∑ i, ∑ a, Q G x (G.grad i a x)) =
    (∑ i, ∑ a, Q F x (F.grad i a x)) - _ + _
  have he (v : Spinor) : Q G x v = Q F x v := by
    unfold Q
    rw [scaled_project c hc G hv]
  simp_rw [he, hg, expandQ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

end Variation

end HubbardRegion
