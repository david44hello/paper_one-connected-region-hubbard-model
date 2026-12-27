-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Support
public import HubbardRegion.Trial.Tangent

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

variable {X : Type} [MeasurableSpace X] {D : Geometry d X} {O K : Set X}

variable [PseudoMetricSpace X] {n : X → Direction} {G : Field d X j}

namespace Texture
variable (h : Texture D O n G)
include h

lemma off {x : X} (hx : x ∉ pack G) (i : Fin j) (a : Fin d.toNat) :
    normalPart n G i a x = 0 := by
  simp [normalPart,parallel,h.outside hx,zero_proj]

lemma opened : IsOpen (D.cover ⁻¹' O) := h.smooth.1.preimage h.cover

lemma vcont [T2Space X] (i : Fin j) (a : Fin d.toNat) :
    Continuous (normalPart n G i a ∘ D.cover) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : D.cover x ∈ O
  · have hn := h.smooth.2.2.1.continuousOn.continuousAt (h.opened.mem_nhds hx)
    have hp : ContinuousAt (projOp ∘ n ∘ D.cover) x :=
      projOp_smooth.continuous.continuousAt.comp hn
    exact (h.grad i a).continuousAt.sub (hp.clm_apply (h.grad i a).continuousAt)
  have he : D.cover x ∈ (pack G)ᶜ := fun hp => hx (h.subset hp)
  refine (continuousAt_const (y := (0 : Spinor))).congr ?_
  filter_upwards [h.cover.continuousAt (h.compact.isClosed.isOpen_compl.mem_nhds he)] with y hy
  exact (h.off hy i a).symm

lemma operator : ContDiffOn ℝ ∞ (projOp ∘ n ∘ D.cover) (D.cover ⁻¹' O) :=
  projOp_smooth.comp_contDiffOn h.smooth.2.2.1

lemma formula {x : Space d} (hx : D.cover x ∈ O) (i : Fin j) (a : Fin d.toNat) :
    normalPart n G i a (D.cover x) =
      fderiv ℝ (projOp ∘ n ∘ D.cover) x (axis a) (G.value i (D.cover x)) := by
  have ht := (h.operator.contDiffAt (h.opened.mem_nhds hx)).differentiableAt (by simp)
  have hf := (h.value i).differentiable (by simp) x
  have he : ∀ᶠ y in 𝓝 x, (projOp ∘ n ∘ D.cover) y ((G.value i ∘ D.cover) y) =
      (G.value i ∘ D.cover) y :=
    Eventually.mono (show ∀ᶠ y in 𝓝 x, D.cover y ∈ O from h.opened.mem_nhds hx)
      (fun y hy => (h.smooth.2.2.2.2.2 i).2.2.2.2 _ hy)
  unfold normalPart parallel
  rw [(h.smooth.2.2.2.2.2 i).2.2.2.1]
  exact (derivative_normal ht hf he a).symm

end Texture

end Trial

end HubbardRegion
