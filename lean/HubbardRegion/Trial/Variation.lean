-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Components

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

variable (b : Frame n G) (g : Grid D O (pack G) t k)

variable [OpensMeasurableSpace X]

namespace Frame

lemma osc_point (w : Lattice d) (m : ℕ) (i : Fin j) :
    (∑ z, ‖Profile.scaled ((b.sample g).dirs m) ((b.sample g).φ m i)
        (z + wrap d (t m).L w) -
      Profile.scaled ((b.sample g).dirs m) ((b.sample g).φ m i) z‖^2) =
      g.average w (fun _ x y => ‖G.value i y - G.value i x‖^2) m := by
  simp only [b.scaled,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    weight_square d (g.pos m),Grid.average,Grid.pair,step,smul_eq_mul,Finset.mul_sum]

variable (h : Texture D O n G)
include h

lemma osc_limit (p : Profile d) (i : Fin j) :
    Tendsto ((b.sample g).osc p i) atTop (𝓝 0) := by
  have ht (w : Lattice d) :
      Tendsto (g.average w (fun _ x y => ‖G.value i y - G.value i x‖^2)) atTop (𝓝 0) := by
    have hc : Consistent D w (fun _ x y => ‖G.value i y - G.value i x‖^2) (fun _ => 0) := by
      intro r x y hr hx
      have hy : Tendsto (fun m => x m + (r m)⁻¹ • vec w) atTop (𝓝 y) := by
        simpa using hx.add (hr.inv_tendsto_atTop.smul_const (vec w))
      have hu := (h.value i).continuous.tendsto y
      simpa using ((hu.comp hy).sub (hu.comp hx)).norm.pow 2
    simpa using (g.quadrature (w := w) (F := fun _ x y => ‖G.value i y - G.value i x‖^2)
      (f := fun _ => 0) h.smooth.1.measurableSet h.smooth.2.1 hc
      fun _ x y hx hy => by simp [vanish hx,vanish hy]).2
  have hs := tendsto_finsetSum p.frame fun w _ => ht w
  rw [Finset.sum_const_zero] at hs
  exact hs.congr fun m => Finset.sum_congr rfl fun w _ => (b.osc_point g w m i).symm

lemma normal_limit [T2Space X] (i : Fin j) :
    Tendsto ((b.sample g).perp i) atTop (𝓝 (across D O n G i)) := by
  have hc : Continuous (power (d := d) (normalPart n G i) ∘ D.cover) :=
    continuous_finsetSum Finset.univ fun a _ => (h.vcont i a).norm.pow 2
  refine (mean g h hc fun x hx => by simp [power,h.off hx]).2.congr fun m => ?_
  simp only [power,Data.perp,b.normal_at,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    weight_square d (g.pos m),smul_eq_mul,Finset.mul_sum]

end Frame

end Trial

end HubbardRegion
