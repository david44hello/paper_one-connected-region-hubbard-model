-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Normal
public import HubbardRegion.Trial.Quadrature
public import HubbardRegion.Pieces.Secant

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

namespace Profile
variable (p : Profile d) (n : X → Direction) (G : Field d X j) (i : Fin j)

def tilt (z : Lattice d) (x : X) :=
  ∑ a, p.q a z • normalPart n G i a x

def gradient (a : Fin d.toNat) (r : ℝ) (x y : X) :=
  r • (G.value i y - G.value i x) +
    (p.tilt n G i (ez a) y - p.tilt n G i (-ez a) x)

lemma tilt_jump (a : Fin d.toNat) (x : X) :
    p.tilt n G i (ez a) x - p.tilt n G i (-ez a) x = -p.v • normalPart n G i a x := by
  rw [← neg_sub (p.tilt _ _ _ (-ez a) x),tilt,tilt,← Finset.sum_sub_distrib]
  simp [← sub_smul,ez,p.ends,ite_smul]

variable {G n} (h : Texture D O n G)
include h

lemma zero_gradient (a : Fin d.toNat) (r : ℝ) (x y : X)
    (hx : x ∉ pack G) (hy : y ∉ pack G) :
    ‖p.gradient n G i a r x y‖^2 = 0 := by
  simp [gradient,tilt,h.off hx,h.off hy,vanish hx,vanish hy]

lemma tilt_cont [T2Space X] (z : Lattice d) : Continuous (p.tilt n G i z ∘ D.cover) :=
  continuous_finsetSum Finset.univ (fun a _ => (h.vcont i a).const_smul (p.q a z))

lemma consistency [T2Space X] (a : Fin d.toNat) :
    Consistent D (ez a) (fun r x y => ‖p.gradient n G i a r x y‖^2)
      (fun x => ‖G.grad i a x - p.v • normalPart n G i a x‖^2) := by
  intro r x y hr hx
  have hy : Tendsto (fun m => x m + (r m)⁻¹ • axis a) atTop (𝓝 y) := by
    simpa only [Pi.inv_apply,zero_smul,add_zero] using hx.add (hr.inv_tendsto_atTop.smul_const
      (axis (d := d) a))
  have h₁ := Pieces.secant_limit ((h.value i).of_le (by simp)) hx (axis a) hr
  have h₂ := ((p.tilt_cont i h (ez a)).tendsto y).comp hy
  have h₃ := ((p.tilt_cont i h (-ez a)).tendsto y).comp hx
  have ht := (h₁.add (h₂.sub h₃)).norm.pow 2
  simp only [Function.comp_apply,p.tilt_jump,neg_smul,← sub_eq_add_neg,
    ← (h.smooth.2.2.2.2.2 i).2.2.2.1] at ht
  simp only [gradient,vec_ez]
  exact ht

end Profile

end Trial

end HubbardRegion
