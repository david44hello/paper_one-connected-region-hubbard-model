-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Collar
public import HubbardRegion.Trial.Frame
public import HubbardRegion.Trial.Choose
public import HubbardRegion.Trial.Quadrature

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

def weight (d : Dim) (k : ℝ) := (Real.sqrt (k^d.toNat))⁻¹

lemma weight_square {r : ℝ} (d : Dim) (hr : 0 < r) :
    weight d r ^ 2 = (r^d.toNat)⁻¹ := by
  rw [weight, inv_pow,Real.sq_sqrt (by positivity)]

namespace Frame

def sample : Data d j t k where
  dirs m := {
    base := b.dir.base ∘ g.point m
    slope := fun a => b.dir.slope a ∘ g.point m
    unit := fun _ => b.dir.unit _
    perp := fun a _ => b.dir.perp a _ }
  φ m i z := weight d (k m) • b.amp i (g.point m z)
  Ω := g.region
  M := b.M
  nonneg := b.nonneg
  bound _ _ _ := b.bound _ _
  outside m z hz i := by
    classical
    have he : g.point m z ∉ pack G :=
      fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have ht := congrArg norm ((b.base i _).trans (vanish he i))
    simp only [norm_smul,b.dir.unit,mul_one,norm_zero,norm_eq_zero] at ht
    rw [ht,smul_zero]

lemma scaled (m : ℕ) (i : Fin j) (z : Sites d (t m)) :
    Profile.scaled ((b.sample g).dirs m) ((b.sample g).φ m i) z =
      weight d (k m) • G.value i (g.point m z) := by
  simp only [Profile.scaled,sample,Function.comp_apply,smul_assoc,b.base]

lemma normal_at (m : ℕ) (i : Fin j) (a : Fin d.toNat) (z : Sites d (t m)) :
    Profile.normal ((b.sample g).dirs m) ((b.sample g).φ m i) a z =
      weight d (k m) • normalPart n G i a (g.point m z) := by
  simp only [Profile.normal,sample,Function.comp_apply,smul_assoc,b.normal]

lemma point_mass (m : ℕ) (i : Fin j) (z : Sites d (t m)) :
    ‖(b.sample g).φ m i z‖^2 =
      ((k m)^d.toNat)⁻¹ * ‖G.value i (g.point m z)‖^2 := by
  have ht := congrArg (fun v => ‖v‖^2) (b.scaled g m i z)
  simpa only [Profile.scaled,norm_smul,Directions.unit,mul_one,mul_pow,Real.norm_eq_abs,
    sq_abs,weight_square d (g.pos m)] using ht

end Frame

end Trial

end HubbardRegion
