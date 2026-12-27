-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Moments
public import HubbardRegion.Trial.Motion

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
variable (p : Profile d) (m : ℕ) (i : Fin j)

lemma tilted (z : Sites d (t m)) (w : Lattice d) :
    let u := (b.sample g).dirs m
    let φ := (b.sample g).φ m i
    φ z • (u.base z + (k m)⁻¹ • ∑ a, p.q a w • u.slope a z) =
      weight d (k m) • (G.value i (g.point m z) +
        (k m)⁻¹ • p.tilt n G i w (g.point m z)) := by
  intro u φ
  rw [smul_add,smul_comm (φ z),smul_add (weight _ _),smul_comm (weight _ _)]
  congr 1
  · exact b.scaled g m i z
  congr 1
  unfold Profile.tilt
  rw [Finset.smul_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [smul_comm (φ z),smul_comm (weight _ _)]
    exact congrArg ((p.q a w) • ·) (b.normal_at g m i a z)

lemma bond (a : Fin d.toNat) (z : Sites d (t m)) (hc : p.Clean (wrap d (t m).L)) :
    let u := (b.sample g).dirs m
    let φ := (b.sample g).φ m i
    let y := step (t m) (ez a) z
    (k m)^2 * (p.rotation (wrap d (t m).L) (k m)⁻¹ u).moving z y (φ z) (φ y) =
      ((k m)^d.toNat)⁻¹ * ‖p.gradient n G i a (k m) (g.point m z) (g.point m y)‖^2 := by
  intro u φ y
  have hk := g.pos m
  have he (x y v w : Spinor) :
      (k m)^2 * ‖weight d (k m) • (y + (k m)⁻¹ • v) -
        weight d (k m) • (x + (k m)⁻¹ • w)‖^2 =
      ((k m)^d.toNat)⁻¹ * ‖k m • (y-x) + (v-w)‖^2 := by
    have ht : k m • ((y+(k m)⁻¹ • v) - (x+(k m)⁻¹ • w)) =
        k m • (y-x) + (v-w) := by
      rw [smul_sub,smul_add,smul_add,smul_inv_smul₀ hk.ne',smul_inv_smul₀ hk.ne',smul_sub]
      abel
    rw [← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,weight_square d hk,← ht,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  unfold Rotation.moving y step
  rw [p.endpoint' _ _ _ hc,p.endpoint _ _ _ hc]
  unfold φ u
  rw [b.tilted g p m i,b.tilted g p m i]
  exact he _ _ _ _

lemma move_sum (hc : p.Clean (wrap d (t m).L)) :
    (b.sample g).move p i m =
      ∑ a, g.average (ez a) (fun r x y => ‖p.gradient n G i a r x y‖^2) m := by
  unfold Data.move Profile.movingCost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Grid.average,Finset.smul_sum]
  exact Finset.sum_congr rfl fun z _ => b.bond g p m i a z hc

end Frame

end Trial

end HubbardRegion
