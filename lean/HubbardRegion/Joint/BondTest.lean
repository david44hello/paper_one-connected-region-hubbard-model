-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Position
public import HubbardRegion.Joint.Crossing

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

lemma bond_total (X : Finset (Sites d s)) :
    subtotal (d := d) (s := s) ρ X =
      stateExpect (holeSetProj X * exchangeOp (torusGraph d.toNat s.L)) ρ := by
  rw [exchangeOp,mul_smul_comm,scale_expect]
  simp only [subtotal,Finset.mul_sum,sum_expect]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold bond
  split
  · ring
  simp [stateExpect]

lemma all_holes : (∑ X : Finset (Sites d s), holeSetProj X) = 1 := by
  apply LinearMap.ext
  intro v
  ext S
  simp [LinearMap.sum_apply,holeSetProj]

lemma bond_mass (d : Dim) (s : Sample) (ρ : Operators d s) :
    (∑ X, subtotal (d := d) (s := s) ρ X) =
      stateExpect (exchangeOp (torusGraph d.toNat s.L)) ρ := by
  simp_rw [bond_total]
  rw [← sum_expect,← Finset.sum_mul,all_holes,one_mul]

def pairWeight {V : Type} (u : V → ℝ) (x y : V) := (u x + u y) / 2

def val (s : Sample) (g : C(Torus d l,ℝ)) (x : Sites d s) := g (embed (s := s) l x)

def mixedTest (s : Sample) (g : C(Torus d l,ℝ)) (ρ : Operators d s) (X : Finset (Sites d s)) :=
  ∑ x, ∑ y, pairWeight (val s g) x y * bond ρ X x y

lemma joint_exact (hρ : Projected d j s ρ) (G : C(Points d l j,ℝ)) (g : C(Torus d l,ℝ)) :
    stateExpect (jointOp s G g) ρ =
      (∑ X, testValue s G X * mixedTest s g ρ X) / (s.R d)^d.toNat := by
  rw [jointOp,(project_expect hρ _).2,position_left hρ,Finset.sum_div]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [mul_div_assoc]
  congr 1
  simp only [exchangeTest,Finset.mul_sum,sum_expect,mixedTest,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold bond pairWeight val
  split
  · rw [mul_smul_comm,scale_expect]
    ring
  simp [stateExpect]

end Joint

end HubbardRegion
