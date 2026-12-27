-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Label

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

def bond (a : ℝ) (sg : Sites d s → Sites d s → ℝ) (f : Finset (Sites d s) → ℂ)
    (χ : Sites d s → Spinor) (Y : Finset (Sites d s)) (x y : Sites d s) :=
  edge (outer (χ x)) (outer (χ y)) a (amp sg f Y y • χ y - amp sg f Y x • χ x)

def raw (c : Cut d (s.R d) k) (sg : Sites d s → Sites d s → ℝ)
    (f : Finset (Sites d s) → ℂ) (χ : Sites d s → Spinor) :=
  s.R d ^ 2 * ∑ Y, ∑ i : Fin d.toNat, blockAverage c.blocks c.step fun t =>
    (∑ x, bond (d := d) (s := s) c.coeff sg f χ Y x (x + t • Pi.single i 1)) / (t:ℝ)^2

lemma value (c : Cut d (s.R d) k) (u : Readout.Label d j s) :
    raw (s := s) c u.sg u.f u.χ = u.cost c := by
  rw [Readout.Label.cost,Readout.Label.kernel,u.norm.energy u.unit]
  simp only [costOrbital,costStep,tsum_fintype,wave,Finset.mem_univ,ite_true,
    raw,bond,truncate,compressed]

abbrev Data (d : Dim) (s : Sample) := (Finset (Sites d s) → ℂ) × (Sites d s → Spinor)

lemma bond_cont (a : ℝ) (sg : Sites d s → Sites d s → ℝ) (Y : Finset (Sites d s))
    (x y : Sites d s) :
    Continuous fun u : Data d s => bond (d := d) (s := s) a sg u.1 u.2 Y x y := by
  have hv (x : Sites d s) : Continuous (fun u : Data d s => amp sg u.1 Y x • u.2 x) := by
    unfold amp
    by_cases hx : x ∈ Y <;> simp only [hx,ite_true,ite_false] <;> fun_prop
  simp only [bond,edge,endpoint,act_outer]
  fun_prop

lemma raw_cont (c : Cut d (s.R d) k) (sg : Sites d s → Sites d s → ℝ) :
    Continuous fun u : Data d s => raw (s := s) c sg u.1 u.2 := by
  have hb := bond_cont (s := s) (d := d) c.coeff sg
  unfold raw blockAverage
  fun_prop

end Cubature

end HubbardRegion
