-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Lattice

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Pieces.Turn Resistor Discrete
variable {d : Dim} {s : Sample} {V : Type} [AddCommGroup V] [DecidableEq V]

namespace Profile

def spanSize (p : Profile d) :=
  p.frame.sup fun x => p.frame.sup fun y =>
    Finset.univ.sup fun i => (x i - y i).natAbs

lemma clean (p : Profile d) {L : ℕ} (hL : p.spanSize < L) :
    p.Clean (wrap d L) := by
  intro x hx y hy he
  funext i
  have h1 : ((x i : ℤ) : ZMod L) = (y i : ℤ) := congrFun he i
  have h2 : (L : ℤ) ∣ x i - y i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h1, sub_self]
  have h3 : (x i - y i).natAbs ≤ p.spanSize :=
    (Finset.le_sup (s := Finset.univ) (f := fun a => (x a-y a).natAbs) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := fun y => Finset.univ.sup fun a => (x a - y a).natAbs)
        (show y ∈ p.frame from hy)).trans
          (Finset.le_sup (f := fun x => p.frame.sup fun y => Finset.univ.sup fun a =>
            (x a-y a).natAbs) (show x ∈ p.frame from hx)))
  have h4 := h3.trans_lt hL
  have h5 : |x i - y i| < (L:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h4
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h2 h5)

end Profile

end Trial

end HubbardRegion
