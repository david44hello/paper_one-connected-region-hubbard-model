-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Anchor
public import HubbardRegion.TorusLower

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

open Pieces
variable {l : Period}

def rate (l : Period) (s : Sample) : ℝ := (s.L:ℝ) / l.val

lemma rate_pos (l : Period) (s : Sample) : 0 < rate l s :=
  div_pos (Nat.cast_pos.mpr (NeZero.pos s.L)) l.property

lemma embed_wrap (l : Period) (s : Sample) (v : Lattice d) :
    embed (s := s) l (wrap d s.L v) =
      (periodic d l).cover ((rate l s)⁻¹ • vec v) := by
  funext i
  let z : ZMod s.L := v i
  have hu : (s.L:ℤ) ∣ (z.val:ℤ) - v i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact sub_self _
  obtain ⟨m,hm⟩ := hu
  have he : (z.val:ℝ) - (v i:ℝ) = (s.L:ℝ) * (m:ℝ) := by exact_mod_cast hm
  change ((l.val * z.val / s.L : ℝ) : AddCircle l.val) =
    ((↑((rate l s)⁻¹ * (v i:ℝ))) : AddCircle l.val)
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  refine ⟨m,?_⟩
  have hp := l.property
  have hl : 0 < (s.L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [zsmul_eq_mul,rate]
  field_simp
  linarith only [he]

lemma embed_step (l : Period) (s : Sample) (w : Lattice d) (x : Space d) :
    embed (s := s) l (step s w (plocate d l s.L ((periodic d l).cover x))) =
      (periodic d l).cover (anchor (rate l s) x + (rate l s)⁻¹ • vec w) := by
  rw [step,plocate_cover,← map_add,embed_wrap,vec_add,smul_add]
  rfl

lemma bounded_section (l : Period) {U : Set (Torus d l)} :
    Bornology.IsBounded (torusSec d l '' U) := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : Space d)).mpr
  refine ⟨Real.sqrt d.toNat * l.val,?_⟩
  rintro _ ⟨x,_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply coord_size l.property.le
  intro i
  have h : torusSec d l x i ∈ Set.Ioc (0:ℝ) l.val := by
    simpa [torusSec] using ((AddCircle.equivIoc l.val 0) (x i)).property
  rw [abs_of_pos h.1]; exact h.2

lemma torus_uniform (d : Dim) (l : Period) : UniformContinuous (periodic d l).cover := by
  let f : Space d →+ Torus d l := {
    toFun := (periodic d l).cover
    map_zero' := by ext; simp [periodic]
    map_add' := fun x y => by ext; simp [periodic] }
  exact f.uniformContinuous_of_continuousAt_zero (Growth.torus_atlas d l).cont.continuousAt

end Trial

end HubbardRegion
