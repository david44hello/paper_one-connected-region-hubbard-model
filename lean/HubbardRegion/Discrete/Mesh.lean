-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Compactness
public import HubbardRegion.Pieces.MeshVolume
public import HubbardRegion.Touch.Nearest

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
variable {d : Dim} {j : ℕ} {V X : Type} [AddCommGroup V] [AddCommGroup X]
  [MeasurableSpace X] {D : Geometry d X} {R : ℝ} {loc : X → V}
  {e : Fin d.toNat → V} {K : Kernel V}

structure Mesh (D : Geometry d X) (R : ℝ) (loc : X → V) (e : Fin d.toNat → V) : Prop where
  pos : 0 < R
  add : Touch.Additive D
  meas : ∀ z, MeasurableSet {x | loc x = z}
  volume : ∀ z, D.vol {x | loc x = z} = ENNReal.ofReal ((R^d.toNat)⁻¹)
  step : ∀ (a : Fin d.toNat) (s : ℕ) x,
    loc (x + D.cover (((s:ℝ)/R) • axis a)) = loc x + s • e a
  fraction : ∀ (a : Fin d.toNat) (s : ℝ), s ∈ Set.Icc (0:ℝ) 1 → ∀ x,
    let y := x + D.cover ((s/R) • axis a)
    loc y = loc x ∨ loc y = loc x + e a

def locate (d : Dim) (R : ℝ) (x : Space d) : Lattice d := fun i => ⌊R * x i⌋

lemma floor_translate (hr : 0 < R) (x : Space d) (a : Fin d.toNat) (s : ℝ) :
    locate d R (x + (s/R) • axis a) =
      locate d R x + Pi.single a (⌊R*x a+s⌋ - ⌊R*x a⌋) := by
  funext b
  by_cases h : b = a
  · subst b
    simp only [locate,Pi.add_apply,Pi.single_eq_same,PiLp.add_apply,PiLp.smul_apply,
      axis,EuclideanSpace.single,PiLp.single_apply,ite_true,smul_eq_mul,mul_one]
    rw [mul_add,mul_div_cancel₀ _ hr.ne',add_sub_cancel]
  simp [locate,axis,EuclideanSpace.single,h]

lemma scalar_fraction (x s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ⌊x+s⌋ - ⌊x⌋ = 0 ∨ ⌊x+s⌋ - ⌊x⌋ = 1 := by
  have ht := Int.floor_mono (show x ≤ x+s from le_add_of_nonneg_right hs.1)
  have hu := Int.floor_mono (show x+s ≤ x+1 from by gcongr; exact hs.2)
  rw [Int.floor_add_one] at hu
  omega

lemma mesh_whole (d : Dim) (hr : 0 < R) :
    Mesh (whole d) R (locate d R) (fun a => Pi.single a 1) := by
  refine ⟨hr,fun _ _ => rfl,?_,Pieces.euclidean_fibre d R hr,?_,?_⟩
  · intro z
    have hm : Measurable (locate d R) := by unfold locate; fun_prop
    exact hm (measurableSet_singleton z)
  · intro a s x
    change locate d R (x + ((s:ℝ)/R) • axis a) = _
    rw [floor_translate hr,Int.floor_add_natCast,add_sub_cancel_left]
    simp [← Pi.single_smul']
  · intro a s hs x
    change locate d R (x + (s/R) • axis a) = _ ∨ locate d R (x + (s/R) • axis a) = _
    rw [floor_translate hr]
    rcases scalar_fraction (R*x a) s hs with hz|hz <;> simp [hz]

def wrap (d : Dim) (L : ℕ) : Lattice d →+ (Fin d.toNat → ZMod L) where
  toFun z i := (z i : ZMod L)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def plocate (d : Dim) (l : Period) (L : ℕ) (x : Torus d l) : Fin d.toNat → ZMod L :=
  fun a => (⌊(L:ℝ)/l.val * ((AddCircle.equivIco l.val 0) (x a)).val⌋ : ZMod L)

lemma plocate_cover (l : Period) (L : ℕ) (x : Space d) :
    plocate d l L ((periodic d l).cover x) = wrap d L (locate d ((L:ℝ)/l.val) x) := by
  funext a
  let y := ((AddCircle.equivIco l.val 0) (x a : AddCircle l.val)).val
  have he : ((y - x a : ℝ) : AddCircle l.val) = 0 := by
    rw [AddCircle.coe_sub,sub_eq_zero]
    exact AddCircle.coe_equivIco
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff l.val).mp he
  rw [zsmul_eq_mul,eq_sub_iff_add_eq] at hz
  have hy : (L:ℝ) / l.val * y = (L:ℝ) / l.val * x a + ((z * L : ℤ) : ℝ) := by
    rw [← hz]
    push_cast
    have hl := l.property
    field_simp
    ring
  change (⌊(L:ℝ)/l.val * y⌋ : ZMod L) = (⌊(L:ℝ)/l.val * x a⌋ : ZMod L)
  rw [hy,Int.floor_add_intCast]
  simp


lemma mesh_periodic (d : Dim) (l : Period) (L : ℕ) [NeZero L] :
    Mesh (periodic d l) ((L:ℝ)/l.val) (plocate d l L) (fun a => Pi.single a 1) := by
  have hr : 0 < (L:ℝ)/l.val := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) l.property
  have h := mesh_whole d hr
  have ha : Touch.Additive (periodic d l) := fun _ _ => rfl
  have hu (a : Fin d.toNat) : wrap d L (Pi.single a 1) = Pi.single a 1 := by
    funext b
    by_cases hb : b = a <;> simp [wrap,hb]
  refine ⟨hr,ha,?_,Pieces.periodic_fibre d l L,?_,?_⟩
  · intro z
    have hm : Measurable (fun x : Torus d l => fun i : Fin d.toNat =>
        ⌊(L:ℝ)/l.val * ((AddCircle.equivIco l.val 0) (x i)).val⌋) := by
      apply Measurable.of_eval
      intro i
      have hb : Measurable (fun y : AddCircle l.val => AddCircle.equivIco l.val 0 y) :=
        (AddCircle.measurableEquivIco l.val 0).measurable
      exact (measurable_const.mul (measurable_subtype_coe.comp (hb.comp
        (measurable_pi_apply i)))).floor
    exact hm (Set.Countable.measurableSet (Set.to_countable {x | wrap d L x = z}))
  · intro a s x
    obtain ⟨u,rfl⟩ := (Growth.torus_atlas d l).onto x
    rw [← ha,plocate_cover,plocate_cover]
    have he := h.step a s u
    change locate d _ (u + ((s:ℝ)/_) • axis a) = _ at he
    rw [he,map_add,map_nsmul,hu]
  · intro a s hs x
    obtain ⟨u,rfl⟩ := (Growth.torus_atlas d l).onto x
    dsimp only
    rw [← ha,plocate_cover,plocate_cover]
    rcases h.fraction a s hs u with he|he
    · exact Or.inl (congrArg (wrap d L) he)
    refine Or.inr ((congrArg (wrap d L) he).trans ?_)
    rw [map_add, hu]

end Discrete

end HubbardRegion
