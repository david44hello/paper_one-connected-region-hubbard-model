-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Window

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

variable {U S : Set (Space d)}

lemma whole_cells (hU : Bornology.IsBounded U) (ho : IsOpen U)
    (hS : IsCompact S) (hs : S ⊆ U) (ht : Scaling d t atTop) (w : Lattice d) :
    ∀ᶠ m in atTop, ∀ z, wpoint (t m) (step (t m) w z) ∈ S →
    (volume.restrict U) {x | wloc d (t m) x = z} =
      ENNReal.ofReal ((((t m).R d)^d.toNat)⁻¹) := by
  obtain ⟨δ,hδ,h⟩ := hS.exists_thickening_subset_open ho hs
  filter_upwards [shifted_small (fun m => (t m).R_pos d) ht.1 w hδ,window_valid hU ht w]
    with m hm hw
  intro z hz
  let v := unwrap (t m) (step (t m) w z)
  let r := (t m).R d
  have he : {x | wloc d (t m) x = z} ∩ U = {x | locate d r x = v-w} := by
    ext x
    change wloc d (t m) x = z ∧ x ∈ U ↔ locate d r x = v-w
    constructor
    · rintro ⟨hx,hx'⟩
      apply eq_sub_iff_add_eq.mpr
      rw [← hw x hx',hx]
    intro hx
    constructor
    · rw [wloc,show locate d ((t m).R d) x = _ from hx,map_sub]
      unfold v
      rw [rewrap,step,add_sub_cancel_right]
    apply h
    refine Metric.mem_thickening_iff.mpr ⟨_,hz,?_⟩
    have heq : wpoint (t m) (step (t m) w z) = anchor r x + r⁻¹ • vec w := by
      rw [anchor,hx,← smul_add,← vec_add,sub_add_cancel]
      rfl
    rw [heq]
    exact hm x
  rw [Measure.restrict_apply (wloc_meas _ _),he]
  exact (mesh_whole d ((t m).R_pos d)).volume _

lemma whole_grid (hU : Bornology.IsBounded U) (ho : IsOpen U)
    (hS : IsCompact S) (hs : S ⊆ U) (ht : Scaling d t atTop) :
    Nonempty (Grid (whole d) U S t (fun m => (t m).R d)) := by
  have hp := fun m => (t m).R_pos d
  have hl : Tendsto (fun m => (t m).L) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [ht.1.eventually (eventually_ge_atTop (b:ℝ)),
      ht.2.eventually (eventually_ge_atTop 1)] with m hm hh
    have he : (t m).R d ≤ ((t m).L:ℝ) := (one_le_div (hp m)).mp hh
    exact_mod_cast hm.trans he
  have hr : Tendsto (fun m => (t m).R d / (t m).R d) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun m => (div_self (hp m).ne').symm
  refine ⟨⟨hp,ht.1,hl,hr,fun m => wloc d (t m),fun m => wpoint (t m),
    fun m => anchor ((t m).R d),id,fun _ _ => rfl,fun x _ => anchor_limit hp ht.1 x,
    anchor_bounded hp ht.1 id (by simpa using hU),?_,fun _ => wloc_meas _,
    whole_cells hU ho hS hs ht⟩⟩
  intro w
  filter_upwards [window_valid hU ht w] with m hm
  intro x hx
  rw [wpoint,hm x hx,vec_add,smul_add]
  rfl

end Trial

end HubbardRegion
