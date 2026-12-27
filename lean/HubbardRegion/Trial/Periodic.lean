-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Circle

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
variable {l : Period} {U S : Set (Torus d l)}

lemma rate_large (ht : Scaling d t (𝓝 l.val)) :
    Tendsto (fun m => rate l (t m)) atTop atTop := by
  have hL : Tendsto (fun n => (t n).L) atTop atTop :=
    tendsto_atTop.mpr (side_eventually_large ht)
  exact (tendsto_natCast_atTop_atTop.comp hL).atTop_div_const l.property

lemma periodic_cells (ho : IsOpen U) (hS : IsCompact S) (hs : S ⊆ U)
    (ht : Scaling d t (𝓝 l.val)) (w : Lattice d) :
    ∀ᶠ m in atTop, ∀ z, embed (s := t m) l (step (t m) w z) ∈ S →
      ((periodic d l).vol.restrict U) {x | plocate d l (t m).L x = z} =
        ENNReal.ofReal (((rate l (t m))^d.toNat)⁻¹) := by
  obtain ⟨ε,hε,h⟩ := hS.exists_thickening_subset_open ho hs
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuous_iff.mp (torus_uniform d l) ε hε
  filter_upwards [shifted_small (fun m => rate_pos l (t m)) (rate_large ht) w hδ] with m hm
  intro z hz
  have hmes := mesh_periodic d l (t m).L
  have hu : {x | plocate d l (t m).L x = z} ⊆ U := by
    intro x hx
    obtain ⟨y,rfl⟩ := (Growth.torus_atlas d l).onto x
    apply h
    refine Metric.mem_thickening_iff.mpr ⟨_,hz,?_⟩
    change plocate d l (t m).L _ = z at hx
    rw [← hx,embed_step]
    exact hh (hm y)
  rw [Measure.restrict_apply (hmes.meas z),Set.inter_eq_self_of_subset_left hu]
  exact hmes.volume _

lemma periodic_grid (ho : IsOpen U) (hS : IsCompact S) (hs : S ⊆ U)
    (ht : Scaling d t (𝓝 l.val)) :
    Nonempty (Grid (periodic d l) U S t (fun m => rate l (t m))) := by
  have hp := fun m => rate_pos l (t m)
  have hl : Tendsto (fun n => (t n).L) atTop atTop :=
    tendsto_atTop.mpr (side_eventually_large ht)
  have hf : Tendsto (fun m => rate l (t m) / (t m).R d) atTop (𝓝 1) := by
    simp_rw [rate,div_right_comm _ l.val]
    simpa only [div_self l.property.ne',Sample.ratio] using ht.2.div_const l.val
  have hr : Tendsto (fun m => (t m).R d / rate l (t m)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hf.inv₀ one_ne_zero
  refine ⟨⟨hp,rate_large ht,hl,hr,fun m => plocate d l (t m).L,fun m => embed (s := t m) l,
    fun m x => anchor (rate l (t m)) (torusSec d l x),torusSec d l,fun x _ => cover_torusSec d l x,
    fun _ _ => anchor_limit hp (rate_large ht) _,anchor_bounded hp (rate_large ht) _
      (bounded_section l),?_,fun m => (mesh_periodic d l (t m).L).meas,
    periodic_cells ho hS hs ht⟩⟩
  exact fun w => Eventually.of_forall fun m x _ => by
    simpa only [cover_torusSec] using embed_step l (t m) w (torusSec d l x)

end Trial

end HubbardRegion
