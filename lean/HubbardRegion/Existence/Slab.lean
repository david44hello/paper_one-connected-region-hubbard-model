-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Box
public import HubbardRegion.Translate

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Slab

variable {d : Dim} {j : ℕ} {i : Fin d.toNat} {b : ℝ}

/-- Delete the interval from b to b+1 on coordinate i. -/
def close (i : Fin d.toNat) (b : ℝ) (x : Space d) : Space d :=
  if x i < b then x else x + axis (d := d) i

def quiet (i : Fin d.toNat) (b : ℝ) (f : Space d → Spinor) :=
  ∀ᵐ x ∂volume, x i ∈ Set.Icc b (b+1) → f x = 0

lemma move_ae {p : Space d → Prop} (hp : ∀ᵐ x ∂volume, p x) (i : Fin d.toNat) (b : ℝ) :
    ∀ᵐ x ∂volume, p (close i b x) := by
  have ht := (measurePreserving_add_right (volume : Measure (Space d)) (axis (d := d) i)).quasiMeasurePreserving
  filter_upwards [hp, ht.ae hp] with x hx hx'
  unfold close
  split_ifs <;> assumption

lemma left_meas (i : Fin d.toNat) (b : ℝ) : MeasurableSet {x : Space d | x i < b} :=
  measurableSet_lt (PiLp.continuous_apply 2 _ i).measurable measurable_const

lemma move_L2 {f : Space d → Spinor} (hf : MemLp f 2 volume) (i : Fin d.toNat) (b : ℝ) :
    MemLp (fun x => f (close i b x)) 2 volume := by
  classical
  have he : (fun x => f (close i b x)) =
      {x : Space d | x i < b}.piecewise f (fun x => f (x + axis (d := d) i)) := by
    funext x
    by_cases hx : x i < b <;> simp [close, Set.piecewise, hx]
  rw [he]
  exact MemLp.piecewise (left_meas i b).nullMeasurableSet (hf.restrict _)
    ((hf.comp_measurePreserving (measurePreserving_add_right volume _)).restrict _)

lemma shifted_at (x : Space d) (i : Fin d.toNat) : (x + axis (d := d) i) i = x i + 1 := by
  simp [axis]

lemma shifted_else (x : Space d) (i k : Fin d.toNat) (h : k ≠ i) :
    (x + axis (d := d) i) k = x k := by
  simp [axis, h]

lemma integral_close {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space d → E}
    (hf : Integrable f volume) (hz : ∀ᵐ x ∂volume, x i ∈ Set.Icc b (b+1) → f x = 0) :
    (∫ x, f (close i b x)) = ∫ x, f x := by
  let L := {x : Space d | x i < b}
  let e := axis (d := d) i
  have hL : MeasurableSet L := left_meas _ _
  have ht := measurePreserving_add_right (volume : Measure (Space d)) e
  have he : (fun x => f (close i b x)) =ᵐ[volume]
      fun x => L.indicator f x + Lᶜ.indicator f (x + e) := by
    filter_upwards [ht.quasiMeasurePreserving.ae hz] with x hx
    have hs : (x+e) i = x i + 1 := shifted_at x i
    have hd : (x+e) ∈ Lᶜ ↔ ¬ (x+e) i < b := Iff.rfl
    change f (close i b x) = _
    unfold close
    by_cases hl : x i < b
    · rw [ite_eq_left hl, Set.indicator_of_mem (show x ∈ L from hl), eq_comm, add_eq_left]
      by_cases hr : (x+e) ∈ Lᶜ
      · rw [Set.indicator_of_mem hr]
        exact hx ⟨le_of_not_gt (hd.mp hr), by linarith⟩
      · exact Set.indicator_of_notMem hr _
    · have hr : x+e ∈ Lᶜ := hd.mpr (by linarith)
      rw [ite_eq_right hl, Set.indicator_of_notMem (show x ∉ L from hl),
        Set.indicator_of_mem hr, zero_add]
  have hi : Integrable (fun x => Lᶜ.indicator f (x + e)) volume :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr (hf.indicator hL.compl)).comp_measurePreserving ht)
  rw [integral_congr_ae he, integral_add (hf.indicator hL) hi, integral_add_right_eq_self,
    integral_indicator hL, integral_indicator hL.compl, integral_add_compl hL hf]

end Slab

end HubbardRegion
