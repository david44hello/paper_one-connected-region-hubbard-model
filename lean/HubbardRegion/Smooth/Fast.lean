-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Series
public import HubbardRegion.Smooth.Retract

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

abbrev Index (d : Dim) (j : ℕ) := Fin j × Option (Fin d.toNat)

def component (F : Field d X j) (i : Index d j) : X → Spinor :=
  match i.2 with
  | none => F.value i.1
  | some a => F.grad i.1 a

lemma component_lp (h : SobolevTuple D F) (i : Index d j) :
    MemLp (component F i) 2 D.vol := by
  rcases i with ⟨i,_|a⟩
  · exact (h i).1
  · exact ((h i).2 a).1

def values (F : Field d X j) (x : X) : Fibre j := fun i => F.value i x
def direction (F : Field d X j) (a : Fin d.toNat) (x : X) : Fibre j := fun i => F.grad i a x

structure Fast (S : ℕ → Field d X j) (F : Field d X j) (b : X → ℝ) (x : X) : Prop where
  nonneg : 0 ≤ b x
  base : ∀ i, ‖component F i x‖ ≤ b x
  bound : ∀ n i, ‖component (S n) i x‖ ≤ b x
  speed : ∀ i (n : ℕ), ((n:ℝ)+1) * ‖component (S n) i x - component F i x‖ ≤ b x
  limit : ∀ i, Tendsto (fun n : ℕ => ((n:ℝ)+1) * ‖component (S n) i x - component F i x‖)
    atTop (𝓝 0)

omit [MeasurableSpace X] in
lemma Fast.pointwise {S : ℕ → Field d X j} {b : X → ℝ} {x : X} (h : Fast S F b x)
    (i : Index d j) : Tendsto (fun n => component (S n) i x) atTop (𝓝 (component F i x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (h.limit i)
  exact le_mul_of_one_le_left (norm_nonneg _) (by simp)

lemma fast_approx [TopologicalSpace X] (hd : SmoothDensity D j) (hf : SobolevTuple D F) :
    ∃ (S : ℕ → Field d X j) (b : X → ℝ), MemLp b 2 D.vol ∧
      (∀ n, ClassicalField D (S n) ∧ SobolevTuple D (S n)) ∧
      ∀ᵐ x ∂D.vol, Fast S F b x := by
  obtain ⟨U,hU,hlim⟩ := hd F hf
  let g := fun i n => component (U n) i - component F i
  have hl (i) : Tendsto (fun n => eLpNorm (g i n) 2 D.vol) atTop (𝓝 0) := by
    rcases i with ⟨i,_|a⟩
    · exact (hlim i).1
    · exact (hlim i).2 a
  obtain ⟨k,b,hb,hg⟩ := select_fast (g := g) (fun i n =>
    (component_lp (hU n).2 i).sub (component_lp hf i)) hl
  let c := fun x => ∑ i, ‖component F i x‖
  have hc : MemLp c 2 D.vol := memLp_finsetSum _ fun i _ => (component_lp hf i).norm
  refine ⟨U ∘ k,fun x => ‖b x‖ + c x,hb.norm.add hc,fun n => hU _,?_⟩
  filter_upwards [hg] with x hx
  have hfac (i) : ‖component F i x‖ ≤ c x :=
    Finset.single_le_sum (f := fun i => ‖component F i x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  have hn : 0 ≤ c x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle : b x ≤ ‖b x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
  refine ⟨by positivity, fun i => (hfac i).trans (le_add_of_nonneg_left (norm_nonneg _)),
    ?_, fun i n => (hx.1 i n).trans (hle.trans (le_add_of_nonneg_right hn)), hx.2⟩
  intro n i
  refine (norm_le_norm_sub_add (component (U (k n)) i x) (component F i x)).trans
    (add_le_add ?_ (hfac i))
  exact (le_mul_of_one_le_left (norm_nonneg _) (by simp : 1 ≤ (n:ℝ)+1)).trans
    ((hx.1 i n).trans hle)

end Smooth

end HubbardRegion
