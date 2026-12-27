-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Balance

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

open Variation Ortho Contact Radial HubbardSurface.Sec1
variable {Λ K V C c : ℝ} {u : X → ℝ}

open Closure
variable {U : Set (Space d)} {χ : X → ℝ} {dχ : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c' C' μ : ℝ}

def Regular (D : Geometry d X) (G : Field d X j) (c V : ℝ) :=
  Seed D G c ∧ (∀ᵐ x ∂D.vol, magnitude G x ≤ V) ∧ UniformBounds D G V c

def LocalRegular (d : Dim) (c V : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (∀ F : Field d (Space d) j, Minimizes (whole d) F → Regular (whole d) F c V) ∧
    ∀ l : Period, 4 ≤ l.val → Refill (periodic d l) j →
      ∀ T : Field d (Torus d l) j, Minimizes (periodic d l) T → Regular (periodic d l) T c V

lemma atlas_torus_one (d : Dim) {l : Period} (hl : 4 ≤ l.val) : Atlas (periodic d l) 1 := by
  simpa only [min_eq_left (show 1 ≤ l.val/4 by linarith)] using torus_atlas d l

theorem local_regular (hB : Bounds d c' C') : ∃ c V, 0 < c ∧ 0 < V ∧ LocalRegular d c V := by
  let Λ := cost (whole d) 1
  let C := meanConst d Λ
  have hC : 0 < C := meanConst_pos _ _
  obtain ⟨K,_,ht⟩ := uniform_trim d
  obtain ⟨L,_,hL⟩ := unit_cut d
  obtain ⟨c,hc⟩ := small_exists d K Λ hC
  let V := amplitude d L C Λ
  have hv : 0 < V := amplitude_pos d L (one_nonneg d) hC
  let b := seedConst d C c V
  refine ⟨b,max Λ V,seed_pos d hC hc.1 hv,lt_max_of_lt_right hv,?_⟩
  intro j hj
  letI : NeZero j := ⟨by omega⟩
  have aux {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
      [T2Space Y] {E : Geometry d Y} {F : Field d Y j} (hA : Atlas E 1)
      (hf : Minimizes E F) (hi : Increment E j)
      (hm : Stable E F Λ → ∃ v, Mean E F C v) : Regular E F b (max Λ V) := by
    have hh := stable hf hi
    obtain ⟨v,hv'⟩ := hm hh
    have hb := amplitude_bound hB hA hh hv' hC hL
    have hs := uniform_seed hh hA ht hc hC hv' hv hb
    have hx : ∀ᵐ x ∂E.vol, magnitude F x ≤ max Λ V := hv'.ae.mono fun x hx =>
      hx.symm.trans_le ((hb x).trans (le_max_right _ _))
    exact ⟨hs,hx,fun p he _ => ⟨fun i => (eigenvalue_bound hf hi he i).trans (le_max_left _ _),
      hx,hs⟩⟩
  exact ⟨fun F hf => aux (whole_atlas d) hf (whole_increment d j) mean_whole,
    fun l hl hi T ht => aux (atlas_torus_one d hl) ht hi.increment (mean_torus hl)⟩

end Size

end HubbardRegion
