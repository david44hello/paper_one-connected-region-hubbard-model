-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.CostLimit
public import HubbardRegion.Contact.Identify
public import HubbardRegion.Contact.RadialLimit
public import HubbardRegion.Contact.Compact
public import HubbardRegion.Contact.Holes
public import HubbardRegion.Contact.Minimal

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Growth Variation
variable {R r : ℝ} {U : Set (Space d)} {u : X → ℝ}
  {du : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

structure RadialProfile (φ : Space d → ℝ) (ν : Space d) (β : ℝ)
    (G : Field d (Space d) j) : Prop where
  sobolev : SobolevTuple (whole d) G
  rank : RankOne (whole d) G
  modulus : ramp φ ν β =ᵐ[volume] magnitude G
  derivative : ∀ᵐ x ∂volume, 0 < ramp φ ν β x → ∀ i a,
    G.grad i a x = (rampGrad φ ν β a x / ramp φ ν β x) • G.value i x

def Converges (S : ℕ → Field d (Space d) j) (G : Field d (Space d) j) : Prop :=
  ∀ i, StrongL2 volume (fun n => (S n).value i) (G.value i) ∧
    ∀ a, StrongL2 volume (fun n => (S n).grad i a) (G.grad i a)

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
  {ν : Space d} {β Λ : ℝ} {s : ℕ → ℝ}

theorem extract_radial [NeZero j] (hd : Atlas D R) (hφ : InteriorTest (Metric.ball 0 2) φ)
    (hn : ∀ x, 0 ≤ φ x) (hmin : MinimalInside D F Λ)
    (hβ : 0 < β) (hs : Tendsto s atTop (𝓝[>] 0)) (hpos : ∀ n, 0 < s n)
    (hr : ∀ n, 2*s n ≤ R) (hprof : ScalarProfile D F 0 ν β) :
    ∃ (k : ℕ → ℕ) (G : Field d (Space d) j), StrictMono k ∧ RadialProfile φ ν β G ∧
      Converges (fun n => focus D F φ (s (k n))) G := by
  let Y := fun n => focus D F φ (s n)
  have hf (n) := focus_cost hd hφ hmin (hpos n) (hr n)
  have hfield (n) : SobolevTuple (whole d) (Y n) ∧ RankOne (whole d) (Y n) :=
    ⟨(hf n).1,(hf n).2.1⟩
  have hsup (n) : ∀ᵐ x ∂volume, x ∉ tsupport φ → ∀ i, (Y n).value i x = 0 := by
    refine Eventually.of_forall fun x hx i => ?_
    rw [show (Y n).value i x = _ from zoom_value D F (χ := φ) (hpos n) i x,
      image_eq_zero_of_notMem_tsupport hx,zero_smul]
  obtain ⟨hm,hc⟩ := focus_limits hφ hn hβ hs hpos hprof Λ
  obtain ⟨M,hM⟩ := hm.bddAbove_range
  obtain ⟨C,hC⟩ := hc.bddAbove_range
  have hcost (n) : kinetic (whole d) (Y n) ≤ scalarBound D F φ Λ (s n) := (hf n).2.2
  obtain ⟨k,G,hk,hg,hw⟩ := compact_fields (S := Y) (M := max M C) hφ.2.1.isCompact
    (fun n => (hfield n).1) hsup (fun n => (hM (Set.mem_range_self n)).trans (le_max_left _ _))
    (fun n => (hcost n).trans ((hC (Set.mem_range_self n)).trans (le_max_right _ _)))
  have he := identify_modulus hφ hn (hs.comp hk.tendsto_atTop) (fun n => hpos (k n)) hprof
    (G := G) hw
  have ht := sharp_limit (G := G) (S := Y ∘ k) (c := fun n => scalarBound D F φ Λ (s (k n)))
    (fun n => hfield (k n)) hg hw (ramp_sobolev hφ.1 hφ.2.1 hn hβ ν) he
    (fun n => hcost (k n)) (hc.comp hk.tendsto_atTop)
  exact ⟨k,G,hk,⟨hg,ht.1,he,ht.2.1⟩,fun i => ⟨(hw i).1,ht.2.2 i⟩⟩

end Contact

end HubbardRegion
