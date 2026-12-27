-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Profile
public import HubbardRegion.Variation.Regularity
public import HubbardRegion.Smooth.Result
public import HubbardRegion.Gram.Bound

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open Contact Variation Growth

def EveryContact {d : Dim} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    (D : Geometry d X) (j : ℕ) : Prop :=
  ∀ F : Field d X j, Minimizes D F → ∀ (p ν : Space d) (ρ : ℝ),
    D.cover p ∈ support D F → ‖ν‖ = 1 → 0 < ρ →
    Disjoint (localBall D (p+ρ • ν) ρ) (support D F) → AtContact D F p ν

/-- The stronger contact estimate is independent of any choice of
eigenbasis. The proof only uses the scalar contraction comparisons. -/
theorem contact_from_regularity (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hreg : RegularityEstimates d j) (hh : HalfSpaceLimit d) :
    EveryContact (whole d) j ∧ ∀ l, EveryContact (periodic d l) j := by
  let : NeZero j := ⟨by omega⟩
  constructor
  · let : IsLocallyFiniteMeasure (whole d).vol := by
      change IsLocallyFiniteMeasure (volume : Measure (Space d))
      infer_instance
    intro F hf p ν ρ hp hν hρ hd
    have hf' : wholeOrBox d j F := Or.inl hf
    exact contact (whole_atlas d) one_pos (norm_rule_whole d j) hreg.1.1 hreg.1.2
      hh hf' (inside_whole hf') hp hν hρ hd
  · intro l F hf p ν ρ hp hν hρ hd
    let : IsFiniteMeasure (periodic d l).vol :=
      ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
    exact contact (torus_atlas d l) (lt_min one_pos (div_pos l.property (by norm_num)))
      (norm_rule_periodic d l j) (hreg.2 l).1 (hreg.2 l).2 hh hf
      (inside_of_min hf le_rfl) hp hν hρ hd

theorem lemma_2_7_of_regularity (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hreg : RegularityEstimates d j) (hh : HalfSpaceLimit d) :
    ContactLimit (whole d) j (fun _ => True) ∧
      ∀ l : Period, ContactLimit (periodic d l) j (fun r => r < l.val / 4) := by
  obtain ⟨hw,ht⟩ := contact_from_regularity d j hj hreg hh
  exact ⟨fun F _ hf _ p ν ρ hp hν hρ _ => hw F hf p ν ρ hp hν hρ,
    fun l F _ hf _ p ν ρ hp hν hρ _ => ht l F hf p ν ρ hp hν hρ⟩

theorem section_two_of_scalar_inputs (d : Dim) (hh : HalfSpaceLimit d)
    (hprod : ProductRule (whole d)) (hper : ∀ l, ProductRule (periodic d l))
    (hmean : ∀ j : ℕ, 1 ≤ j → WeakMean (whole d) j (boxCost d j 1) 1 ∧
      ∀ l, WeakMean (periodic d l) j (cost (periodic d l) j) (min 1 (l.val/4))) :
    SectionTwo d := by
  refine ⟨hh,fun j hj => ?_⟩
  obtain ⟨hr,he⟩ := regularity_and_existence d j hj hprod (hmean j hj).1
    (fun l => ⟨hper l,(hmean j hj).2 l⟩)
  exact ⟨⟨Ortho.lemma_2_1 _ _,fun _ => Ortho.lemma_2_1 _ _⟩, hr,lemma_2_4 d j,he,
    lemma_2_7_of_regularity d j hj hr hh,proposition_2_8 d j hj⟩

end HubbardRegion
