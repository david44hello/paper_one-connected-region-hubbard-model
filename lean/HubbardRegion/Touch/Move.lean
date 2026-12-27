-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Fibre
public import HubbardRegion.Gram.Bound

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

variable [AddCommGroup X] [TopologicalSpace X] [BorelSpace X] [IsTopologicalAddGroup X]
  [D.vol.IsAddRightInvariant]

lemma shifted_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E} (ha : MeasurableSet A) (hb : MeasurableSet B) (hab : Disjoint A B)
    (t : X) (hf : Integrable f D.vol) (hz : ∀ᵐ x ∂D.vol, x ∉ A ∪ B → f x = 0)
    (hg : ∀ᵐ x ∂D.vol, g x = A.indicator f x + B.indicator f (x+t)) :
    (∫ x, g x ∂D.vol) = ∫ x, f x ∂D.vol := by
  have hi : Integrable (fun x => B.indicator f (x+t)) D.vol :=
    ((measurePreserving_add_right D.vol t).integrable_comp_emb
      (Homeomorph.addRight t).measurableEmbedding).mpr (hf.indicator hb)
  rw [integral_congr_ae hg, integral_add (hf.indicator ha) hi,
    integral_add_right_eq_self (B.indicator f) t,← integral_add (hf.indicator ha) (hf.indicator hb)]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  by_cases h : x ∈ A
  · simp [h,Set.disjoint_left.mp hab h]
  by_cases h' : x ∈ B
  · simp [h,h']
  simp [h,h',hx (by simp [h,h'])]

theorem assemble_minimizes (hd : Atlas D R) (hR : 0 < R) (h : Additive D)
    (ha : IsClosed A) (hb : IsClosed B) (hab : Disjoint A B)
    (hv : Nearest D A B v) (hf : Minimizes D F) (he : phase F =ᵐ[D.vol] A ∪ B)
    (V : Rotation) : Minimizes D (assemble F A B (D.cover v) V) := by
  let t := D.cover v
  let T := assemble F A B t V
  have has := part_h1 hd hR ha hb hab hf.1.1.1 he
  have hbs := part_h1 hd hR hb ha hab.symm hf.1.1.1 (by rw [Set.union_comm]; exact he)
  have ht : SobolevTuple D T := plus_h1 has (transform_h1 _ (moved_h1 h v hbs))
  have hz := zero_outside hd hf.1.1.1 he
  have hnull : D.vol (A ∩ (fun x => x + t) ⁻¹' B) = 0 := nearest_disjoint hd h ha hb hv
  have hn : ∀ᵐ x ∂D.vol, ¬(x ∈ A ∧ x+t ∈ B) := by
    rw [ae_iff]
    simpa using! hnull
  have mp := (measurePreserving_add_right D.vol t).quasiMeasurePreserving
  have hr : RankOne D T := by
    filter_upwards [hf.1.1.2.2,mp.ae hf.1.1.2.2,hn] with x hx hy hh
    exact assemble_rank V hx hy hh
  have hp : phase T =ᵐ[D.vol] A ∪ (fun x => x+t) ⁻¹' B := by
    filter_upwards [he,mp.ae he,hn] with x hx hy hh
    exact propext (assemble_phase V (F := F) (Iff.of_eq hx) (Iff.of_eq hy) hh)
  have hvol : D.vol (phase T) = D.vol (phase F) := by
    rw [measure_congr hp,measure_union₀' ha.measurableSet.nullMeasurableSet hnull,
      measure_preimage_add_right, measure_congr he,measure_union hab hb.measurableSet]
  have hgram : gram D T = 1 := by
    rw [← hf.1.1.2.1]
    ext i k
    exact shifted_integral ha.measurableSet hb.measurableSet hab t
      (pairing (hf.1.1.1 i).1 (hf.1.1.1 k).1)
      (hz.mono fun x hx hh => by simp [(hx hh).1])
      (hn.mono fun _ hx => assemble_pair F V i k hx)
  obtain ⟨_,hu,_⟩ := hd.around 0
  have hk : kinetic D T = kinetic D F := by
    rw [Direct.kinetic_eq hu.chart ht,Direct.kinetic_eq hu.chart hf.1.1.1]
    exact shifted_integral ha.measurableSet hb.measurableSet hab t (integrable_cost hf.1.1.1)
      (hz.mono fun x hx hh => by simp [kineticDensity,project,(hx hh).2])
      (hn.mono fun _ hx => assemble_kinetic F V hx)
  refine ⟨competitor_iff.mpr ⟨⟨ht,hgram,hr⟩,hvol.trans_ne hf.1.2.1⟩,?_⟩
  change energy D T = _
  rw [← hf.2,energy,energy,hvol,hk]

end Touch

end HubbardRegion
