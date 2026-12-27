-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Bounds

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Direct

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : ℕ → Field d X j} {G : Field d X j} {e : ℝ}

lemma diagonal {U : Set (Space d)} {B : Set X} (hc : Closure.Chart D U)
    (hr : RellichOn D B) (hf : ∀ n, Competitor D (F n))
    (hb : ∀ n, ∀ᵐ x ∂D.vol, x ∉ B → ∀ i, (F n).value i x = 0)
    (he : Antitone (fun n => energy D (F n))) :
    ∃ (k : ℕ → ℕ) (G : Field d X j), StrictMono k ∧ SobolevTuple D G ∧
      weakSequence D.vol (F ∘ k) G := by
  have hsub (I : Finset (Fin j)) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i ∈ I,
      ∃ u v, H1 D u v ∧ StrongL2 D.vol (fun n => (F (k n)).value i) u ∧
        ∀ a, WeakL2 D.vol (fun n => (F (k n)).grad i a) (v a) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,fun _ hi => by simp at hi⟩
    | @insert i I _ ih =>
      obtain ⟨k,hk,hold⟩ := ih
      let C := max 1 (energy D (F 0) / (alpha d / 2))
      obtain ⟨r,u,v,he',h1,h2,h3⟩ := hr (fun n => (F (k n)).value i)
        (fun n => (F (k n)).grad i) C (fun n => (hf (k n)).1.1 i)
        (fun n => (hb (k n)).mono fun _ h hx => h hx i)
        (fun n => ⟨(unit_mass (hf (k n)).1 i).trans_le (le_max_left _ _),
          fun a => (derivative_bound hc (hf (k n)).1.1 i a).trans
            ((div_le_div_of_nonneg_right (he (Nat.zero_le (k n)))
              (half_pos (alpha_pos d)).le).trans (le_max_right _ _))⟩)
      refine ⟨k ∘ r, hk.comp he', fun b hb' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl|hb'
      · exact ⟨u,v,h1,h2,h3⟩
      obtain ⟨u',v',hm,hs,hw⟩ := hold b hb'
      exact ⟨u',v',hm,Tendsto.comp hs he'.tendsto_atTop,
        fun a g hg => (hw a g hg).comp he'.tendsto_atTop⟩
  obtain ⟨k,hk,h⟩ := hsub Finset.univ
  choose u v hv hs hw using fun i => h i (Finset.mem_univ i)
  exact ⟨k,⟨u,v⟩,hk,hv,fun i => ⟨hs i,hw i⟩⟩

theorem attained_torus {l : Period} (hr : RellichOn (periodic d l) Set.univ)
    (hne : ∃ F : Field d (Torus d l) j, Competitor (periodic d l) F) :
    Attained (periodic d l) j := by
  have hc := Closure.chart_periodic d l
  obtain ⟨U, hU, he⟩ := least_energy (D := periodic d l) (fun G : Field d _ j =>
      Competitor (periodic d l) G) (fun _ h => h) hne (Closure.closed_chart hc)
    (fun S hs hanti => by
      obtain ⟨k,G,hk,hg,hw⟩ := diagonal hc hr hs
        (fun _ => Eventually.of_forall fun x hx => absurd (Set.mem_univ x) hx) hanti
      exact ⟨k,G,hk,hg,hw,id⟩)
  exact ⟨U,hU,he⟩

theorem attained_box {M : ℝ} (hr : RellichOn (whole d) (euclidCube d M))
    (hne : ∃ F, boxClass d j M F) :
    ∃ F, boxClass d j M F ∧ energy (whole d) F = boxCost d j M := by
  refine least_energy (boxClass d j M) (fun _ h => h.1) hne
    (Closure.closed_chart Closure.chart_whole) ?_
  intro S hs hanti
  have hz (n) : ∀ᵐ x ∂(whole d).vol, x ∉ euclidCube d M → ∀ i, (S n).value i x = 0 :=
    (hs n).2.mono fun _ hx hn => zero_off_phase (S n) (fun hm => hn (hx hm))
  obtain ⟨k,G,hk,hg,hw⟩ := diagonal Closure.chart_whole hr (fun n => (hs n).1) hz hanti
  exact ⟨k,G,hk,hg,hw,confined_limit (S := S ∘ k) (fun n => hs (k n)) hw⟩

end Direct

end HubbardRegion
