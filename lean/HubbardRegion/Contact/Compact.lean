-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Pieces.RellichCube
public import HubbardRegion.Existence.Bounds

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

lemma local_diagonal {B : Set X} {M : ℝ} {F : ℕ → Field d X j}
    (hr : RellichOn D B) (hf : ∀ n, SobolevTuple D (F n))
    (hb : ∀ n, ∀ᵐ x ∂D.vol, x ∉ B → ∀ i, (F n).value i x = 0)
    (hm : ∀ n i, (∫ x, ‖(F n).value i x‖^2 ∂D.vol) ≤ M)
    (hg : ∀ n i a, (∫ x, ‖(F n).grad i a x‖^2 ∂D.vol) ≤ M / (alpha d / 2)) :
    ∃ (k : ℕ → ℕ) (G : Field d X j), StrictMono k ∧ SobolevTuple D G ∧
      weakSequence D.vol (F ∘ k) G := by
  have hsub (I : Finset (Fin j)) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i ∈ I,
      ∃ u v, H1 D u v ∧ StrongL2 D.vol (fun n => (F (k n)).value i) u ∧
        ∀ a, WeakL2 D.vol (fun n => (F (k n)).grad i a) (v a) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,fun _ hi => by simp at hi⟩
    | @insert i I _ ih =>
      obtain ⟨k,hk,hold⟩ := ih
      let C := max M (M / (alpha d / 2))
      obtain ⟨r,u,v,he',h1,h2,h3⟩ := hr (fun n => (F (k n)).value i)
        (fun n => (F (k n)).grad i) C (fun n => (hf (k n)) i)
        (fun n => (hb (k n)).mono fun _ h hx => h hx i)
        (fun n => ⟨(hm (k n) i).trans (le_max_left _ _),
          fun a => (hg (k n) i a).trans (le_max_right _ _)⟩)
      refine ⟨k ∘ r, hk.comp he', fun b hb' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl|hb'
      · exact ⟨u,v,h1,h2,h3⟩
      obtain ⟨u',v',hm,hs,hw⟩ := hold b hb'
      exact ⟨u',v',hm,Tendsto.comp hs he'.tendsto_atTop,
        fun a g hg => (hw a g hg).comp he'.tendsto_atTop⟩
  obtain ⟨k,hk,h⟩ := hsub Finset.univ
  choose u v hv hs hw using fun i => h i (Finset.mem_univ i)
  exact ⟨k,⟨u,v⟩,hk,hv,fun i => ⟨hs i,hw i⟩⟩


theorem compact_fields {B : Set (Space d)} (hB : IsCompact B)
    {M : ℝ} {S : ℕ → Field d (Space d) j}
    (hf : ∀ n, SobolevTuple (whole d) (S n))
    (hb : ∀ n, ∀ᵐ x ∂volume, x ∉ B → ∀ i, (S n).value i x = 0)
    (hm : ∀ n, (∫ x, density (S n) x) ≤ M)
    (hk : ∀ n, kinetic (whole d) (S n) ≤ M) :
    ∃ (k : ℕ → ℕ) (G : Field d (Space d) j), StrictMono k ∧ SobolevTuple (whole d) G ∧
      weakSequence volume (S ∘ k) G := by
  refine local_diagonal (M := M) (Pieces.compact_rellich hB) hf hb ?_ ?_
  · intro n i
    exact (integral_mono ((hf n i).1.integrable_norm_pow (p := 2) (by decide))
      (show Integrable (density (S n)) (whole d).vol from
        integrable_finsetSum _ fun k _ => (hf n k).1.integrable_norm_pow (p := 2) (by decide)) (fun x =>
        Finset.single_le_sum (f := fun i => ‖(S n).value i x‖^2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i))).trans (hm n)
  · intro n i a
    rw [le_div_iff₀ (half_pos (alpha_pos d)),mul_comm,← integral_const_mul]
    have he := integral_mono ((((hf n i).2 a).1.integrable_norm_pow (p := 2) (by decide)).const_mul
      (alpha d / 2)) (integrable_cost (hf n)) (fun x => Direct.coercive (S n) x i a)
    rw [← Direct.kinetic_eq chart_whole (hf n)] at he
    exact he.trans (hk n)

end Contact

end HubbardRegion
