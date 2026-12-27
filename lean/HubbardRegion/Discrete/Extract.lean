-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Derivative

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → Spinor}
  {f g : ℕ → X → Spinor} {B : Set X} {C : ℝ}

open Pieces
variable {d : Dim} {D : Geometry d X} {φ : ℕ → Space d → ℝ} {ψ : Space d → ℝ}

variable [AddCommGroup X] [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant]
  [SFinite D.vol] [SecondCountableTopology (Lp Spinor 2 D.vol)]
  {s : ℕ → ℝ}

theorem extract_one (ha : Touch.Additive D) (hd : TestPass D)
    (hf : ∀ n, MemLp (f n) 2 D.vol) (hm : ∀ n, Measurable (f n))
    (hb : ∀ n, (∫ x, ‖f n x‖^2 ∂D.vol) ≤ C)
    (hB : MeasurableSet B) (hK : D.vol B ≠ ⊤) (hz : ∀ n x, x ∉ B → f n x = 0)
    (ht : SmallShifts D.vol f) (hs : Tendsto s atTop (𝓝 0)) (hn : ∀ n, s n ≠ 0)
    (hl : ∀ n a, increment D (f n) (s n) a ≤ C) :
    ∃ (k : ℕ → ℕ) (u : X → Spinor) (v : Fin d.toNat → X → Spinor),
      StrictMono k ∧ H1 D u v ∧ StrongL2 D.vol (f ∘ k) u ∧
      ∀ a, WeakL2 D.vol (fun n => delta D (f (k n)) (s (k n)) a) (v a) := by
  obtain ⟨r,u,hr,hu,hs'⟩ := translate_compact hf hm hb hB hK hz ht
  let w := fun n a => delta D (f n) (s n) a
  have hw (n a) : MemLp (w n a) 2 D.vol := delta_mem (hf n) _ _
  have hdiag (I : Finset (Fin d.toNat)) :
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ a ∈ I, ∃ v, MemLp v 2 D.vol ∧
        WeakL2 D.vol (fun n => w (r (k n)) a) v := by
    induction I using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,fun _ h => by simp at h⟩
    | @insert a I _ ih =>
      obtain ⟨k,hk,hk'⟩ := ih
      obtain ⟨b,v,hb',hv,hw'⟩ := weak_subseq (G := fun n => w (r (k n)) a)
        (fun n => hw _ _) (fun n => hl _ _)
      refine ⟨k ∘ b,hk.comp hb',fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ⟨v,hv,hw'⟩
      obtain ⟨v',hv',hw''⟩ := hk' i hi
      exact ⟨v',hv',fun z h => (hw'' z h).comp hb'.tendsto_atTop⟩
  obtain ⟨k,hk,hv⟩ := hdiag Finset.univ
  choose v hv hw' using fun i => hv i (Finset.mem_univ i)
  have ht' : StrongL2 D.vol (f ∘ (r ∘ k)) u := Tendsto.comp hs' hk.tendsto_atTop
  refine ⟨r ∘ k,u,v,hr.comp hk,⟨hu,fun i => ⟨hv i,?_⟩⟩,ht',hw'⟩
  have bound (z : X → Spinor) (hm : MemLp z 2 D.vol) (he : (∫ x, ‖z x‖^2 ∂D.vol) ≤ C) :
      lpNorm z 2 D.vol ≤ Real.sqrt C := by
    rw [← Real.sqrt_sq (lpNorm_nonneg (f := z) (p := 2) (μ := D.vol)),lp_square hm]
    exact Real.sqrt_le_sqrt he
  exact weak_difference ha hd (fun n => hf (r (k n))) hu
    (Touch.strong_weak ht' (fun n => hf _) hu)
    (fun n => bound _ (hf _) (hb _)) i (hs.comp (hr.comp hk).tendsto_atTop)
    (fun n => hn _) (hv i) (hw' i) (fun n => bound _ (hw _ _) (hl _ _))


variable {j : ℕ}

def stencil (D : Geometry d X) (U : Fin j → X → Spinor) (r : ℝ) : Field d X j where
  value := U
  grad i a := delta D (U i) r a

theorem extract (ha : Touch.Additive D) (hd : TestPass D) {U : ℕ → Fin j → X → Spinor}
    (hf : ∀ n i, MemLp (U n i) 2 D.vol) (hm : ∀ n i, Measurable (U n i))
    (hb : ∀ n i, (∫ x, ‖U n i x‖^2 ∂D.vol) ≤ C)
    (hB : MeasurableSet B) (hK : D.vol B ≠ ⊤) (hz : ∀ n i x, x ∉ B → U n i x = 0)
    (ht : ∀ i, SmallShifts D.vol (fun n => U n i)) (hs : Tendsto s atTop (𝓝 0))
    (hn : ∀ n, s n ≠ 0) (hl : ∀ n i a, increment D (U n i) (s n) a ≤ C) :
    ∃ (k : ℕ → ℕ) (G : Field d X j), StrictMono k ∧ SobolevTuple D G ∧
      weakSequence D.vol (fun n => stencil D (U (k n)) (s (k n))) G := by
  have hsub (I : Finset (Fin j)) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i ∈ I,
      ∃ u v, H1 D u v ∧ StrongL2 D.vol (fun n => U (k n) i) u ∧
        ∀ a, WeakL2 D.vol (fun n => delta D (U (k n) i) (s (k n)) a) (v a) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,fun _ hi => by simp at hi⟩
    | @insert i I _ ih =>
      obtain ⟨k,hk,hold⟩ := ih
      have ht' : SmallShifts D.vol (fun n => U (k n) i) := by
        intro ε hε
        obtain ⟨T,h₁,h₂,h₃,h₄⟩ := ht i ε hε
        exact ⟨T,h₁,h₂,h₃,hk.tendsto_atTop.eventually h₄⟩
      obtain ⟨r,u,v,hr,h₁,h₂,h₃⟩ := extract_one (f := fun n => U (k n) i) ha hd
        (fun n => hf _ _) (fun n => hm _ _) (fun n => hb _ _) hB hK (fun n => hz _ _)
        ht' (hs.comp hk.tendsto_atTop) (fun _ => hn _) (fun _ a => hl _ _ a)
      refine ⟨k ∘ r,hk.comp hr,fun b hb' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl|hb'
      · exact ⟨u,v,h₁,h₂,h₃⟩
      obtain ⟨u',v',h₁',h₂',h₃'⟩ := hold b hb'
      exact ⟨u',v',h₁',Tendsto.comp h₂' hr.tendsto_atTop,
        fun a g hg => (h₃' a g hg).comp hr.tendsto_atTop⟩
  obtain ⟨k,hk,h⟩ := hsub Finset.univ
  choose u v hv hs' hw using fun i => h i (Finset.mem_univ i)
  exact ⟨k,⟨u,v⟩,hk,hv,fun i => ⟨hs' i,hw i⟩⟩

end Discrete
end HubbardRegion
