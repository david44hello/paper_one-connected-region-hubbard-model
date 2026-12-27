-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Occupation

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {d : Dim} {j : ℕ} {X : Type} [AddCommGroup X] [MeasurableSpace X]
  {D : Geometry d X} {B : Set X} {p v q b : ℝ}
variable {w : ℕ → Datum X} {u : X → Spinor}

structure Selected (D : Geometry d X) (B : Set X) (j : ℕ) (w : ℕ → Datum X)
    (p q : ℝ) (u : X → Spinor) (U : ℕ → Fin j → X → Spinor) (s : ℕ → ℝ) (H : ℝ) : Prop where
  frames : ∀ n, Selection D B (w n).r H (U n) (s n)
  upper : ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 (alpha d * (q/p))) ∧
    ∀ n, total D (stencil D (U n) (s n)) ≤ z n
  out : Tendsto (fun n => outside D (positive u)ᶜ (U n)) atTop (𝓝 0)

theorem select_limit (hw : Sequence D B j w p v q) (h : DensityLimit D j w p q u) :
    ∃ (k : ℕ → ℕ) (U : ℕ → Fin j → X → Spinor) (s : ℕ → ℝ) (H : ℝ),
      StrictMono k ∧ Selected D B j (w ∘ k) p q u U s H := by
  let A := (positive u)ᶜ
  let c := fun n => ∫ x in A, (w n).ρ x ∂D.vol
  have hc (n) : 0 ≤ c n := by
    obtain ⟨f,_,_,he,_⟩ := (hw.est n).scalar _ le_rfl
    unfold c
    rw [← he]
    exact integral_nonneg fun _ => sq_nonneg _
  obtain ⟨T,hT,ht,hl⟩ := gentle_rate hc (outside_limit h)
  let δ := fun n => |(j:ℝ) - (w n).mass|
  have hδ : Tendsto δ atTop (𝓝 0) := by simpa [δ] using (hw.mass.const_sub (j:ℝ)).abs
  let β := fun n => ((w n).kinetic + T n * c n) / (1-δ n)
  have hβ : Tendsto β atTop (𝓝 q) := by
    simpa [β,Pi.div_def] using (hw.energy.add hl).div (hδ.const_sub 1) (by norm_num)
  have ha := hβ.div hw.alpha hw.pos.1.ne'
  obtain ⟨H,hH⟩ := ha.bddAbove_range
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hδ.eventually_lt_const zero_lt_one)
  let k := fun n => n + N
  have hk : StrictMono k := fun _ _ hh => Nat.add_lt_add_right hh N
  have hpos (n) : δ (k n) ∈ Set.Ico (0:ℝ) 1 := ⟨abs_nonneg _,hN _ (Nat.le_add_left _ _)⟩
  have he (n) : (w (k n)).kinetic + T (k n) * c (k n) ≤ (1-δ (k n)) * β (k n) :=
    (mul_div_cancel₀ _ (sub_pos.mpr (hpos n).2).ne').symm.le
  have hm (n) : (j:ℝ) - δ (k n) ≤ (w (k n)).mass := by
    unfold δ
    linarith only [le_abs_self ((j:ℝ) - (w (k n)).mass)]
  choose U s hU hs hout using fun n => (hw.est (k n)).choose j A
    (δ (k n)) (T (k n)) (β (k n)) H (hpos n) (hm n) (hT _).le (he n) (hH ⟨_,rfl⟩)
  refine ⟨k,U,s,H,hk,hU,⟨_,(ha.const_mul (alpha d)).comp hk.tendsto_atTop,hs⟩,?_⟩
  have hh := (ht.mul hβ).comp hk.tendsto_atTop
  rw [zero_mul] at hh
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hh
  exact (le_inv_mul_iff₀ (hT _)).mpr (hout n)

end Discrete
end HubbardRegion
