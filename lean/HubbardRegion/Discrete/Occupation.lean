-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Sequence
public import HubbardRegion.Pieces.EnergyLimitSets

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

def positive (u : X → Spinor) := {x | 0 < square u x}

omit [AddCommGroup X] in
lemma DensityLimit.meas (h : DensityLimit D j w p q u) :
    NullMeasurableSet (positive u) D.vol :=
  (h.mem.aestronglyMeasurable.aemeasurable.norm.pow_const 2).nullMeasurableSet_preimage
    measurableSet_Ioi

omit [AddCommGroup X] in
lemma DensityLimit.subseq (h : DensityLimit D j w p q u) {k : ℕ → ℕ} (hk : StrictMono k) :
    DensityLimit D j (w ∘ k) p q u :=
  ⟨h.mem,hk.tendsto_atTop.eventually h.strong,h.limit.comp hk.tendsto_atTop,h.mass,h.cost,
    h.points.mono (fun _ hx => hx.comp hk.tendsto_atTop)⟩

lemma eventually_occupied (hw : Sequence D B j w p v q) (h : DensityLimit D j w p q u) :
    ∀ᵐ x ∂D.vol, x ∈ positive u → ∀ᶠ n in atTop, x ∈ (w n).cells := by
  filter_upwards [h.points] with x hx hp
  filter_upwards [hx.eventually_const_lt (show 0 < square u x from hp)] with n hn
  by_contra h'
  exact hn.ne' ((hw.est n).zero x h')

lemma volume_limit (hw : Sequence D B j w p v q) :
    Tendsto (fun n => D.vol (w n).cells) atTop (𝓝 (ENNReal.ofReal v)) := by
  simp_rw [fun n => (hw.est n).measure]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hw.volume

lemma volume_lower (hw : Sequence D B j w p v q) (h : DensityLimit D j w p q u) :
    D.vol (positive u) ≤ ENNReal.ofReal v := by
  let A : ℕ → Set X := fun n => {x | ∀ k ≥ n, x ∈ (w k).cells}
  have hm : Monotone A := fun _ _ hn _ hx k hk => hx k (hn.trans hk)
  have he : D.vol (⋃ n, A n) ≤ ENNReal.ofReal v := by
    apply le_of_tendsto_of_tendsto (tendsto_measure_iUnion_atTop hm) (volume_limit hw)
    exact Eventually.of_forall fun n => measure_mono (fun _ hx => hx _ le_rfl)
  refine le_trans (measure_mono_ae ?_) he
  filter_upwards [eventually_occupied hw h] with x hx hu
  exact Set.mem_iUnion.mpr (eventually_atTop.mp (hx hu))

omit [AddCommGroup X] in
lemma outside_limit (h : DensityLimit D j w p q u) :
    Tendsto (fun n => ∫ x in (positive u)ᶜ, (w n).ρ x ∂D.vol) atTop (𝓝 0) := by
  have hz : (∫ x in (positive u)ᶜ, square u x ∂D.vol) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem₀ h.meas.compl] with x hx
    exact le_antisymm (not_lt.mp hx) (sq_nonneg _)
  rw [← hz]
  refine tendsto_integral_of_L1' _ (h.strong.mono fun n hn => hn.integrableOn) ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.limit
    (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)

lemma gentle_rate {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (h : Tendsto a atTop (𝓝 0)) :
    ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧ Tendsto (fun n => (T n)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n => T n * a n) atTop (𝓝 0) := by
  let b := fun n => Real.sqrt (a n + 1/((n:ℝ)+1))
  have ht : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (h.add tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
  have hp (n) : 0 < b n := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (ha n) (by positivity))
  refine ⟨fun n => (b n)⁻¹,fun n => inv_pos.mpr (hp n),by simpa using ht,?_⟩
  refine squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (hp n).le) (ha n)) (fun n => ?_) ht
  rw [inv_mul_le_iff₀ (hp n),← sq]
  unfold b
  rw [Real.sq_sqrt (add_nonneg (ha n) (by positivity))]
  exact le_add_of_nonneg_right (by positivity)

end Discrete

end HubbardRegion
