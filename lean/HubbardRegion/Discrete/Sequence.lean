-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Estimate

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {d : Dim} {j : ℕ} {X : Type} [AddCommGroup X] [MeasurableSpace X]
  {D : Geometry d X} {B : Set X} {p v q b : ℝ}

structure Datum (X : Type) where
  r : ℝ
  a : ℝ
  mass : ℝ
  vol : ℝ
  kinetic : ℝ
  ρ : X → ℝ
  cells : Set X

def ValidData (D : Geometry d X) (B : Set X) (w : Datum X) :=
  Estimate D B w.r w.a w.mass w.vol w.kinetic w.ρ w.cells

structure Sequence (D : Geometry d X) (B : Set X) (j : ℕ) (w : ℕ → Datum X)
    (p v q : ℝ) : Prop where
  valid : ∀ n, ValidData D B (w n)
  radius : Tendsto (fun n => (w n).r) atTop (𝓝 0)
  alpha : Tendsto (fun n => (w n).a) atTop (𝓝 p)
  mass : Tendsto (fun n => (w n).mass) atTop (𝓝 (j:ℝ))
  volume : Tendsto (fun n => (w n).vol) atTop (𝓝 v)
  energy : Tendsto (fun n => (w n).kinetic) atTop (𝓝 q)
  pos : p ∈ Set.Ioc 0 (HubbardRegion.alpha d)

variable {w : ℕ → Datum X}

lemma Sequence.subseq (h : Sequence D B j w p v q) {k : ℕ → ℕ} (hk : StrictMono k) :
    Sequence D B j (w ∘ k) p v q :=
  ⟨fun n => h.valid (k n),h.radius.comp hk.tendsto_atTop,h.alpha.comp hk.tendsto_atTop,
    h.mass.comp hk.tendsto_atTop,h.volume.comp hk.tendsto_atTop,h.energy.comp hk.tendsto_atTop,h.pos⟩

lemma Sequence.est (h : Sequence D B j w p v q) (n : ℕ) :
    Estimate D B (w n).r (w n).a (w n).mass (w n).vol (w n).kinetic (w n).ρ (w n).cells :=
  h.valid n

lemma Sequence.kinetic_nonneg (h : Sequence D B j w p v q) : 0 ≤ q :=
  ge_of_tendsto h.energy (Eventually.of_forall fun n => (h.est n).kinetic)

lemma Sequence.volume_nonneg (h : Sequence D B j w p v q) : 0 ≤ v :=
  ge_of_tendsto h.volume (Eventually.of_forall fun n => (h.est n).volume)

variable [TopologicalSpace X] [OpensMeasurableSpace X]

structure Setting (D : Geometry d X) (B : Set X) : Prop where
  atlas : ∃ R : ℝ, 0 < R ∧ Growth.Atlas D R
  add : Touch.Additive D
  tests : TestPass D
  norm : Variation.NormRule D 1
  meas : MeasurableSet B
  finite : D.vol B ≠ ⊤

lemma Setting.shifts (h : Setting D B) {u : ℕ → X → Spinor} {r : ℕ → ℝ} {H : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hu : ∀ n, Localized D B (r n) H (u n)) :
    SmallShifts D.vol u := by
  obtain ⟨_,hp,ha⟩ := h.atlas
  exact small_shifts ha hp (by positivity : 0 ≤ d.toNat * (100 * Real.sqrt H))
    hr fun n => (hu n).shift

lemma squeeze_length {s r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ n, |s n| ≤ r n) : Tendsto s atTop (𝓝 0) := by
  have hl := hr.neg
  rw [neg_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr
    (fun n => (abs_le.mp (hs n)).1) (fun n => (abs_le.mp (hs n)).2)

structure DensityLimit (D : Geometry d X) (j : ℕ) (w : ℕ → Datum X) (p q : ℝ) (u : X → Spinor) : Prop where
  mem : MemLp u 2 D.vol
  strong : ∀ᶠ n in atTop, Integrable (w n).ρ D.vol
  limit : Tendsto (fun n => eLpNorm ((w n).ρ - square u) 1 D.vol) atTop (𝓝 0)
  mass : (∫ x, square u x ∂D.vol) = (j:ℝ)
  cost : ∃ dv, RealSobolev D (fun x => Real.sqrt (square u x)) dv ∧
    (∫ x, gradientSq d dv x ∂D.vol) ≤ q / p
  points : ∀ᵐ x ∂D.vol, Tendsto (fun n => (w n).ρ x) atTop (𝓝 (square u x))

variable [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant] [SFinite D.vol]
  [SecondCountableTopology (Lp Spinor 2 D.vol)]

theorem scalar_limit (hd : Setting D B) (h : Sequence D B j w p v q) :
    ∃ (k : ℕ → ℕ) (u : X → Spinor), StrictMono k ∧ DensityLimit D j (w ∘ k) p q u := by
  have hl := h.energy.div h.alpha h.pos.1.ne'
  obtain ⟨H,hH⟩ := hl.bddAbove_range
  obtain ⟨M,hM⟩ := h.mass.bddAbove_range
  choose f s hf he hs ht hb using fun n => (h.est n).scalar H (hH ⟨n,rfl⟩)
  have hm (n) : (∫ x, ‖f n x‖^2 ∂D.vol) = (w n).mass := by
    change (∫ x, square (f n) x ∂D.vol) = _
    rw [he,(h.est n).mass]
  have hi (n a) : increment D (f n) (s n) a ≤ max M H := by
    refine le_trans ?_ ((hb n).trans ((hH ⟨n,rfl⟩).trans (le_max_right _ _)))
    exact Finset.single_le_sum (f := increment D (f n) (s n))
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)
  obtain ⟨k,u,du,hk,hu,hf',hv⟩ := extract_one hd.add hd.tests (fun n => (hf n).mem)
    (fun n => (hf n).meas)
    (fun n => (hm n).trans_le ((hM ⟨n,rfl⟩).trans (le_max_left _ H)))
    hd.meas hd.finite (fun n => (hf n).off) (hd.shifts h.radius hf)
    (squeeze_length h.radius ht) hs hi
  have hsq := strong_square (fun n => (hf (k n)).mem) hu.1 hf'
  simp only [he] at hsq
  have hp := tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (μ := D.vol)
    (f := fun n => (w (k n)).ρ) (g := square u) (by norm_num) hsq
  obtain ⟨l,hk',hl'⟩ := hp.exists_seq_tendsto_ae
  refine ⟨k ∘ l,u,hk.comp hk',hu.1,?_,hsq.comp hk'.tendsto_atTop,?_,?_,hl'⟩
  · filter_upwards with n
    simp only [Function.comp_apply,← he]
    exact (hf _).mem.integrable_norm_pow (p := 2) (by decide)
  · have hm' := Touch.strong_sq hf' (fun n => (hf _).mem) hu.1
    simp only [Function.comp_apply,hm] at hm'
    exact tendsto_nhds_unique hm' (h.mass.comp hk.tendsto_atTop)
  · obtain ⟨dv,hdv,hc⟩ := sobolev_norm hd.norm hu
    refine ⟨dv,hdv,hc.trans ?_⟩
    exact lower_sum (w := fun n a => delta D (f (k n)) (s (k n)) a)
      (fun n a => delta_mem (hf _).mem _ _) (fun a => (hu.2 a).1)
      hv (hl.comp hk.tendsto_atTop) (fun n => hb _)

end Discrete

end HubbardRegion
