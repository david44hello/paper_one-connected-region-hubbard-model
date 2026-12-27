-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Smooth-cutoff localization and H¹₀ approximation pattern adapted from
-- HubbardRegion/Closed/Stampacchia.lean, in turn adapted under Apache License 2.0 from
-- https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2
module

public import HubbardRegion.Existence.Tools
public import HubbardRegion.Closed.Charts
public import HubbardRegion.Closed.Scalar

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

section TupleAlgebra

variable {κ : Type} [Fintype κ]

private def tupleSq (w : κ → ℝ) : ℝ := ∑ k, w k ^ 2

private def tupleMag (w : κ → ℝ) : ℝ := Real.sqrt (tupleSq w)

private def denomEps (ε : ℝ) (w : κ → ℝ) : ℝ := Real.sqrt (ε ^ 2 + tupleSq w)

private def magEps (ε : ℝ) (w : κ → ℝ) : ℝ := denomEps ε w - ε

private def coeffEps (ε : ℝ) (w : κ → ℝ) (k : κ) : ℝ := w k / denomEps ε w

private lemma tupleSq_nonneg (w : κ → ℝ) : 0 ≤ tupleSq w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sq_le_tupleSq (w : κ → ℝ) (k : κ) : w k ^ 2 ≤ tupleSq w :=
  Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

private lemma tupleSq_eq_zero_iff (w : κ → ℝ) : tupleSq w = 0 ↔ ∀ k, w k = 0 := by
  rw [tupleSq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

private lemma sq_tupleMag (w : κ → ℝ) : tupleMag w ^ 2 = tupleSq w :=
  Real.sq_sqrt (tupleSq_nonneg w)

private lemma tupleMag_nonneg (w : κ → ℝ) : 0 ≤ tupleMag w :=
  Real.sqrt_nonneg _

private lemma tupleMag_le_sum_abs (w : κ → ℝ) : tupleMag w ≤ ∑ k, |w k| := by
  have hS : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : tupleSq w ≤ (∑ k, |w k|) ^ 2 := by
    calc
      tupleSq w = ∑ k, |w k| * |w k| :=
        Finset.sum_congr rfl fun k _ => by rw [← sq_abs, sq]
      _ ≤ ∑ k, |w k| * (∑ j, |w j|) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun j => |w j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
      _ = (∑ k, |w k|) ^ 2 := by rw [← Finset.sum_mul, sq]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hS)

private lemma denomEps_nonneg (ε : ℝ) (w : κ → ℝ) : 0 ≤ denomEps ε w :=
  Real.sqrt_nonneg _

private lemma denomEps_pos {ε : ℝ} (hε : 0 < ε) (w : κ → ℝ) : 0 < denomEps ε w :=
  Real.sqrt_pos.mpr (by have := tupleSq_nonneg w; positivity)

private lemma denomEps_zero_eps (w : κ → ℝ) : denomEps 0 w = tupleMag w := by
  simp [denomEps, tupleMag]

private lemma magEps_zero_vec {ε : ℝ} (hε : 0 ≤ ε) : magEps ε (fun _ : κ => 0) = 0 := by
  simp [magEps, denomEps, tupleSq, Real.sqrt_sq hε]

private lemma abs_le_denomEps (ε : ℝ) (w : κ → ℝ) (k : κ) : |w k| ≤ denomEps ε w := by
  calc
    |w k| = Real.sqrt (w k ^ 2) := (Real.sqrt_sq_eq_abs (w k)).symm
    _ ≤ Real.sqrt (ε ^ 2 + tupleSq w) :=
      Real.sqrt_le_sqrt ((sq_le_tupleSq w k).trans (le_add_of_nonneg_left (sq_nonneg ε)))

private lemma abs_coeffEps_le_one (ε : ℝ) (w : κ → ℝ) (k : κ) : |coeffEps ε w k| ≤ 1 := by
  rw [coeffEps, abs_div, abs_of_nonneg (denomEps_nonneg ε w)]
  by_cases h : denomEps ε w = 0
  · simp [h]
  · have hpos : 0 < denomEps ε w := lt_of_le_of_ne (denomEps_nonneg ε w) (Ne.symm h)
    exact (div_le_one hpos).mpr (abs_le_denomEps ε w k)

private lemma norm_coeffEps_le_one (ε : ℝ) (w : κ → ℝ) (k : κ) : ‖coeffEps ε w k‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact abs_coeffEps_le_one ε w k

private lemma abs_magEps_sub_le (ε : ℝ) (w₁ w₂ : κ → ℝ) :
    |magEps ε w₁ - magEps ε w₂| ≤ ∑ k, |w₁ k - w₂ k| := by
  let D₁ := denomEps ε w₁
  let D₂ := denomEps ε w₂
  have hD₁ : 0 ≤ D₁ := denomEps_nonneg ε w₁
  have hD₂ : 0 ≤ D₂ := denomEps_nonneg ε w₂
  have hsub : magEps ε w₁ - magEps ε w₂ = D₁ - D₂ := by
    dsimp [magEps, D₁, D₂]; ring
  rw [hsub]
  by_cases hsum : D₁ + D₂ = 0
  · have h1 : D₁ = 0 := by linarith
    have h2 : D₂ = 0 := by linarith
    rw [h1, h2, sub_self, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · have hpos : 0 < D₁ + D₂ := lt_of_le_of_ne (add_nonneg hD₁ hD₂) (Ne.symm hsum)
    apply le_of_mul_le_mul_right _ hpos
    have hsq1 : D₁ ^ 2 = ε ^ 2 + tupleSq w₁ :=
      Real.sq_sqrt (add_nonneg (sq_nonneg ε) (tupleSq_nonneg w₁))
    have hsq2 : D₂ ^ 2 = ε ^ 2 + tupleSq w₂ :=
      Real.sq_sqrt (add_nonneg (sq_nonneg ε) (tupleSq_nonneg w₂))
    have hdiff : (D₁ - D₂) * (D₁ + D₂) = ∑ k, (w₁ k - w₂ k) * (w₁ k + w₂ k) := by
      calc
        (D₁ - D₂) * (D₁ + D₂) = D₁ ^ 2 - D₂ ^ 2 := by ring
        _ = tupleSq w₁ - tupleSq w₂ := by linarith
        _ = ∑ k, (w₁ k ^ 2 - w₂ k ^ 2) := by simp [tupleSq, Finset.sum_sub_distrib]
        _ = ∑ k, (w₁ k - w₂ k) * (w₁ k + w₂ k) :=
          Finset.sum_congr rfl fun k _ => by ring
    calc
      |D₁ - D₂| * (D₁ + D₂) = |(D₁ - D₂) * (D₁ + D₂)| := by
        rw [abs_mul, abs_of_pos hpos]
      _ = |∑ k, (w₁ k - w₂ k) * (w₁ k + w₂ k)| := by rw [hdiff]
      _ ≤ ∑ k, |(w₁ k - w₂ k) * (w₁ k + w₂ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |w₁ k - w₂ k| * (D₁ + D₂) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (abs_add_le _ _).trans
          (add_le_add (abs_le_denomEps ε w₁ k) (abs_le_denomEps ε w₂ k))
      _ = (∑ k, |w₁ k - w₂ k|) * (D₁ + D₂) := (Finset.sum_mul _ _ _).symm

private lemma abs_magEps_le_sum_abs {ε : ℝ} (hε : 0 ≤ ε) (w : κ → ℝ) :
    |magEps ε w| ≤ ∑ k, |w k| := by
  simpa [magEps_zero_vec (κ := κ) hε] using abs_magEps_sub_le ε w (fun _ => 0)

private lemma abs_magEps_sub_tupleMag_le {ε : ℝ} (hε : 0 ≤ ε) (w : κ → ℝ) :
    |magEps ε w - tupleMag w| ≤ tupleMag w := by
  have hM : 0 ≤ tupleMag w := tupleMag_nonneg w
  have hlow : 0 ≤ magEps ε w := by
    rw [magEps, sub_nonneg]
    calc
      ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε).symm
      _ ≤ Real.sqrt (ε ^ 2 + tupleSq w) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (tupleSq_nonneg w))
  have hhigh : magEps ε w ≤ tupleMag w := by
    rw [magEps, sub_le_iff_le_add']
    have hsq : ε ^ 2 + tupleSq w ≤ (ε + tupleMag w) ^ 2 := by
      have hm2 : tupleMag w ^ 2 = tupleSq w := Real.sq_sqrt (tupleSq_nonneg w)
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg hε hM))
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end TupleAlgebra

section TupleSobolev

private lemma aestronglyMeasurable_finsetSum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_eLpNorm_finsetSum_zero {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) {f : ι → ℕ → α → E}
    (hf : ∀ i ∈ s, Tendsto (fun n => eLpNorm (f i n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ i ∈ s, f i n x) 2 μ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hsum := (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    have heq : (fun x => ∑ j ∈ insert i s, f j n x) =
        f i n + (fun x => ∑ j ∈ s, f j n x) := by
      funext x
      exact Finset.sum_insert his
    rw [heq]
    exact eLpNorm_add_le (by norm_num)

private lemma tendsto_eLpNorm_of_norm_le_sum {α κ F E : Type*} [MeasurableSpace α] [Fintype κ]
    [NormedAddCommGroup F] [NormedAddCommGroup E] {μ : Measure α}
    {g : ℕ → α → F} {f : κ → ℕ → α → E}
    (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hfm : ∀ k n, AEStronglyMeasurable (f k n) μ)
    (hbound : ∀ n x, ‖g n x‖ ≤ ∑ k : κ, ‖f k n x‖)
    (hf : ∀ k : κ, Tendsto (fun n => eLpNorm (f k n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0) := by
  have hfn : ∀ k : κ, Tendsto (fun n => eLpNorm (fun x => ‖f k n x‖) 2 μ) atTop (𝓝 0) := by
    intro k
    refine (hf k).congr fun n => ?_
    exact (eLpNorm_norm (f k n) (hfm k n)).symm
  have hsum := tendsto_eLpNorm_finsetSum_zero Finset.univ (fun k _ => hfn k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  exact eLpNorm_mono_real (hg n) (hbound n)

private lemma aestronglyMeasurable_denomEps {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {κ : Type} [Fintype κ] (ε : ℝ) {u : κ → α → ℝ}
    (hu : ∀ k, AEStronglyMeasurable (u k) μ) :
    AEStronglyMeasurable (fun x => denomEps ε (fun k => u k x)) μ := by
  have hsq : AEStronglyMeasurable (fun x => tupleSq (fun k => u k x)) μ :=
    aestronglyMeasurable_finsetSum Finset.univ fun k _ => (hu k).pow 2
  exact Real.continuous_sqrt.comp_aestronglyMeasurable (aestronglyMeasurable_const.add hsq)

private lemma aestronglyMeasurable_magEps {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {κ : Type} [Fintype κ] (ε : ℝ) {u : κ → α → ℝ}
    (hu : ∀ k, AEStronglyMeasurable (u k) μ) :
    AEStronglyMeasurable (fun x => magEps ε (fun k => u k x)) μ :=
  (aestronglyMeasurable_denomEps ε hu).sub aestronglyMeasurable_const

private lemma aestronglyMeasurable_coeffEps {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {κ : Type} [Fintype κ] (ε : ℝ) {u : κ → α → ℝ}
    (hu : ∀ k, AEStronglyMeasurable (u k) μ) (k : κ) :
    AEStronglyMeasurable (fun x => coeffEps ε (fun j => u j x) k) μ := by
  have hden := aestronglyMeasurable_denomEps ε hu
  have hmul := ((hu k).aemeasurable.mul hden.aemeasurable.inv).aestronglyMeasurable
  exact hmul.congr (Eventually.of_forall fun x => by simp [coeffEps, div_eq_mul_inv])

private lemma test_magEps {n : ℕ} {D : Set (OAI.Bernoulli.Space n)} {κ : Type} [Fintype κ]
    {ε : ℝ} (hε : 0 < ε) {f : κ → OAI.Bernoulli.Space n → ℝ}
    (hf : ∀ k, OAI.Bernoulli.Test D (f k)) :
    OAI.Bernoulli.Test D (fun x => magEps ε (fun k => f k x)) := by
  let q : OAI.Bernoulli.Space n → ℝ := fun x => ε ^ 2 + ∑ k, f k x ^ 2
  have hq_diff : ContDiff ℝ ∞ q :=
    contDiff_const.add (ContDiff.sum fun k _ => (hf k).1.pow 2)
  have hq_ne : ∀ x, q x ≠ 0 := fun x => (by
    have hnn : 0 ≤ ∑ k, f k x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [q]; positivity : 0 < q x).ne'
  have hcd : ContDiff ℝ ∞ (fun x => magEps ε (fun k => f k x)) :=
    (hq_diff.sqrt hq_ne).sub contDiff_const
  let K : Set (OAI.Bernoulli.Space n) := ⋃ k : κ, tsupport (f k)
  have hKc : IsCompact K := isCompact_iUnion fun k => (hf k).2.1.isCompact
  have hKD : K ⊆ D := Set.iUnion_subset fun k => (hf k).2.2
  have hzero : ∀ x ∉ K, magEps ε (fun k => f k x) = 0 := by
    intro x hx
    have hfk : (fun k => f k x) = fun _ => 0 := by
      funext k
      exact image_eq_zero_of_notMem_tsupport fun hk => hx (Set.mem_iUnion.mpr ⟨k, hk⟩)
    rw [hfk, magEps_zero_vec hε.le]
  refine ⟨hcd, HasCompactSupport.intro hKc hzero, ?_⟩
  refine (closure_minimal ?_ hKc.isClosed).trans hKD
  intro x hx
  by_contra hxK
  exact hx (hzero x hxK)

private lemma gradient_magEps {n : ℕ} {D : Set (OAI.Bernoulli.Space n)} {κ : Type} [Fintype κ]
    {ε : ℝ} (hε : 0 < ε) {f : κ → OAI.Bernoulli.Space n → ℝ}
    (hf : ∀ k, OAI.Bernoulli.Test D (f k)) (x : OAI.Bernoulli.Space n) :
    gradient (fun y => magEps ε (fun k => f k y)) x =
      ∑ k, coeffEps ε (fun j => f j x) k • gradient (f k) x := by
  have hdf : ∀ k : κ, HasFDerivAt (f k) (fderiv ℝ (f k) x) x :=
    fun k => ((hf k).1.differentiable (by simp) x).hasFDerivAt
  have hdsq : ∀ k : κ,
      HasFDerivAt (fun y => f k y ^ 2) (f k x • fderiv ℝ (f k) x + f k x • fderiv ℝ (f k) x) x := by
    intro k
    have heq : (fun y => f k y ^ 2) = fun y => f k y * f k y := by funext y; ring
    rw [heq]
    exact (hdf k).mul (hdf k)
  have hdq : HasFDerivAt (fun y => ε ^ 2 + tupleSq (fun k => f k y))
      (0 + ∑ k : κ, (f k x • fderiv ℝ (f k) x + f k x • fderiv ℝ (f k) x)) x := by
    dsimp only [tupleSq]
    exact (hasFDerivAt_const (ε ^ 2) x).add (HasFDerivAt.fun_sum fun k _ => hdsq k)
  have hqne : ε ^ 2 + tupleSq (fun k => f k x) ≠ 0 := by
    have hnn := tupleSq_nonneg (fun k => f k x)
    positivity
  have hdψ := (hdq.sqrt hqne).sub (hasFDerivAt_const ε x)
  change HasFDerivAt (fun y => magEps ε (fun k => f k y)) _ x at hdψ
  apply ext_inner_right ℝ
  intro h
  rw [inner_gradient_left, hdψ.fderiv]
  simp only [sub_zero, zero_add, smul_apply, sum_apply, add_apply, smul_eq_mul,
    sum_inner, real_inner_smul_left, inner_gradient_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (1 / (2 * denomEps ε (fun j => f j x))) *
      (f k x * (fderiv ℝ (f k) x) h + f k x * (fderiv ℝ (f k) x) h) =
    (f k x / denomEps ε (fun j => f j x)) * (fderiv ℝ (f k) x) h
  rw [one_div, mul_inv, div_eq_mul_inv]
  ring

private lemma exists_joint_subseq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {κ : Type} [Fintype κ] {f : κ → ℕ → α → ℝ} {u : κ → α → ℝ}
    (hf : ∀ k, Tendsto (fun n => eLpNorm (f k n - u k) 2 μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, ∀ k : κ, Tendsto (fun n => f k (ns n) x) atTop (𝓝 (u k x)) := by
  classical
  have hS : ∀ S : Finset κ, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, ∀ k ∈ S, Tendsto (fun n => f k (ns n) x) atTop (𝓝 (u k x)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, Eventually.of_forall fun _ _ hk => by simp at hk⟩
    | @insert k S _ ih =>
      obtain ⟨ns, hns, hlim⟩ := ih
      have ht := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (μ := μ)
        (f := fun n => f k n) (g := u k) (by norm_num) (hf k)
      obtain ⟨r, hr, he⟩ := (ht.comp hns.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨ns ∘ r, hns.comp hr, ?_⟩
      filter_upwards [hlim, he] with x hx hxk
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hxk
      · exact (hx j hj).comp hr.tendsto_atTop
  obtain ⟨ns, hns, hlim⟩ := hS Finset.univ
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hlim] with x hx k
  exact hx k (Finset.mem_univ k)

private lemma memLp_tupleMag {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {κ : Type} [Fintype κ] {u : κ → α → ℝ} (hu : ∀ k, MemLp (u k) 2 μ) :
    MemLp (fun x => tupleMag (fun k => u k x)) 2 μ := by
  have hsum : MemLp (fun x => ∑ k : κ, ‖u k x‖) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ => (hu k).norm
  have hmeas : AEStronglyMeasurable (fun x => tupleMag (fun k => u k x)) μ := by
    simpa only [denomEps_zero_eps] using
      aestronglyMeasurable_denomEps (μ := μ) 0 fun k => (hu k).aestronglyMeasurable
  refine hsum.mono hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (tupleMag_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  simpa only [Real.norm_eq_abs] using tupleMag_le_sum_abs (fun k => u k x)

private lemma memLp_coeffEps_sum {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {κ : Type} [Fintype κ] (ε : ℝ) {u : κ → α → ℝ} {V : κ → α → E}
    (hu : ∀ k, MemLp (u k) 2 μ) (hV : ∀ k, MemLp (V k) 2 μ) :
    MemLp (fun x => ∑ k : κ, coeffEps ε (fun j => u j x) k • V k x) 2 μ := by
  refine memLp_finsetSum Finset.univ fun k _ => ?_
  have hc : MemLp (fun x => coeffEps ε (fun j => u j x) k) ∞ μ :=
    memLp_top_of_bound
      (aestronglyMeasurable_coeffEps ε (fun j => (hu j).aestronglyMeasurable) k) 1
      (Eventually.of_forall fun x => norm_coeffEps_le_one ε _ k)
  exact hc.smul (hV k)

private lemma h10_magEps {n : ℕ} {D : Set (OAI.Bernoulli.Space n)} (hD : IsOpen D)
    {κ : Type} [Fintype κ] {ε : ℝ} (hε : 0 < ε)
    {u : κ → OAI.Bernoulli.Space n → ℝ}
    {V : κ → OAI.Bernoulli.Space n → OAI.Bernoulli.Space n}
    (hu : ∀ k, OAI.Bernoulli.H10 D (u k) (V k)) :
    OAI.Bernoulli.H10 D (fun x => magEps ε (fun k => u k x))
      (fun x => ∑ k, coeffEps ε (fun j => u j x) k • V k x) := by
  let _ := hD
  let μ := volume.restrict D
  choose f₀ hf₀ hfu₀ hfV₀ using fun k => OAI.Bernoulli.SobolevCalculus.H10_sequence (hu k)
  obtain ⟨ns, hns, hpoint⟩ := exists_joint_subseq (μ := μ) hfu₀
  let f : κ → ℕ → OAI.Bernoulli.Space n → ℝ := fun k m => f₀ k (ns m)
  have hf : ∀ k m, OAI.Bernoulli.Test D (f k m) := fun k m => hf₀ k (ns m)
  have hfu : ∀ k, Tendsto (fun m => eLpNorm (f k m - u k) 2 μ) atTop (𝓝 0) :=
    fun k => (hfu₀ k).comp hns.tendsto_atTop
  have hfV : ∀ k, Tendsto (fun m => eLpNorm (gradient (f k m) - V k) 2 μ) atTop (𝓝 0) :=
    fun k => (hfV₀ k).comp hns.tendsto_atTop
  have hmem_u : MemLp (fun x => magEps ε (fun k => u k x)) 2 μ := by
    have hsum : MemLp (fun x => ∑ k : κ, ‖u k x‖) 2 μ :=
      memLp_finsetSum Finset.univ fun k _ => (hu k).1.1.norm
    refine hsum.mono (aestronglyMeasurable_magEps ε fun k => (hu k).1.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using abs_magEps_le_sum_abs hε.le (fun k => u k x)
  have hmem_G : MemLp (fun x => ∑ k : κ, coeffEps ε (fun j => u j x) k • V k x) 2 μ :=
    memLp_coeffEps_sum ε (fun k => (hu k).1.1) (fun k => (hu k).1.2.1)
  have hseq : ∀ m, OAI.Bernoulli.H10 D (fun x => magEps ε (fun k => f k m x))
      (fun x => ∑ k, coeffEps ε (fun j => f j m x) k • gradient (f k m) x) := by
    intro m
    have ht := (test_magEps hε fun k => hf k m).h10
    have hgrad : gradient (fun x => magEps ε (fun k => f k m x)) =
        fun x => ∑ k, coeffEps ε (fun j => f j m x) k • gradient (f k m) x :=
      funext (gradient_magEps hε fun k => hf k m)
    rwa [hgrad] at ht
  apply OAI.Bernoulli.SobolevCalculus.h10_of_strong hmem_u hmem_G hseq
  · refine tendsto_eLpNorm_of_norm_le_sum (f := fun k m => f k m - u k)
      (fun m => (aestronglyMeasurable_magEps ε fun k => (hf k m).memLp.aestronglyMeasurable).sub
        hmem_u.aestronglyMeasurable)
      (fun k m => ((hf k m).memLp.sub (hu k).1.1).aestronglyMeasurable)
      (fun m x => ?_) hfu
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      abs_magEps_sub_le ε (fun k => f k m x) (fun k => u k x)
  · have hterm : ∀ k : κ, Tendsto (fun m => eLpNorm
        (fun x => coeffEps ε (fun j => f j m x) k • gradient (f k m) x -
          coeffEps ε (fun j => u j x) k • V k x) 2 μ) atTop (𝓝 0) := by
      intro k
      refine OAI.Bernoulli.SobolevCalculus.bounded_smul_strong
        (fun m => aestronglyMeasurable_coeffEps ε (fun j => (hf j m).memLp.aestronglyMeasurable) k)
        (aestronglyMeasurable_coeffEps ε (fun j => (hu j).1.1.aestronglyMeasurable) k)
        (fun m => (hf k m).memLp_gradient) (hu k).1.2.1 (by norm_num : (0 : ℝ) ≤ 1)
        (fun m => Eventually.of_forall fun x => norm_coeffEps_le_one ε _ k)
        (Eventually.of_forall fun x => norm_coeffEps_le_one ε _ k)
        ?_ (hfV k)
      filter_upwards [hpoint] with x hx
      have hden : Tendsto (fun m => denomEps ε (fun j => f j m x)) atTop
          (𝓝 (denomEps ε (fun j => u j x))) := by
        have hsq : Tendsto (fun m => tupleSq (fun j => f j m x)) atTop
            (𝓝 (tupleSq (fun j => u j x))) :=
          tendsto_finsetSum Finset.univ fun j _ => (hx j).pow 2
        exact Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add hsq)
      exact (hx k).div hden (denomEps_pos hε _).ne'
    have hsum := tendsto_eLpNorm_finsetSum_zero Finset.univ fun k _ => hterm k
    refine hsum.congr fun m => ?_
    congr 1
    funext x
    simp [Pi.sub_apply, Finset.sum_sub_distrib]

private lemma h10_tupleMag {n : ℕ} {D : Set (OAI.Bernoulli.Space n)} (hD : IsOpen D)
    {κ : Type} [Fintype κ]
    {u : κ → OAI.Bernoulli.Space n → ℝ}
    {V : κ → OAI.Bernoulli.Space n → OAI.Bernoulli.Space n}
    (hu : ∀ k, OAI.Bernoulli.H10 D (u k) (V k)) :
    OAI.Bernoulli.H10 D (fun x => tupleMag (fun k => u k x))
      (fun x => ∑ k, coeffEps 0 (fun j => u j x) k • V k x) := by
  let μ := volume.restrict D
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hε_pos : ∀ m, 0 < ε m := fun m => by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem_M : MemLp (fun x => tupleMag (fun k => u k x)) 2 μ :=
    memLp_tupleMag fun k => (hu k).1.1
  have hmem_G : MemLp (fun x => ∑ k : κ, coeffEps 0 (fun j => u j x) k • V k x) 2 μ :=
    memLp_coeffEps_sum 0 (fun k => (hu k).1.1) (fun k => (hu k).1.2.1)
  apply OAI.Bernoulli.SobolevCalculus.h10_of_strong hmem_M hmem_G
    (fun m => h10_magEps hD (hε_pos m) hu)
  · refine OAI.Bernoulli.SobolevCalculus.tendsto_eLpNorm_zero_of_dominated
      (fun m => (aestronglyMeasurable_magEps (ε m) fun k => (hu k).1.1.aestronglyMeasurable).sub
        hmem_M.aestronglyMeasurable)
      hmem_M
      (fun m => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (tupleMag_nonneg _)]
      exact abs_magEps_sub_tupleMag_le (hε_pos m).le (fun k => u k x)
    · simp only [Pi.sub_apply]
      have hden : Tendsto (fun m => denomEps (ε m) (fun k => u k x)) atTop
          (𝓝 (tupleMag (fun k => u k x))) := by
        have harg : Tendsto (fun m => (ε m) ^ 2 + tupleSq (fun k => u k x)) atTop
            (𝓝 (0 ^ 2 + tupleSq (fun k => u k x))) :=
          (hε_lim.pow 2).add tendsto_const_nhds
        simpa only [denomEps, tupleMag, zero_pow (by norm_num : 2 ≠ 0), zero_add] using harg.sqrt
      have hlim := (hden.sub hε_lim).sub_const (tupleMag (fun k => u k x))
      simpa only [magEps, sub_zero, sub_self] using hlim
  · have hterm : ∀ k : κ, Tendsto (fun m => eLpNorm
        (fun x => (coeffEps (ε m) (fun j => u j x) k - coeffEps 0 (fun j => u j x) k) • V k x)
        2 μ) atTop (𝓝 0) := by
      intro k
      refine OAI.Bernoulli.SobolevCalculus.bounded_smul_tendsto
        (fun m => aestronglyMeasurable_coeffEps (ε m) (fun j => (hu j).1.1.aestronglyMeasurable) k)
        (aestronglyMeasurable_coeffEps 0 (fun j => (hu j).1.1.aestronglyMeasurable) k)
        (hu k).1.2.1 (by norm_num : (0 : ℝ) ≤ 1)
        (fun m => Eventually.of_forall fun x => norm_coeffEps_le_one (ε m) _ k)
        (Eventually.of_forall fun x => norm_coeffEps_le_one 0 _ k)
        (Eventually.of_forall fun x => ?_)
      by_cases hM : tupleMag (fun j => u j x) = 0
      · have hsq0 : tupleSq (fun j => u j x) = 0 := by
          rw [← sq_tupleMag, hM, zero_pow (by norm_num)]
        have huk : u k x = 0 := (tupleSq_eq_zero_iff _).mp hsq0 k
        simp [coeffEps, huk]
      · have hden : Tendsto (fun m => denomEps (ε m) (fun j => u j x)) atTop
            (𝓝 (denomEps 0 (fun j => u j x))) := by
          have harg : Tendsto (fun m => (ε m) ^ 2 + tupleSq (fun j => u j x)) atTop
              (𝓝 (0 ^ 2 + tupleSq (fun j => u j x))) :=
            (hε_lim.pow 2).add tendsto_const_nhds
          exact harg.sqrt
        exact tendsto_const_nhds.div hden (by rwa [denomEps_zero_eps])
    have hsum := tendsto_eLpNorm_finsetSum_zero Finset.univ fun k _ => hterm k
    refine hsum.congr fun m => ?_
    congr 1
    funext x
    simp [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma h1_tupleMag {n : ℕ} {D : Set (OAI.Bernoulli.Space n)} (hD : IsOpen D)
    {κ : Type} [Fintype κ]
    {u : κ → OAI.Bernoulli.Space n → ℝ}
    {V : κ → OAI.Bernoulli.Space n → OAI.Bernoulli.Space n}
    (hu : ∀ k, OAI.Bernoulli.H1 D (u k) (V k)) :
    OAI.Bernoulli.H1 D (fun x => tupleMag (fun k => u k x))
      (fun x => ∑ k, coeffEps 0 (fun j => u j x) k • V k x) := by
  refine ⟨memLp_tupleMag fun k => (hu k).1,
    memLp_coeffEps_sum 0 (fun k => (hu k).1) (fun k => (hu k).2.1), ?_⟩
  intro φ hφ h
  obtain ⟨χ, hχd, hχc, hχs, hχ1, _⟩ := OAI.Bernoulli.exists_cutoff hφ.2.1.isCompact hD hφ.2.2
  have hχ : OAI.Bernoulli.Test D χ := ⟨hχd, hχc, hχs⟩
  have hh := h10_tupleMag hD fun k => OAI.Bernoulli.SobolevDensity.h10_mul_test (hu k) hD hχ
  have hc1 (x) (hx : x ∈ tsupport φ) : χ x = 1 := hχ1.self_of_nhdsSet x hx
  have hcG (x) (hx : x ∈ tsupport φ) : gradient χ x = 0 := by
    have heq : χ =ᶠ[𝓝 x] fun _ => 1 := hχ1.filter_mono (nhds_le_nhdsSet hx)
    rw [heq.gradient_eq]
    exact gradient_const x 1
  have hφK : OAI.Bernoulli.Test (tsupport φ) φ := ⟨hφ.1, hφ.2.1, Set.Subset.rfl⟩
  calc
    (∫ x in D, tupleMag (fun k => u k x) * (fderiv ℝ φ x) h) =
        ∫ x in D, tupleMag (fun k => χ x * u k x) * (fderiv ℝ φ x) h := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        by_cases hx : x ∈ tsupport φ
        · simp [hc1 x hx]
        · rw [hφK.fderiv_eq_zero_outside hx]
          simp
    _ = -(∫ x in D,
        inner ℝ (∑ k, coeffEps 0 (fun j => χ x * u j x) k •
          (χ x • V k x + u k x • gradient χ x)) h * φ x) := hh.1.2.2 φ hφ h
    _ = -(∫ x in D, inner ℝ (∑ k, coeffEps 0 (fun j => u j x) k • V k x) h * φ x) := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        by_cases hx : x ∈ tsupport φ
        · simp [hc1 x hx, hcG x hx]
        · rw [hφK.eq_zero_outside hx]
          simp

end TupleSobolev

private lemma space_sum_apply {d : Dim} {ι : Type*} (s : Finset ι)
    (g : ι → Space d) (a : Fin d.toNat) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => simp [Finset.sum_insert his, ih]

theorem magnitude_chain (d : Dim) (j : ℕ) (F : Field d (Space d) j)
    (hs : SobolevTuple (whole d) F) :
    ∃ du, RealSobolev (whole d) (magnitude F) du ∧
      (∀ᵐ x ∂volume, ∀ a, magnitude F x * du a x =
        ∑ i, ⟪F.value i x, F.grad i a x⟫_ℝ) ∧
      (∀ᵐ x ∂volume, x ∉ phase F → ∀ a, du a x = 0) := by
  let e := stdOrthonormalBasis ℝ Spinor
  let κ := Fin j × Fin (Module.finrank ℝ Spinor)
  let u : κ → Space d → ℝ := fun p x => ⟪e p.2, F.value p.1 x⟫_ℝ
  let V : κ → Space d → Space d := fun p => Closure.scalarGrad F p.1 (e p.2)
  have hint : InteriorH1 Set.univ F := Closure.lift_interior Closure.chart_whole hs
  have hu : ∀ p : κ, OAI.Bernoulli.H1 Set.univ (u p) (V p) :=
    fun p => Closure.scalar_h1 hint p.1 (e p.2)
  have hM_eq : (fun x => tupleMag (fun p : κ => u p x)) = magnitude F := by
    funext x
    have hsq : tupleSq (fun p : κ => u p x) = density F x := by
      dsimp only [tupleSq, density, u]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact e.sum_sq_inner_right (F.value i x)
    rw [tupleMag, magnitude, hsq]
  let du : Fin d.toNat → Space d → ℝ :=
    fun a x => (∑ i, ⟪F.value i x, F.grad i a x⟫_ℝ) / magnitude F x
  have hG_coord : ∀ x (a : Fin d.toNat),
      (∑ p : κ, coeffEps 0 (fun q => u q x) p • V p x) a = du a x := by
    intro x a
    have hmag : denomEps 0 (fun q : κ => u q x) = magnitude F x := by
      rw [denomEps_zero_eps]
      exact congrFun hM_eq x
    rw [space_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, coeffEps, hmag, V,
      Closure.scalarGrad, div_mul_eq_mul_div, ← Finset.sum_div]
    dsimp only [du, u]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      ∑ b, ⟪e b, F.value i x⟫_ℝ * ⟪e b, F.grad i a x⟫_ℝ =
          ∑ b, ⟪F.value i x, e b⟫_ℝ * ⟪e b, F.grad i a x⟫_ℝ :=
        Finset.sum_congr rfl fun b _ => by rw [real_inner_comm (e b)]
      _ = ⟪F.value i x, F.grad i a x⟫_ℝ := e.sum_inner_mul_inner (F.value i x) (F.grad i a x)
  have hH1 := h1_tupleMag (D := (Set.univ : Set (Space d))) isOpen_univ hu
  rw [hM_eq] at hH1
  have hG_eq : (fun x => ∑ p : κ, coeffEps 0 (fun q => u q x) p • V p x) =
      fun x => WithLp.toLp 2 (fun a => du a x) := by
    funext x
    ext a
    exact hG_coord x a
  rw [hG_eq] at hH1
  have hzero_off : ∀ x, x ∉ phase F → density F x = 0 := by
    intro x hx
    exact le_antisymm (not_lt.mp hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨du, ?_, ?_, ?_⟩
  · refine ⟨by simpa [whole] using hH1.1, fun a => ⟨?_, ?_⟩⟩
    · have hm : MemLp (fun x => WithLp.toLp 2 (fun b => du b x)) 2 volume := by
        simpa using hH1.2.1
      exact (memLp_piLp_iff.mp hm) a
    · intro φ hφc hφs
      have hφ : OAI.Bernoulli.Test Set.univ φ := ⟨hφc, hφs, Set.subset_univ _⟩
      have hw := hH1.2.2 φ hφ (axis (d := d) a)
      have hinner : ∀ x,
          inner ℝ (WithLp.toLp 2 (fun b => du b x)) (axis (d := d) a) = du a x := by
        intro x
        simp [axis, EuclideanSpace.inner_single_right]
      simp only [Measure.restrict_univ, hinner] at hw
      dsimp only [whole]
      have hw' := congrArg Neg.neg hw
      simp only [neg_neg] at hw'
      calc
        (∫ x, φ x * du a x) = ∫ x, du a x * φ x :=
          integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
        _ = -(∫ x, magnitude F x * (fderiv ℝ φ x) (axis (d := d) a)) := hw'.symm
        _ = -(∫ x, (fderiv ℝ φ x) (axis (d := d) a) * magnitude F x) := by
          congr 1
          exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  · refine Eventually.of_forall fun x a => ?_
    by_cases hx : x ∈ phase F
    · have hmpos : 0 < magnitude F x := Real.sqrt_pos.mpr hx
      exact mul_div_cancel₀ _ hmpos.ne'
    · have hd0 : density F x = 0 := hzero_off x hx
      have hm0 : magnitude F x = 0 := by simp [magnitude, hd0]
      have hv0 : ∀ i, F.value i x = 0 := by
        intro i
        have hsq0 : ‖F.value i x‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hd0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      simp [hm0, hv0]
  · refine Eventually.of_forall fun x hx a => ?_
    have hd0 : density F x = 0 := hzero_off x hx
    have hm0 : magnitude F x = 0 := by simp [magnitude, hd0]
    simp [du, hm0]

end Pieces
end HubbardRegion
