-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Scalar
public import HubbardRegion.Discrete.Lower

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {d : Dim} {j : ℕ} {X : Type} [AddCommGroup X] [MeasurableSpace X]
  {D : Geometry d X} {B : Set X} {r a m v q H : ℝ} {ρ : X → ℝ} {Ω : Set X}

structure Localized (D : Geometry d X) (B : Set X) (r H : ℝ) (u : X → Spinor) : Prop where
  mem : MemLp u 2 D.vol
  meas : Measurable u
  off : ∀ x, x ∉ B → u x = 0
  shift : Modulus D (d.toNat * (100 * Real.sqrt H)) r u

structure Selection (D : Geometry d X) (B : Set X) (r H : ℝ) (U : Fin j → X → Spinor)
    (s : ℝ) : Prop where
  values : ∀ i, Localized D B r H (U i)
  nonzero : s ≠ 0
  size : |s| ≤ r
  orthogonal : gram D (stencil D U s) = 1
  aligned : RankOne D (stencil D U s)

structure Estimate (D : Geometry d X) (B : Set X) (r a m v q : ℝ)
    (ρ : X → ℝ) (Ω : Set X) : Prop where
  pos : a ∈ Set.Ioc 0 (alpha d)
  kinetic : 0 ≤ q
  volume : 0 ≤ v
  cells : MeasurableSet Ω
  measure : D.vol Ω = ENNReal.ofReal v
  zero : ∀ x, x ∉ Ω → ρ x = 0
  mass : (∫ x, ρ x ∂D.vol) = m
  scalar : ∀ H : ℝ, q / a ≤ H → ∃ (u : X → Spinor) (s : ℝ),
    Localized D B r H u ∧ square u = ρ ∧ s ≠ 0 ∧ |s| ≤ r ∧
    (∑ k, increment D u s k) ≤ q / a
  choose : ∀ (j : ℕ) (A : Set X) (δ T β H : ℝ), δ ∈ Set.Ico 0 1 → (j:ℝ) - δ ≤ m →
    0 ≤ T → q + T * (∫ x in A, ρ x ∂D.vol) ≤ (1-δ) * β → β/a ≤ H →
    ∃ (U : Fin j → X → Spinor) (s : ℝ), Selection D B r H U s ∧
      total D (stencil D U s) ≤ alpha d * (β/a) ∧ T * outside D A U ≤ β

variable [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant]

lemma Selection.sq {U : Fin j → X → Spinor} {s : ℝ} (h : Selection D B r H U s) :
    Square D.vol (stencil D U s) :=
  ⟨fun i => (h.values i).mem,fun i k => delta_mem (h.values i).mem s k⟩

omit [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant] in
lemma Selection.unit {U : Fin j → X → Spinor} {s : ℝ} (h : Selection D B r H U s) (i : Fin j) :
    (∫ x, ‖U i x‖^2 ∂D.vol) = 1 := by
  have he : (∫ x, ⟪U i x,U i x⟫_ℂ ∂D.vol) = 1 := by
    change gram D (stencil D U s) i i = 1
    rw [h.orthogonal,Matrix.one_apply_eq]
  have hi := (h.values i).mem
  have hr := integral_re (Closure.intInner hi hi)
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,RCLike.re_to_complex,Complex.ofReal_re] at hr he
  rw [hr,he]
  simp

variable {V : Type} [AddCommGroup V] {K : Kernel V} {R : ℝ}
  {loc : X → V} {e : Fin d.toNat → V} {N S : ℕ}

lemma valid_length (hr : 0 < R) (hs : 1 ≤ S) {s : ℕ} (hv : Valid N S s) :
    (s:ℝ)/R ≠ 0 ∧ |(s:ℝ)/R| ≤ 2^N*S/R := by
  have hp := div_pos (Nat.cast_pos.mpr (show 0 < s from hs.trans hv.1)) hr
  rw [abs_of_pos hp]
  exact ⟨hp.ne',div_le_div_of_nonneg_right (by exact_mod_cast hv.2.le) hr.le⟩

theorem mesh_estimate (h : Mesh D R loc e) (hk : AdmissibleKernel K)
    (ha : a ∈ Set.Ioc 0 (alpha d)) (hN : 1 ≤ N) (hS : 1 ≤ S) (hB : occupied K loc ⊆ B) :
    Estimate D B (2^N*S/R) a (particleCount K) (K.sites.card/R^d.toNat)
      (R^2 * differenceForm d K a N S e) (dens d K R loc) (occupied K loc) := by
  have hp := h.pos
  have ha' : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2.trans (alpha_le_one d)⟩
  obtain ⟨_,_,_,hu⟩ := resolve hk
  have hq := mul_nonneg (sq_nonneg R) (hu.lower hk ha' N S e)
  have hloc (g : V → Spinor) (hg : Off K.sites g) (H : ℝ)
      (hb : averaged D R N S (scaled d R loc g) ≤ H) :
      Localized D B (2^N*S/R) H (scaled d R loc g) := by
    refine ⟨scaled_mem h hg,scaled_meas h hg,fun x hx => ?_,modulus_scaled h hg hN hS hb⟩
    have hn : loc x ∉ K.sites := fun hh => hx (hB hh)
    simp [scaled,hg _ hn]
  refine ⟨ha,hq,by positivity,h.occupied_meas K,h.occupied_volume K,?_,h.mass hk,?_,?_⟩
  · intro x hx
    have hn := diag_off hk (loc x) hx
    exact mul_eq_zero_of_right _ hn
  · intro H hH
    let u := scaled d R loc (rootSpin K)
    have hb : averaged D R N S u ≤ (R^2 * differenceForm d K a N S e)/a := by
      rw [le_div_iff₀ ha.1,mul_comm]
      exact root_averaged h hk ha' N S
    obtain ⟨s,hs,hh⟩ := select_increment D u R hN hS
    exact ⟨u,(s:ℝ)/R,hloc _ (root_off hk) H (hb.trans hH),funext (root_density h hk),
      (valid_length hp hS hs).1,(valid_length hp hS hs).2,hh.trans hb⟩
  intro j A δ T β H hδ hj hT hβ hH
  obtain ⟨f,hf,he⟩ := h.select hk ha' hT hδ hj A N S
  obtain ⟨s,hs,hs',hh⟩ := signed_step h hk hf ha.2 hN hS
  let U := fun i => scaled d R loc (f i)
  have hcost : orbitSum (d := d) K a f R N S e + T * outside D A U ≤ β :=
    le_of_mul_le_mul_left (he.trans hβ) (sub_pos.mpr hδ.2)
  have hb : orbitSum (d := d) K a f R N S e ≤ β :=
    (le_add_of_nonneg_right (mul_nonneg hT (Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _))).trans hcost
  refine ⟨U,s,⟨fun i => hloc _ (hf.off i) H ?_,hs,hs',?_,array_lines hk hf _⟩,?_,
    (le_add_of_nonneg_left (orbitSum_nonneg ha' f)).trans hcost⟩
  · apply le_trans _ hH
    rw [le_div_iff₀ ha.1,mul_comm]
    exact (family_averaged h hf ha' N S i).trans hb
  · ext i k
    rw [Matrix.one_apply]
    exact scaled_gram h hf i k
  · have hle := hh.trans hb
    rw [div_mul_eq_mul_div,div_le_iff₀ (alpha_pos d)] at hle
    rw [← mul_div_assoc,le_div_iff₀ ha.1,mul_comm _ a,mul_comm (alpha d)]
    exact hle

end Discrete

end HubbardRegion
