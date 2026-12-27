-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.WeakCut

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation Growth HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F G H : Field d (Space d) j}
  {y : Space d} {r s t g L K δ : ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c C M : ℝ}

open Discrete Direct
variable {S : ℕ → Field d (Space d) j} {i : Fin j}
private lemma inner_integral_real_smul {d : Dim} {w : Space d → Spinor} {η : Space d → ℝ}
    (hw : MemLp w 2 volume) (hηc : Continuous η) (hηk : HasCompactSupport η) (z : Spinor) :
    (∫ x, ⟪η x • z, w x⟫_ℂ) = ⟪z, ∫ x, η x • w x⟫_ℂ := by
  have hηLp : MemLp η 2 volume := hηc.memLp_of_hasCompactSupport hηk
  have hint : Integrable (fun x => η x • w x) volume := by
    refine (hηLp.norm.integrable_mul hw.norm).mono'
      (hηc.aestronglyMeasurable.smul hw.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp [norm_smul]
  rw [← integral_inner hint z]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]

private lemma weakPartial_limit {d : Dim} {v_dir : Space d}
    {f g : ℕ → Space d → Spinor} {u w : Space d → Spinor}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : ∀ n, MemLp (g n) 2 volume)
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (hpart : ∀ n, WeakPartial v_dir (f n) (g n))
    (hfu : WeakL2 volume f u) (hgw : WeakL2 volume g w) :
    WeakPartial v_dir u w := by
  refine ⟨hu.locallyIntegrable (by norm_num), hw.locallyIntegrable (by norm_num),
    fun φ hφ hc => ?_⟩
  let ψ : Space d → ℝ := fun x => fderiv ℝ φ x v_dir
  have hψc : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψk : HasCompactSupport ψ := hc.fderiv_apply ℝ v_dir
  apply ext_inner_left ℂ
  intro z
  have hφz : MemLp (fun x => φ x • z) 2 volume :=
    (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  have hψz : MemLp (fun x => ψ x • z) 2 volume :=
    (hψc.smul continuous_const).memLp_of_hasCompactSupport hψk.smul_right
  have hlim_g := hgw (fun x => φ x • z) hφz
  simp_rw [inner_integral_real_smul hw hφ.continuous hc z,
    fun n => inner_integral_real_smul (hg n) hφ.continuous hc z] at hlim_g
  have hlim_f := (hfu (fun x => ψ x • z) hψz).neg
  simp_rw [inner_integral_real_smul hu hψc hψk z,
    fun n => inner_integral_real_smul (hf n) hψc hψk z, ← inner_neg_right] at hlim_f
  have heq (n : ℕ) : ⟪z, -(∫ x, ψ x • f n x)⟫_ℂ = ⟪z, ∫ x, φ x • g n x⟫_ℂ :=
    congrArg (fun y => ⟪z, y⟫_ℂ) ((hpart n).2.2 φ hφ hc).symm
  exact tendsto_nhds_unique hlim_g (hlim_f.congr heq)

lemma strong_subseq (hf : ∀ n, Competitor (whole d) (S n))
    (he : ∀ n, energy (whole d) (S n) ≤ M) (ht : MassTight S) (i : Fin j) :
    ∃ k : ℕ → ℕ, ∃ u : Space d → Spinor, StrictMono k ∧ MemLp u 2 volume ∧
      StrongL2 volume (fun n => (S (k n)).value i) u := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hm (n) : MemLp ((S n).value i) 2 volume := ((hf n).1.1 i).1
  obtain ⟨k,v,hk,hv,hw⟩ := weak_subseq hm (fun n => (unit_mass (hf n).1 i).le)
  have ht' : MassTight (S ∘ k) := by
    intro ε hε
    obtain ⟨R,hR,ha⟩ := ht ε hε
    exact ⟨R,hR,hk.tendsto_atTop.eventually ha⟩
  have h : CauchySeq (fun n => (hm (k n)).toLp ((S (k n)).value i)) :=
    cauchy_of_tight (S := S ∘ k) (i := i) (fun n => hf _) (fun n => he _) ht' hw hv
  obtain ⟨w,hw'⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨k,w,hk,Lp.memLp w,?_⟩
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => hm (k n)) _ (Lp.memLp w)).mp ?_
  have heq : (Lp.memLp w).toLp (⇑w) = w := by exact Lp.ext ((Lp.memLp w).coeFn_toLp)
  rw [heq]
  exact hw'

lemma derivative_subseq {f : ℕ → Space d → Spinor} {g : ℕ → Fin d.toNat → Space d → Spinor}
    {u : Space d → Spinor} {k₁ : ℕ → ℕ}
    (hf : ∀ n, H1 (whole d) (f n) (g n))
    (hbnd : ∀ n, (∫ x, ‖f n x‖^2) ≤ M ∧ ∀ a, (∫ x, ‖g n a x‖^2) ≤ M)
    (hk₁ : StrictMono k₁) (hu : MemLp u 2 volume) (hs₁ : StrongL2 volume (f ∘ k₁) u) :
    ∃ (k : ℕ → ℕ) (v : Fin d.toNat → Space d → Spinor), StrictMono k ∧
      H1 (whole d) u v ∧ StrongL2 volume (f ∘ k) u ∧ ∀ a, WeakL2 volume (fun n => g (k n) a) (v a) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp Spinor 2 (whole d).vol) := by
    change SecondCountableTopology (Lp Spinor 2 (volume : Measure (Space d)))
    infer_instance
  have hdiag_g (I : Finset (Fin d.toNat)) :
      ∃ k₂ : ℕ → ℕ, StrictMono k₂ ∧ ∀ a ∈ I, ∃ va : Space d → Spinor,
        MemLp va 2 volume ∧
        WeakL2 volume (fun n => g (k₁ (k₂ n)) a) va := by
    induction I using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ ha => by simp at ha⟩
    | @insert a I _ ih =>
      obtain ⟨k₂, hk₂, hold⟩ := ih
      obtain ⟨r, va, hr, hva, hwa⟩ := weak_subseq
        (fun n => ((hf (k₁ (k₂ n))).2 a).1) (fun n => (hbnd (k₁ (k₂ n))).2 a)
      refine ⟨k₂ ∘ r, hk₂.comp hr, fun a' ha' => ?_⟩
      rcases Finset.mem_insert.mp ha' with rfl | ha'
      · exact ⟨va, hva, hwa⟩
      · obtain ⟨va', hva', hwa'⟩ := hold a' ha'
        exact ⟨va', hva', fun ψ hψ => (hwa' ψ hψ).comp hr.tendsto_atTop⟩
  obtain ⟨k₂, hk₂, hg_all⟩ := hdiag_g Finset.univ
  choose v hv hw using fun a => hg_all a (Finset.mem_univ a)
  let k := k₁ ∘ k₂
  have hk : StrictMono k := hk₁.comp hk₂
  have hs : StrongL2 volume (f ∘ k) u := hs₁.comp hk₂.tendsto_atTop
  have hfu : WeakL2 volume (f ∘ k) u :=
    Touch.strong_weak hs (fun n => (hf (k n)).1) hu
  have hH1 : H1 (whole d) u v :=
    ⟨hu, fun a => ⟨hv a, weakPartial_limit (fun n => (hf (k n)).1)
      (fun n => ((hf (k n)).2 a).1) hu (hv a)
      (fun n => ((hf (k n)).2 a).2) hfu (hw a)⟩⟩
  exact ⟨k,v,hk,hH1,hs,hw⟩


lemma tight_limit (hf : ∀ n, Competitor (whole d) (S n))
    (he : ∀ n, energy (whole d) (S n) ≤ M) (ht : MassTight S) :
    ∃ (k : ℕ → ℕ) (G : Field d (Space d) j), StrictMono k ∧ SobolevTuple (whole d) G ∧
      weakSequence volume (S ∘ k) G := by
  have hsub (I : Finset (Fin j)) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i ∈ I,
      ∃ u v, H1 (whole d) u v ∧ StrongL2 volume (fun n => (S (k n)).value i) u ∧
        ∀ a, WeakL2 volume (fun n => (S (k n)).grad i a) (v a) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,fun _ hi => by simp at hi⟩
    | @insert i I _ ih =>
      obtain ⟨k,hk,hold⟩ := ih
      have ht' : MassTight (S ∘ k) := by
        intro ε hε
        obtain ⟨R,hR,ha⟩ := ht ε hε
        exact ⟨R,hR,hk.tendsto_atTop.eventually ha⟩
      obtain ⟨a,u,ha,hu,hs⟩ := strong_subseq (S := S ∘ k) (fun n => hf _) (fun n => he _) ht' i
      obtain ⟨r,v,he',h1,h2,h3⟩ := derivative_subseq
        (f := fun n => (S (k n)).value i) (g := fun n => (S (k n)).grad i)
        (M := max 1 (M/(alpha d/2))) (fun n => (hf _).1.1 i)
        (fun n => ⟨(unit_mass (hf (k n)).1 i).trans_le (le_max_left _ _),fun b =>
          (derivative_bound Closure.chart_whole (hf (k n)).1.1 i b).trans
          ((div_le_div_of_nonneg_right (he _) (half_pos (alpha_pos d)).le).trans
            (le_max_right _ _))⟩) ha hu hs
      refine ⟨k ∘ r, hk.comp he', fun b hb' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl|hb'
      · exact ⟨u,v,h1,h2,h3⟩
      obtain ⟨u',v',hm,hs,hw⟩ := hold b hb'
      exact ⟨u',v',hm,Tendsto.comp hs he'.tendsto_atTop,
        fun a g hg => (hw a g hg).comp he'.tendsto_atTop⟩
  obtain ⟨k,hk,h⟩ := hsub Finset.univ
  choose u v hv hs hw using fun i => h i (Finset.mem_univ i)
  exact ⟨k,⟨u,v⟩,hk,hv,fun i => ⟨hs i,hw i⟩⟩

end Size

end HubbardRegion
