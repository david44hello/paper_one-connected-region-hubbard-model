-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.CompactCut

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

variable (B : diskCut (0 : Space d) r K) {u : Space d → Spinor}

lemma weight_infty : MemLp (B.inner 0) ∞ (volume : Measure (Space d)) := by
  have h := (B.pair 0).left
  exact ((whole_atlas d).down_cont h.smooth.smooth.continuous).memLp_top_of_hasCompactSupport
    h.smooth.compact _

lemma test_cut (a : Space d → ℝ) (f g : Space d → Spinor) :
    (∫ x, ⟪a x • f x, g x⟫_ℂ) = ∫ x, ⟪f x, a x • g x⟫_ℂ := by
  simp only [← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

lemma weight_limit (hf : ∀ n, Competitor (whole d) (S n))
    (hw : WeakL2 volume (fun n => (S n).value i) u)
    {v : Space d → Spinor} (hv : MemLp v 2 volume)
    (hs : StrongL2 volume (fun n => (B.piece (S n) 0).value i) v)
    (hu : MemLp u 2 volume) :
    hv.toLp v = ((weight_infty B).smul hu).toLp (fun x => B.inner 0 x • u x) := by
  have hm (n) : MemLp ((B.piece (S n) 0).value i) 2 volume :=
    (B.piece_h1 (whole_atlas d) (hf n).1.1 0 i).1
  have ht := Touch.strong_weak hs hm hv
  apply ext_inner_left ℂ
  intro w
  have hh : (Lp.memLp w).toLp (⇑w) = w := by exact Lp.ext ((Lp.memLp w).coeFn_toLp)
  have he := ht w (Lp.memLp w)
  have hle := hw (fun x => B.inner 0 x • w x) ((weight_infty B).smul (Lp.memLp w))
  simp_rw [test_cut] at hle
  have hx := tendsto_nhds_unique he hle
  have ht' := Direct.gram_pair (Lp.memLp w) hv
  have ht'' := Direct.gram_pair (Lp.memLp w) ((weight_infty B).smul hu)
  rw [hh] at ht' ht''
  exact ht'.trans (hx.trans ht''.symm)

lemma weight_converges (hf : ∀ n, Competitor (whole d) (S n))
    (he : ∀ n, energy (whole d) (S n) ≤ M)
    (hw : WeakL2 volume (fun n => (S n).value i) u) (hu : MemLp u 2 volume) :
    StrongL2 volume (fun n => (B.piece (S n) 0).value i) (fun x => B.inner 0 x • u x) := by
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨k,v,hk,hv,hs⟩ := cut_compact B (S := S ∘ a) (fun n => hf _) (fun n => he _) i
  have hm (n) : MemLp ((B.piece (S (a (k n))) 0).value i) 2 volume :=
    (B.piece_h1 (whole_atlas d) (hf _).1.1 0 i).1
  have h' : WeakL2 volume (fun n => (S (a (k n))).value i) u :=
    fun f h => (hw f h).comp (ha.comp hk.tendsto_atTop)
  have heq := weight_limit B (S := S ∘ a ∘ k) (fun n => hf _) h' hv hs hu
  have hr := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ hv).mpr hs
  rw [heq] at hr
  exact ⟨k,(Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ ((weight_infty B).smul hu)).mp hr⟩


lemma cauchy_of_tight (hf : ∀ n, Competitor (whole d) (S n))
    (he : ∀ n, energy (whole d) (S n) ≤ M) (ht : MassTight S)
    (hw : WeakL2 volume (fun n => (S n).value i) u) (hu : MemLp u 2 volume) :
    CauchySeq (fun n => ((hf n).1.1 i).1.toLp ((S n).value i)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨r,hr,hR⟩ := ht ((ε/4)^2) (by positivity)
  obtain ⟨L,_,hL⟩ := shell_cut d
  obtain ⟨B⟩ := disk_cut hL (0 : Space d) hr.le
  let f (n : ℕ) := (S n).value i
  let g (n : ℕ) := (B.piece (S n) 0).value i
  have h₁ (n) : MemLp (f n) 2 volume := ((hf n).1.1 i).1
  have h₂ (n) : MemLp (g n) 2 volume := (B.piece_h1 (whole_atlas d) (hf n).1.1 0 i).1
  have hg := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g h₂ _ ((weight_infty B).smul hu)).mpr
    (weight_converges B hf he hw hu)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq (ε/2) (by positivity)
  obtain ⟨A,hA⟩ := eventually_atTop.1 hR
  have hd (n : ℕ) (hn : A ≤ n) :
      dist ((h₁ n).toLp (f n)) ((h₂ n).toLp (g n)) < ε/4 := by
    rw [lp_dist]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) ((cut_distance B (hf n) i).trans_lt (hA n hn))
  refine ⟨max A N,fun a ha b hb => ?_⟩
  obtain ⟨ha,ha'⟩ := max_le_iff.mp ha
  obtain ⟨hb,hb'⟩ := max_le_iff.mp hb
  change dist ((h₁ a).toLp (f a)) ((h₁ b).toLp (f b)) < ε
  have hmid := hN a ha' b hb'
  exact lt_of_le_of_lt (dist_triangle4 _ ((h₂ a).toLp (g a)) ((h₂ b).toLp (g b)) _)
    (by linarith only [hd a ha,hd b hb,hmid,dist_comm ((h₁ b).toLp (f b)) ((h₂ b).toLp (g b))])

end Size

end HubbardRegion
