-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Cloud
public import HubbardRegion.Large.Marked
public import HubbardRegion.Mixture.FromSamples

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

variable {Q : Box d.toNat} {σ : State Q}
open HubbardSurface.CellMeas

open Mixture Readout Orbital Relocate Discrete
variable {B : ℕ} {p : Space d}

variable {τ η g : ℝ}

def Controls (d : Dim) (j : ℕ) (W τ ε : ℝ) : Prop :=
  ∀ (v : Space d → ℝ) (b : ℝ), Cloud d j v b → b < cost (whole d) j + τ →
    ∃ p, j - (∫ x in innerCube p W, v x) < ε

lemma choose_price (hj : 1 ≤ j) (hw : Fits d j W) (hε : 0 < ε) (hg : 0 < g) :
    ∃ τ, 0 < τ ∧ τ ≤ g ∧ Controls d j W τ (ε / 2) := by
  obtain ⟨η,hη,h⟩ := cloud_cube hj hw (half_pos hε)
  exact ⟨min g η,lt_min hg hη,min_le_left _ _,fun v b hc hb =>
    h v b hc (hb.trans_le (add_le_add le_rfl (min_le_right _ _)))⟩

theorem marked_floor {ι : ℕ → Type} {R a : ℕ → ℝ} {N u : ℕ → ℕ}
    {K : ∀ n, ι n → Kernel (Lattice d)} {bad : ∀ n, ι n → ℝ}
    (hs : Scales d R a N u) (hp : ∀ n, 0 < R n) (hr : Tendsto R atTop atTop)
    (hv : ∀ n i, AdmissibleKernel (K n i)) (hM : 1 ≤ M)
    (hz : ∀ n i, ∀ x ∈ (K n i).sites, ∀ a, (x a : ℝ) ∈ Set.Icc 0 (M * R n))
    (hb : ∀ n i, bad n i ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ n i p, bad n i + captured p W (R n) (K n i) ≤ j)
    (hW : 0 < W) (hτ : 0 < τ) (hε : 0 < ε) (hc : Controls d j W τ ε) :
    CostFloor (fun n i => latCost d R a N u K n i + τ * (1 - bad n i))
      (Mixture.missing j K) (cost (whole d) j + τ * (1 - ε)) := by
  intro k i c hk hm ht
  obtain ⟨z,hz',l,hl,ht'⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => bad (k n) (i n)) (fun n => hb _ _)
  let f := k ∘ l
  let L := fun n => K (f n) (i (l n))
  let b := c - τ * (1-z)
  have hf : StrictMono f := hk.comp hl
  have he := hs.subseq hf
  have hx : Tendsto (fun n => latCost d R a N u K (f n) (i (l n))) atTop (𝓝 b) := by
    simpa only [Function.comp_def,add_sub_cancel_right,f,b] using
      ((ht.comp hl.tendsto_atTop).sub ((ht'.const_sub 1).const_mul τ))
  have hy := (lemma_5_1 d j).1 M (R ∘ f) L hM (fun n => hp _) (hr.comp hf.tendsto_atTop)
    (fun n => hz _ _) (a ∘ f) (u ∘ f) (N ∘ f) (alpha d) b (fun n => ⟨hv _ _,he.valid n⟩)
    ⟨alpha_pos d,le_rfl⟩ he.coefficient he.least he.diameter
    (missing_limit (v := fun n => particleCount (L n)) (hm.comp hl.tendsto_atTop)) hx
  have hmin := compact_lower hy
  by_cases htau : b < cost (whole d) j + τ
  · obtain ⟨m,v,F,hmono,hi,hn,hlim,hv',hg,hF,_,hfin,hE,_⟩ := hy
    rw [div_self (alpha_pos d).ne',one_mul] at hE
    obtain ⟨p,hp'⟩ := hc v b ⟨hi,hn,hv',hg,hfin,F,hF,hE⟩ htau
    have hcap := captured_limit (R := R ∘ f ∘ m) (K := L ∘ m) (fun n => hp _)
      (hr.comp (hf.comp hmono).tendsto_atTop) (fun n => hv _ _) hlim
      (ht'.comp hmono.tendsto_atTop) hW (fun n => hd _ _) p
    have hze : z ≤ ε := by linarith only [hp',hcap]
    unfold b at hmin
    linarith only [hmin,mul_le_mul_of_nonneg_left hze hτ.le]
  unfold b at htau
  linarith only [htau,mul_nonneg hτ.le hε.le,mul_le_mul_of_nonneg_left hz'.2 hτ.le]

end Large

end HubbardRegion
