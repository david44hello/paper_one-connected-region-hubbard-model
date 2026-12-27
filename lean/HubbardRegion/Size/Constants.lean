-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Fraction
public import HubbardRegion.Pieces.BandChoice

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface.Sec1
variable {d : Dim} {K N : ℕ} {c C B L s a W m e : ℝ}

def spreadFactor (c : ℝ) := 3 + 2/c

lemma spreadFactor_pos (hc : 0 < c) : 0 < spreadFactor c := by
  unfold spreadFactor
  positivity

lemma many_pieces (d : Dim) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℕ, 1 ≤ K ∧ 1 + C * (spreadFactor c * (K:ℝ))^exponent d < K := by
  have hd := dim_toReal_pos d
  have h : Tendsto (fun k : ℕ => (k:ℝ) ^ (1/d.toReal)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1/d.toReal)).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK,hK'⟩ := ((eventually_ge_atTop 1).and
    (h.eventually (eventually_gt_atTop (1 + C * (spreadFactor c)^exponent d)))).exists
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hp : 0 < (K:ℝ) := by linarith
  have hx := mul_lt_mul_of_pos_right hK' (Real.rpow_pos_of_pos hp (exponent d))
  rw [← Real.rpow_add hp, show 1/d.toReal + exponent d = 1 by unfold exponent; ring,
    Real.rpow_one] at hx
  refine ⟨K,hK,?_⟩
  rw [Real.mul_rpow (spreadFactor_pos hc).le hp.le]
  linarith only [hx,Real.one_le_rpow hk (exponent_pos d).le]

def boundRatio (d : Dim) (N : ℕ) := (8*(N:ℝ))^d.toNat

structure Scales (d : Dim) (c C B : ℝ) (K N : ℕ) (e : ℝ) : Prop where
  hc : 0 < c
  hC : 0 < C
  hB : 0 < B
  hK : 1 ≤ K
  hN : 1 ≤ N
  he : 0 < e
  many : 1 + C * (spreadFactor c * (K:ℝ))^exponent d < K
  group : ∀ (a : ℝ), 0 < a → ∀ u : Fin N → ℝ,
    (∀ i, a ≤ u i ∧ u i ≤ boundRatio d N * a) →
    ∃ (f : Fin K ↪ Fin N) (W : ℝ), a ≤ W ∧ ∀ i, W ≤ u (f i) ∧ u (f i) ≤ 2*W
  start : boundRatio d N * (e * (4 + 4 * boundRatio d N))^d.toNat ≤ c
  thin : 4*C*boundRatio d N*e ≤ 1
  cube : B*((1+1/c)*boundRatio d N)^(1/d.toReal)*e ≤ 1/8

lemma scales_exist (d : Dim) (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) :
    ∃ K N e, Scales d c C B K N e := by
  obtain ⟨K,hK,h⟩ := many_pieces d hc hC
  obtain ⟨N,hN,hgroup⟩ := Pieces.repeated_scale d K hK
  let L := boundRatio d N
  have hd : d.toNat ≠ 0 := by cases d <;> decide
  have h1 : Continuous (fun x : ℝ => L * (x * (4+4*L))^d.toNat) := by fun_prop
  have h2 : Continuous (fun x : ℝ => 4*C*L*x) := by fun_prop
  have h3 : Continuous (fun x : ℝ => B*((1+1/c)*L)^(1/d.toReal)*x) := by fun_prop
  have h1' := (h1.tendsto 0).eventually (gt_mem_nhds (show L * ((0:ℝ)*(4+4*L))^d.toNat < c by
    simpa [zero_pow hd] using hc))
  have h2' := (h2.tendsto 0).eventually (gt_mem_nhds (show 4*C*L*0 < 1 by simp))
  have h3' := (h3.tendsto 0).eventually (gt_mem_nhds (show B*((1+1/c)*L)^(1/d.toReal)*0 < 1/8 by
    norm_num))
  obtain ⟨e,he,h₁,h₂,h₃⟩ := (eventually_mem_nhdsWithin.and
    ((h1'.and (h2'.and h3')).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _))).exists
  exact ⟨K,N,e,hc,hC,hB,hK,hN,he,h,hgroup,h₁.le,h₂.le,h₃.le⟩

end Size

end HubbardRegion
