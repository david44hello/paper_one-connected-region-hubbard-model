-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Choose
public import HubbardRegion.Joint.Sequence
public import HubbardRegion.Joint.L1

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

open Discrete
variable {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)} {a E : ℝ}

variable (P : ∀ n, Ensemble d j (t n) (σ n) l n)

lemma envelope_limit (ht : Scaling d t (𝓝 l.val)) :
    Tendsto (fun n => envelope d (t n) / ((t n).R d)^d.toNat) atTop
      (𝓝 (l.val^d.toNat * (exchangeDensity d.toNat + 1))) := by
  refine ((ht.2.pow d.toNat).mul_const (exchangeDensity d.toNat + 1)).congr fun m => ?_
  rw [envelope,Sample.ratio,torusSites,Nat.cast_pow,div_pow]
  ring

lemma readings (ht : Scaling d t (𝓝 l.val)) :
    Readings (kernels P) (tests P) (losses P) := by
  intro g
  have he := (distance_limit ht g).const_mul (exchangeDensity d.toNat)
  rw [mul_zero] at he
  refine ⟨0,_,he,fun n i => ?_⟩
  rw [zero_mul,zero_add]
  exact distance_le (t n) g (kernels P n i)

lemma represents (ht : Scaling d t (𝓝 l.val))
    (hb : Tendsto (fun n => scaledState d j (t n) (σ n)) atTop (𝓝 (cost (periodic d l) j))) :
    Represents t σ (weights P) (laws P) (tests P) := by
  refine ⟨fun g => ?_,fun G hG => ?_,fun G hG g => ?_⟩
  · obtain ⟨M,hM⟩ := ((ht.2.pow d.toNat).const_mul (exchangeDensity d.toNat * ‖g‖)).bddAbove_range
    exact ⟨M,fun n i => (observe_bound (t n) g (kernels P n i).sites).trans (hM ⟨n,rfl⟩)⟩
  · simp only [fun n => (P n).exact_mean G hG]
    exact tendsto_const_nhds.congr fun _ => (sub_self _).symm
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let v := l.val^d.toNat * (exchangeDensity d.toNat + 1)
  have hc : Continuous (fun δ : ℝ => ‖G‖ * (‖g‖ * 0 + δ*v)) := by fun_prop
  obtain ⟨δ,hd,hsmall⟩ := Trial.improve hc (by simpa using he)
  have hu := (((loss_vanish P ht hb).const_mul ‖g‖).add
    ((envelope_limit ht).const_mul δ)).const_mul ‖G‖
  filter_upwards [hu.eventually_lt_const hsmall,oscillates P ht g hd] with n hn ho
  rw [Real.dist_eq,sub_zero]
  exact ((P n).close G hG g δ hd.le ho).trans_lt hn

end Joint

end HubbardRegion
