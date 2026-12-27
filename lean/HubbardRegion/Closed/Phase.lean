-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity
public import HubbardRegion.Join

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! The rank constraint and volume inequality of Lemma 2.4 only need
strong L² convergence. These arguments also apply to a restricted measure. -/

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F : ℕ → Field d X j} {G : Field d X j}

lemma values_subseq (hs : ∀ i, StrongL2 D.vol (fun n => (F n).value i) (G.value i)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂D.vol,
      ∀ i, Tendsto (fun n => (F (k n)).value i x) atTop (𝓝 (G.value i x)) := by
  have h (S : Finset (Fin j)) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂D.vol, ∀ i ∈ S,
      Tendsto (fun n => (F (k n)).value i x) atTop (𝓝 (G.value i x)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, Eventually.of_forall fun _ _ h => by simp at h⟩
    | @insert i S _ ih =>
      obtain ⟨k, hk, hlim⟩ := ih
      have ht := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (μ := D.vol)
        (f := fun n => (F n).value i) (g := G.value i) (by norm_num) (hs i)
      obtain ⟨r, hr, he⟩ := (ht.comp hk.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨k ∘ r, hk.comp hr, ?_⟩
      filter_upwards [hlim, he] with x hx hxi
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact hxi
      · exact (hx b hb).comp hr.tendsto_atTop
  simpa using h Finset.univ

lemma fibre_rank {w : Fin j → Spinor} :
    (∃ χ : Spinor, ∀ i, ∃ z : ℂ, w i = z • χ) ↔
    ∀ i k a b, w i a * w k b = w i b * w k a := by
  constructor
  · rintro ⟨χ,h⟩ i k a b
    obtain ⟨z,hz⟩ := h i
    obtain ⟨y,hy⟩ := h k
    rw [hz,hy]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases hw : ∃ k b, w k b ≠ 0
    · obtain ⟨k,b,hk⟩ := hw
      refine ⟨w k, fun i => ⟨w i b / w k b, ?_⟩⟩
      ext a
      rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
      exact h i k a b
    · push Not at hw
      exact ⟨0, fun i => ⟨0, by ext a; simp [hw]⟩⟩

lemma rank_one_limit (hs : weakSequence D.vol F G) (hF : ∀ n, RankOne D (F n)) :
    RankOne D G := by
  obtain ⟨k, _, he⟩ := values_subseq (D := D) (F := F) (G := G) (fun i => (hs i).1)
  filter_upwards [he, ae_all_iff.mpr hF] with x hx hall
  apply (fibre_rank (w := fun i => G.value i x)).mpr
  have hv (i : Fin j) (a : Fin 2) : Tendsto (fun n => (F (k n)).value i x a) atTop (𝓝 (G.value i x a)) :=
    (PiLp.continuous_apply 2 _ a).continuousAt.tendsto.comp (hx i)
  intro i r a b
  apply tendsto_nhds_unique ((hv i a).mul (hv r b))
  apply ((hv i b).mul (hv r a)).congr
  intro n
  exact ((fibre_rank (w := fun i => (F (k n)).value i x)).mp (hall (k n)) i r a b).symm

lemma phase_volume_limit (hs : weakSequence D.vol F G) (B : Set X) :
    D.vol (B ∩ phase G) ≤ liminf (fun n => D.vol (B ∩ phase (F n))) atTop := by
  by_contra! h
  obtain ⟨c, hc, hc'⟩ := exists_between h
  choose r hr using frequently_atTop.mp (frequently_lt_of_liminf_lt (h := hc))
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono (fun n => (hr n).1) tendsto_id
  obtain ⟨k, _, he⟩ := values_subseq (D := D) (F := F ∘ r) (G := G)
    (fun i => Tendsto.comp (hs i).1 hr')
  let A := fun N : ℕ => {x | ∀ n ≥ N, x ∈ B ∩ phase (F (r (k n)))}
  have ha : Monotone A := fun _ _ hij _ hx n hn => hx n (hij.trans hn)
  have hu : D.vol (⋃ n, A n) ≤ c := by
    apply le_of_tendsto (tendsto_measure_iUnion_atTop ha)
    exact Eventually.of_forall fun n =>
      (measure_mono (show A n ⊆ B ∩ phase (F (r (k n))) from fun _ hx => hx n le_rfl)).trans
        (hr (k n)).2.le
  apply hc'.not_ge
  apply le_trans _ hu
  apply measure_mono_ae
  filter_upwards [he] with x hx
  rintro ⟨hB, hg⟩
  have hlim : Tendsto (fun n => density (F (r (k n))) x) atTop (𝓝 (density G x)) :=
    tendsto_finsetSum _ fun i _ => (hx i).norm.pow 2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds
    (show 0 < density G x from hg)))
  exact Set.mem_iUnion.mpr ⟨N, fun n hn => ⟨hB, hN n hn⟩⟩

end HubbardRegion
