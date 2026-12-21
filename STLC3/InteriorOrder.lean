/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualTurns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation Tame.OnStrip Transport
variable {f g : Domain → ℝ} {p q : ℝ → Value tiny} {M N : Value tiny} {u v : ℝ}


lemma StripOrder.test {k : ℕ} (h : StripOrder k f) (hu : u ∈ Icc (0:ℝ) 1) :
    arc f u ≪ₐ grain^k ↔ reduce f k (0,u) = 0 := by
  have he := (h.limit hu).mono_left tiny_le
  have ht : arc f u / grain^k ≪ₐ 1 ↔ reduce f k (0,u) = 0 := by
    change along tiny (fun s => f (s,u)/s^k) ≪ₐ 1 ↔ _
    rw [← Faint.abs_left,← mag_real,mag_small]
    exact ⟨tendsto_nhds_unique he,fun h₀ => h₀ ▸ he⟩
  rw [← ht]
  have hn := pow_ne_zero k grain_pos.ne'
  constructor
  · exact fun h => h.ratio_small hn
  intro hh
  simpa only [one_mul] using hh.from_ratio hn

lemma interior_small (ha : ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,w))
    (he : ∀ w ∈ Ioo (0:ℝ) 1, arc f w ≪ₐ M) (hu : u ∈ Icc (0:ℝ) 1) :
    arc f u ≪ₐ M := by
  let p := arc (fractionDr f)
  have hh : ArcRate f p := ⟨ha,fun _ _ => rfl⟩
  obtain ⟨w,hw,hm⟩ := hh.highest
  suffices hb : arc f w ≪ₐ M from (hm _ hu).faint hb
  by_contra hn
  have hb : M ≲ₐ arc f w := Classical.byContradiction fun ht => hn (smaller ht)
  have hn' : arc f w ≠ 0 := fun he => hn (he ▸ no_cost _)
  obtain ⟨k,hk,hk'⟩ := bounded_order (strip_slice (ha w hw))
    (by rw [mag_real,abs_ne_zero]; exact hn')
  rw [mag_real,Dominated.abs_left] at hk
  rw [mag_real,Dominated.abs_right] at hk'
  have hs : StripOrder k f := ⟨ha,fun z hz => (hm _ hz).trans hk⟩
  have hz : reduce f k (0,w) ≠ 0 :=
    fun h => ((hs.test hw).mpr h).not_ge (pow_ne_zero _ grain_pos.ne') hk'
  have ht : Tendsto (fun z : ℝ => ((0:ℝ),z)) (𝓝 w) (𝓝 (0,w)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have : (𝓝[Ioo (0:ℝ) 1] w).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact hw)
  obtain ⟨z,hz',he'⟩ := ((show ∀ᶠ z in 𝓝[Ioo (0:ℝ) 1] w, z ∈ Ioo (0:ℝ) 1 from self_mem_nhdsWithin).and
    (((hs.reduced hw).continuousAt.tendsto.comp ht).eventually
      (eventually_ne_nhds hz) |>.filter_mono nhdsWithin_le_nhds)).exists
  exact he' ((hs.test (Ioo_subset_Icc_self hz')).mp ((he z hz').trans (hb.trans hk)))

end Taylor

end STLC3
