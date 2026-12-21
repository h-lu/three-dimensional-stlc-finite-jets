/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OuterServe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

variable {R : Kernel} {P₀ : X.Supply} {τ : ℝ}

lemma Serves.finish (hs : D.Serves B Z P₀ τ) (ht : 0 < τ) (a : ℝ)
    (ha : Outer k C A H) (hz : FiniteGerm Z) (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < B t)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), B t ≤ A t)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), Singular.height Z t < Singular.height H t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y ∈ (P₀.append (corner_cube i)).sets τ,
      0 < F.gain a y (D.target A H t) := by
  have hb := squeeze_zero' (hp.mono fun _ h => h.le) hl ha.close₀
  have hw : Tendsto (fun t => (B t,t,Singular.height Z t)) (𝓝[>] 0) (𝓝 0) :=
    hb.prodMk_nhds ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hz.height_limit)
  apply D.finish_below ht a ha.close₀ ha.finite (D.target_limit hb hz) tendsto_id
  filter_upwards [hw.eventually hs,hw.eventually D.inv.sections,
    self_mem_nhdsWithin,he,hl] with t hs hw ht he hl
  have hm := hs ht rfl
  simp only [below,max_eq_left (le_of_lt ht)] at hm
  exact ⟨hm,hw.coords.1.trans_le hl,hw.coords.2.1,hw.coords.2.2.trans_lt he⟩

lemma Serves.terminal (hs : D.Serves B Z P₀ τ) (ht : 0 < τ) :
    ∀ᶠ w in 𝓝 (0:Space), 0 < w.1 →
      (w.2.1 = 0 ∨ 0 < w.2.1 ∧ w.1 = B w.2.1) →
        D.I (below Z w) ∈ (P₀.union (starters X i)).sets τ := by
  have hc : Tendsto (@Prod.fst ℝ Pair) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  filter_upwards [hs,hc.eventually (eventually_nhdsWithin_iff.mp (D.core_supply ht))]
    with w hs hw hx he
  rcases he with hy|⟨hy,hx⟩
  · right
    simp only [below,hy,max_self,height_zero]
    exact hw hx
  exact Or.inl (hs hy hx)

lemma Outward.finish (O : D.Outward v k c e) (hv : InCube v) (ht : 0 < τ) (a : ℝ)
    (ha : Outer k C A H) (hb : FiniteGerm B) (hz : FiniteGerm Z)
    (hs : D.Serves B Z P₀ τ) (hg : D.Along v A H B)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), A t < B t)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), Singular.height Z t < Singular.height H t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y ∈ ((P₀.union (starters X i)).append hv).sets τ,
      0 < F.gain a y (D.target A H t) := by
  have hd := ha.duration_limit O.rise
  filter_upwards [O.stop hv ha hb hg,hl,hd.eventually_le_const ht,
    under_cap ((ha.back_limit D hv).eventually (hs.terminal ht)) hd,
    under_cap (ha.back_gain D hv hz a) hd,Motion.short_ioc he]
    with t hm hl hd hs hh he
  obtain ⟨s,hs₀,h,hx⟩ := hm hl
  have hi := Ioc_subset_Icc_self hs₀
  let w := D.back hv A H (t,s)
  have hw : D.I (below Z w) ∈ (P₀.union (starters X i)).sets τ :=
    hs s hi hx (h.stop.imp_right (fun h' => ⟨h'.1.1,h'.2⟩))
  refine ⟨_,(P₀.union (starters X i)).add hv hw ⟨hs₀.1.le,hs₀.2.trans hd⟩,hh s hi ?_ ?_⟩
  · exact h.stop.elim (fun h => h.ge) (fun h => h.1.1.le)
  refine lt_of_le_of_lt ?_ h.above
  rcases h.stop with hy|hy
  · rw [hy,height_zero,height_zero]
  exact (he _ hy.1).le

end Channel
end MonotoneChart
end STLC3
