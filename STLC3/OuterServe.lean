/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BackGain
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

def Serves (D : Channel F X i) (B Z : ℝ → ℝ) (P : X.Supply) (τ : ℝ) :=
  ∀ᶠ w in 𝓝 (0:Space), 0 < w.2.1 → w.1 = B w.2.1 → D.I (below Z w) ∈ P.sets τ

lemma serves_away (D : Channel F X i) (Z : ℝ → ℝ)
    (hb : Tendsto B (𝓝[>] 0) (𝓝 b)) (hp : 0 < b) :
    D.Serves B Z (System.Supply.zero X) τ := by
  have hh : Tendsto (fun w : Space => w.2.1) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.comp continuousAt_snd.tendsto
  have hx : Tendsto (fun w : Space => w.1) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  filter_upwards [hh.eventually (eventually_nhdsWithin_iff.mp
    (hb.eventually_const_lt (half_lt_self hp))),hx.eventually_lt_const (half_pos hp)]
    with w he ht hw hh
  exact ((ht.trans (he hw)).ne hh).elim

lemma serves_graph (D : Channel F X i)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), D.target B Z t ∈ P₀.sets τ) : D.Serves B Z P₀ τ := by
  have hh : Tendsto (fun w : Space => w.2.1) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.comp continuousAt_snd.tendsto
  filter_upwards [hh.eventually (eventually_nhdsWithin_iff.mp hp)] with w hh ht hw
  simp only [below,max_eq_left ht.le,hw]
  exact hh ht

lemma eligible_range (hk : 0 < k) (hδ : 0 < δ) (hb : Eligible (floorX k δ) (fun _ => δ) B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < B t ∧ t/(B t)^k ≤ δ := by
  filter_upwards [hb.2,self_mem_nhdsWithin] with t hh hp
  exact floor_le hk hp hδ hh.1

lemma eligible_order (hk : 0 < k) (hδ : 0 < δ) (hb : Eligible (floorX k δ) (fun _ => δ) B) :
    SmallEnd k B ∨ Tendsto (fun t => t/(B t)^k) (𝓝[>] 0) (𝓝 0) := by
  have he := eligible_range hk hδ hb
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t/(B t)^k ∈ Icc 0 δ := by
    filter_upwards [he,self_mem_nhdsWithin] with t ht hh
    exact ⟨div_nonneg (le_of_lt hh) (pow_pos ht.1 k).le,ht.2⟩
  obtain ⟨b,hb',ht⟩ := one_limit (one.tuple_scalar
    (one.div identity (one.pow hb.1.known k))) isCompact_Icc hh
  rcases hb'.1.eq_or_lt with h|h
  · exact .inr (h.symm ▸ ht)
  left
  refine ⟨1/(b/2),by positivity,?_⟩
  filter_upwards [he,ht.eventually_const_lt (half_lt_self h)] with t he hh
  rw [lt_div_iff₀ (pow_pos he.1 k),mul_comm] at hh
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (half_pos h)]
  exact ⟨he.1,hh.le⟩

theorem Outward.served (O : D.Outward v k c e) (hv : InCube v)
    (W : Wedge D v k c δ C M R) (hm : M < C)
    (hb : Eligible (floorX k δ) (fun _ => δ) B) (hz : Actual R C M B Z) :
    SmallEnd k B ∨ ∃ P : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), D.Serves B Z P τ := by
  rcases eligible_order O.pos W.positive hb with hs|hs
  · exact .inl hs
  right
  obtain ⟨b,h⟩ := hb.1.finite
  have hp := (eligible_range O.pos W.positive hb).mono fun _ he => he.1
  rcases (le_of_tendsto_of_tendsto tendsto_const_nhds h
      (hp.mono fun _ h => h.le)).eq_or_lt with h₀|h₀
  · subst b
    have ho : Outer k C B Z := ⟨hb.1.known,tendsto_nhdsWithin_iff.mpr ⟨h,hp⟩,hs,
      hz.finite,hz.solves.mono fun _ h => h.1.trans hm.le⟩
    obtain ⟨P,hP⟩ := O.graph_supply hv W ho hz
    exact ⟨P,hP.mono fun _ hp => serves_graph D hp⟩
  exact ⟨_,Eventually.of_forall fun _ => serves_away D Z h h₀⟩

end Channel
end MonotoneChart
end STLC3
