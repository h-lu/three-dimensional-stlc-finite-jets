/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OuterFinish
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

namespace Wedge
variable (W : Wedge D v k c δ C M R) (O : D.Outward v k c e)
include W O

lemma test (ha : Outer k C A H) (hi : D.InitialRate v A H) :
    Test R (floorX k δ) (fun _ => δ) C A H := by
  refine ⟨ha.known,ha.finite,?_⟩
  filter_upwards [ha.region O.pos W.positive,ha.bound,ha.pos,W.link,hi] with t ht hh hp hw hi
  obtain ⟨hf,he⟩ := hw (A t) ht _ (abs_le.mp hh)
  have hc := O.rise
  change D.climb v (A t,t,t*H t) < speed H t * D.across v (A t,t,t*H t) at hi
  rw [he] at hi
  exact ⟨ht,abs_le.mp hh,lt_of_mul_lt_mul_right hi (le_trans (by positivity) hf)⟩

lemma between (ha : Outer k C A H) (hb : Eligible (floorX k δ) (fun _ => δ) B)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ uIcc (A t) (B t), row R t (H t) x < speed H t) :
    D.Along v A H B := by
  filter_upwards [W.link,h,ha.region O.pos W.positive,hb.2,ha.bound,self_mem_nhdsWithin]
    with t hW ht ha hb hh hp x hx
  have hr := uIcc_subset_Icc ha hb hx
  obtain ⟨hf,he⟩ := hW x hr _ (abs_le.mp hh)
  have hc := O.rise
  have hx' := (floor_mem O.pos hp W.positive).1.trans_le hr.1
  exact he.trans_lt (mul_lt_mul_of_pos_right (ht x hx) (lt_of_lt_of_le (by positivity) hf))

lemma assigned (hv : InCube v) (hm : M < C)
    (hb : Eligible (floorX k δ) (fun _ => δ) B) (hz : Actual R C M B Z) :
    ∃ P : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) A H, Outer k C A H →
      D.Along v A H B → (∀ᶠ t in 𝓝[>] (0:ℝ), Singular.height Z t < Singular.height H t) →
        ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y ∈ P.sets τ, 0 < F.gain a y (D.target A H t) := by
  rcases O.served hv W hm hb hz with hs|⟨P,hP⟩
  · refine ⟨triples X i hv,?_⟩
    filter_upwards [O.small_end hv] with τ ht a A H ha hg _
    exact ht a C A H B ha hs hg
  refine ⟨(P.append (corner_cube i)).union ((P.union (starters X i)).append hv),?_⟩
  filter_upwards [hP,self_mem_nhdsWithin] with τ hp ht a A H ha hg hh
  rcases one.dichotomy hb.1.known ha.known with h|h
  · have he := (eligible_range O.pos W.positive hb).mono fun _ h' => h'.1
    filter_upwards [hp.finish ht a ha hz.finite he h hh] with t hu
    obtain ⟨y,hy,hu⟩ := hu
    exact ⟨y,Or.inl hy,hu⟩
  filter_upwards [O.finish hv ht a ha hb.1 hz.finite hp hg h hh] with t hu
  obtain ⟨y,hy,hu⟩ := hu
  exact ⟨y,Or.inr hy,hu⟩

end Wedge

/-- The fixed supply for a fast and a slow field. The comparison is
in the original frame for every fixed horizontal penalty. The supply
precedes the time bound, the penalty, and both target functions. -/
theorem Outward.sources (O : D.Outward v k c e) (hv : InCube v) (C₀ : ℝ) :
    ∃ P : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) A H,
      Outer k C₀ A H → D.InitialRate v A H →
        ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y ∈ P.sets τ, 0 < F.gain a y (D.target A H t) := by
  let M := |e/c| + 1
  let C := max C₀ M + 1
  have hc : M < C := (le_max_right _ _).trans_lt (lt_add_one _)
  have hc' : C₀ < C := (le_max_left _ _).trans_lt (lt_add_one _)
  obtain ⟨δ,R,W⟩ := O.wedge (lt_add_one _) hc
  obtain ⟨s,Z,hs,hw⟩ := W.strip.actual_positions
  choose P hP using fun j : ↥s => W.assigned O hv hc (hs j).1 (hs j).2
  refine ⟨System.Supply.pool P,?_⟩
  filter_upwards [eventually_all.mpr hP] with τ ht a A H h hi
  have ha : Outer k C A H := { h with bound := h.bound.mono fun _ h => h.trans hc'.le }
  obtain ⟨j,_,hh⟩ := hw A H (W.test O ha hi)
  have hg := W.between O ha (hs j).1 (hh.mono fun _ h => h.2)
  filter_upwards [ht j a A H ha hg (hh.mono fun _ h => h.1)] with t he
  obtain ⟨y,hy,hy'⟩ := he
  exact ⟨y,System.Supply.in_pool P j τ hy,hy'⟩

end Channel
end MonotoneChart
end STLC3
