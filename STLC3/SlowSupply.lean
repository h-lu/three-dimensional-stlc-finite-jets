/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChannelAdvance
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

def target (A H : ℝ → ℝ) (t : ℝ) := D.I (A t,t,Singular.height H t)

lemma target_limit (ha : Tendsto A (𝓝[>] 0) (𝓝 0)) (hh : FiniteGerm H) :
    Tendsto (D.target A H) (𝓝[>] 0) (𝓝 0) :=
  D.inv.tends.comp (ha.prodMk_nhds ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
    hh.height_limit))

lemma Outer.target_known (ha : Outer k C A H) : one.Tuple (D.target A H) := by
  have hx := ha.close.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun t => (A t,t,Singular.height H t)) (𝓝[>] 0) (𝓝 0) :=
    hx.prodMk_nhds ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ha.finite.height_limit)
  exact ((one.tuple_scalar ha.known).prod ((one.tuple_scalar identity).prod
    (one.tuple_scalar (one.mul identity ha.finite.known)))).apply ht D.inv.regular

def starters (X : System m) (i : Label m) : X.Supply :=
  (System.Supply.zero X).append (corner_cube i)

def triples (X : System m) (i : Label m) {v : Input m} (hv : InCube v) : X.Supply :=
  ((starters X i).append hv).append (corner_cube i)

lemma core_supply (ht : 0 < t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), D.core r ∈ (starters X i).sets t := by
  have hh : Tendsto (fun r : ℝ => ((0:State),r)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [hh.eventually (D.advance ht),self_mem_nhdsWithin] with r hs hr
  obtain ⟨s,hs,he⟩ := hs (by simp [D.Y.base.1,le_of_lt (show 0 < r from hr)])
  simp only [D.Y.base.2.1,D.Y.base.2.2] at he
  rw [core,← he]
  exact (System.Supply.zero X).add _ (show (0:State) ∈ (System.Supply.zero X).sets t from rfl) hs

lemma finish_at {S : X.Supply} (ht : 0 < t) :
    ∀ᶠ p in 𝓝 (0:State × ℝ), p.1 ∈ S.sets t → D.Y.T p.1 ≤ p.2 →
      D.I (p.2,D.Y.A p.1,D.Y.Z p.1) ∈ (S.append (corner_cube i)).sets t := by
  filter_upwards [D.advance ht] with p hs hp he
  obtain ⟨s,hs,hh⟩ := hs he
  rw [← hh]
  exact S.add _ hp hs

lemma finish_below {α : Type*} {l : Filter α} {q : α → State} {u : α → ℝ}
    {S : X.Supply} (ht : 0 < t) (a : ℝ)
    (ha : Tendsto A (𝓝[>] 0) (𝓝 0)) (hh : FiniteGerm H)
    (hq : Tendsto q l (𝓝 0)) (hu : Tendsto u l (𝓝[>] 0))
    (he : ∀ᶠ r in l, q r ∈ S.sets t ∧ D.Y.T (q r) ≤ A (u r) ∧ D.Y.A (q r) = u r ∧
      D.Y.Z (q r) < Singular.height H (u r)) :
    ∀ᶠ r in l, ∃ y ∈ (S.append (corner_cube i)).sets t,
      0 < F.gain a y (D.target A H (u r)) := by
  have hx := ha.comp hu
  have hz := D.Y.height.continuousAt.tendsto.comp hq
  rw [D.Y.base.2.2] at hz
  have hu' := hu.mono_right nhdsWithin_le_nhds
  have hp := hx.prodMk_nhds (hu'.prodMk_nhds (hh.height_limit.comp hu))
  have hr := hx.prodMk_nhds (hu'.prodMk_nhds hz)
  filter_upwards [he,(hq.prodMk_nhds hx).eventually (D.finish_at (S := S) ht),
    (hp.prodMk_nhds hr).eventually (D.inv.gain D.up a)] with r he hh hg
  have hs := hh he.1 he.2.1
  dsimp only [Function.comp_apply] at hs
  rw [he.2.2.1] at hs
  exact ⟨_,hs,hg rfl rfl he.2.2.2⟩


variable {D hv}

/-- The three pieces E, W, E at the endpoint of the admissible scales.
The middle time is fixed after the outer time bound has been chosen.
The supplies themselves are independent of A, H, B and that time. -/
theorem Outward.small_end (O : D.Outward v k c e) (hv : InCube v) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a C : ℝ) A H B, Outer k C A H → SmallEnd k B →
      D.Along v A H B → ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y ∈ (triples X i hv).sets τ,
        0 < F.gain a y (D.target A H t) := by
  filter_upwards [supply_fibres (triples X i hv),self_mem_nhdsWithin]
    with τ ht hp a C A H B ha hb hg
  obtain ⟨s,hs,hi,hl,hu⟩ := ((O.trial hv ha hb hg).and_eventually
    ((O.inside hv ha hb).and ((O.launches hv).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT (show 0 < τ from hp)))))).exists
  apply gains_fixed ht (ha.target_known D) hi.1
  apply D.finish_below (S := (starters X i).append hv) hp a
    (ha.close.mono_right nhdsWithin_le_nhds) ha.finite hl hi.1
  filter_upwards [hs,hi.2,D.core_supply hp] with r hs hr hh
  exact ⟨(starters X i).add hv hh (Ioo_subset_Icc_self hu),hr.2.le,rfl,hs⟩

end Channel
end MonotoneChart
end STLC3
