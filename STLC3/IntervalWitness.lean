/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AvoidZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set E} {f g : E × ℝ → ℝ} {r u ε a b t : ℝ} {x : E}

namespace Extrapolate

abbrev Index (E : Type) := E × ℝ × ℝ × ℝ

def box (K : Set E) (r : ℝ) :=
  K ×ˢ (Icc (-r) r) ×ˢ (Icc (-r) r) ×ˢ (Icc (-r) r)

def Test (f : E × ℝ → ℝ) (u ε : ℝ) (z : Index E) :=
  u ≤ |f (z.1,z.2.1)| → u ≤ z.2.2.2-z.2.2.1 →
    ∃ s ∈ Ioo z.2.2.1 z.2.2.2, ε < |f (z.1,s)|

lemma inside (ha : a ∈ Icc (-r) r) (hb : b ∈ Icc (-r) r) :
    Ioo a b ⊆ Icc (-r) r :=
  fun _ h => ⟨ha.1.trans h.1.le,h.2.le.trans hb.2⟩

omit [FiniteDimensional ℝ E] in
lemma witness (h : ∀ y ∈ K, ∀ s ∈ Icc (-r) r, AnalyticAt ℝ f (y,s)) (hu : 0 < u)
    (hx : x ∈ K) (ht : t ∈ Icc (-r) r) (ha : a ∈ Icc (-r) r) (hb : b ∈ Icc (-r) r)
    (hf : u ≤ |f (x,t)|) (hab : u ≤ b-a) :
    ∃ s ∈ Ioo a b, 0 < |f (x,s)| := by
  have hl : a < b := sub_pos.mp (hu.trans_le hab)
  by_contra! he
  have hz : AnalyticOnNhd ℝ (fun s => f (x,s)) (Icc (-r) r) :=
    fun s hs => (h x hx s hs).comp (f := fun s => (x,s)) (analyticAt_const.prod analyticAt_id)
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hl
  have hh : (fun s => f (x,s)) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact abs_nonpos_iff.mp (he t ht)
  have ht' := hz.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_Icc (inside ha hb hs) hh ht
  exact (abs_pos.mp (hu.trans_le hf)) ht'

omit [FiniteDimensional ℝ E] in
lemma local_test (h : ∀ y ∈ K, ∀ s ∈ Icc (-r) r, AnalyticAt ℝ f (y,s)) (hu : 0 < u)
    {z : Index E} (hz : z ∈ box K r) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), Test f u y.1 y.2 := by
  have hc : ContinuousAt (fun y : ℝ × Index E => |f (y.2.1,y.2.2.1)|) (0,z) :=
    ((h z.1 hz.1 z.2.1 hz.2.1).continuousAt.comp
      (f := fun y : ℝ × Index E => (y.2.1,y.2.2.1)) (by fun_prop)).abs
  rcases lt_or_ge |f (z.1,z.2.1)| u with hf|hf
  · exact (hc.tendsto.eventually_lt_const hf).mono fun _ he ht => (he.not_ge ht).elim
  rcases lt_or_ge (z.2.2.2-z.2.2.1) u with hab|hab
  · have ht : ContinuousAt (fun y : ℝ × Index E => y.2.2.2.2-y.2.2.2.1) (0,z) := by fun_prop
    exact (ht.tendsto.eventually_lt_const hab).mono fun _ he _ ha => (he.not_ge ha).elim
  obtain ⟨s,hs,hf⟩ := witness h hu hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hf hab
  have ht : ContinuousAt (fun y : ℝ × Index E => |f (y.2.1,s)|) (0,z) :=
    ((h z.1 hz.1 s (inside hz.2.2.1 hz.2.2.2 hs)).continuousAt.comp
      (f := fun y : ℝ × Index E => (y.2.1,s)) (by fun_prop)).abs
  have ha : ContinuousAt (fun y : ℝ × Index E => y.2.2.2.1) (0,z) := by fun_prop
  have hb : ContinuousAt (fun y : ℝ × Index E => y.2.2.2.2) (0,z) := by fun_prop
  have he : ContinuousAt (fun y : ℝ × Index E => y.1) (0,z) := continuousAt_fst
  filter_upwards [ha.tendsto.eventually_lt_const hs.1,hb.tendsto.eventually_const_lt hs.2,
    he.tendsto.eventually_lt ht hf] with y ha hb he
  exact fun _ _ => ⟨s,⟨ha,hb⟩,he⟩

omit [FiniteDimensional ℝ E] in
lemma compact_test (hk : IsCompact K)
    (h : ∀ y ∈ K, ∀ s ∈ Icc (-r) r, AnalyticAt ℝ f (y,s)) (hu : 0 < u) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ box K r, Test f u ε z := by
  have hc : IsCompact (box K r) := hk.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  exact (tube (P := fun y : ℝ × Index E => Test f u y.1 y.2) hc
    (b := 0) (fun _ hz => local_test h hu hz)).filter_mono nhdsWithin_le_nhds


lemma test_rel (hk : Rel (· ∈ K)) (hf : Func f) (r : ℝ) :
    Rel (fun z : ℝ × ℝ => ∀ v ∈ box K r, Test f z.1 z.2 v) := by
  have w := Func.fst (E := ℝ × ℝ) (F := Index E)
  have v := Func.snd (E := ℝ × ℝ) (F := Index E)
  have x := Func.fst.comp v
  have p := Func.snd.comp v
  have t := Func.fst.comp p
  have a := Func.fst.comp (Func.snd.comp p)
  have b := Func.snd.comp (Func.snd.comp p)
  have h : Rel (fun s : ℝ => s ∈ Icc (-r) r) :=
    ((Func.const (-r)).le Func.id).and (Func.id.le (Func.const r))
  have he := (hk.comp x).and ((h.comp t).and ((h.comp a).and (h.comp b)))
  have q := Func.fst (E := (ℝ × ℝ) × Index E) (F := ℝ)
  have s := Func.snd (E := (ℝ × ℝ) × Index E) (F := ℝ)
  have hv := (((a.comp q).lt s).and (s.lt (b.comp q))).and
    ((Func.snd.comp (w.comp q)).lt (hf.comp ((x.comp q).prod s)).abs)
  have u := Func.fst.comp w
  exact (he.imp ((u.le (hf.comp (x.prod t)).abs).imp ((u.le (b.sub a)).imp hv.ex))).univ

theorem power_test (hk : IsCompact K) (hr : Rel (· ∈ K)) (r : ℝ)
    (h : ∀ y ∈ K, ∀ s ∈ Icc (-r) r, AnalyticAt ℝ f (y,s)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ a ∈ Icc (-r) r,
      ∀ b ∈ Icc (-r) r, u ≤ b-a → (∀ s ∈ Ioo a b, |f (x,s)| ≤ u^k) →
      ∀ t ∈ Icc (-r) r, |f (x,t)| < u := by
  obtain ⟨g,hg,he⟩ := near_compact (hk.prod (isCompact_Icc (a := -r) (b := r)))
    (f := f) (fun _ hz => h _ hz.1 _ hz.2)
  have he' (x) (hx : x ∈ K) (t) (ht : t ∈ Icc (-r) r) :=
    he (x,t) (show (x,t) ∈ K ×ˢ Icc (-r) r from ⟨hx,ht⟩)
  obtain ⟨k,hk',hh⟩ := (test_rel hr hg r).power_corner (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact compact_test hk (fun x hx t ht => (h x hx t ht).congr (he' x hx t ht)) hu)
  refine ⟨k,hk',?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with u hh hu x hx a ha b hb hab hs t ht
  by_contra! hv
  rw [(he' x hx t ht).self_of_nhds] at hv
  obtain ⟨s,h₁,h₂⟩ := hh _ (right_mem_Ioc.mpr (pow_pos hu k))
    (x,t,a,b) ⟨hx,ht,ha,hb⟩ hv hab
  exact h₂.not_ge ((congrArg abs (he' x hx s (inside ha hb h₁)).self_of_nhds.symm).trans_le (hs s h₁))

end Extrapolate
end Tame
end STLC3
