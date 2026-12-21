/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CycleCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

variable {p : ℕ}

def crop (B : Portion κ n) (e : Fin p → Fin n) : Portion κ p :=
  { B with A := B.A ∘ e, l := B.l ∘ e }

lemma short_of_span {B : Portion κ n}
    (h : ∀ i, along tiny (B.slot i).span ≪ₐ 1) : B.T ≪ₐ 1 := by
  apply infinitesimal.mpr
  change Tendsto (fun s => ∑ i, (B.slot i).span s) (tiny : Filter ℝ) (𝓝 0)
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => infinitesimal.mp (h i))

lemma Geometry.crop (h : B.Geometry m) {e : Fin p → Fin n} (he : Straight e) :
    (B.crop e).Geometry m := by
  obtain ⟨L,hl,ht⟩ := h.closure
  exact ⟨fun i j hij => h.reduced _ _ (he i j hij),
    fun i j hij => h.linked _ _ (he i j hij), fun i => h.checked (e i),
    ⟨L,hl,ht.mono fun _ hs i => hs (e i)⟩,short_of_span (fun i => h.length (e i))⟩

lemma Budget.crop (h : B.Budget) (e : Fin p → Fin n) :
    (B.crop e).Budget := fun i => h (e i)

lemma Marks.crop (h : B.Marks) (e : Fin p → Fin n) :
    (B.crop e).Marks :=
  ⟨h.some,fun i => h.low (e i),fun i => h.high (e i)⟩

theorem marked_count (k m : ℕ) : ∃ N : ℕ, 0 < N ∧
    ∀ {κ : Type} [Fintype κ] {n : ℕ} (B : Portion κ n), Fintype.card κ = k →
      B.Geometry m → B.Budget → B.Marks → Limited (fun i j => ¬B.good i j) 23 →
      ¬ Blocks univ N (Cycle B.l B.E) := by
  obtain ⟨p,hp,h⟩ := clean_count k m
  refine ⟨(23+1)*p,by omega,?_⟩
  intro κ _ n B hk hg hb hm he hw
  obtain ⟨a,b,hab,hc,hd⟩ := hw.clean (P := fun i j => ¬B.good i j) hp @he
  obtain ⟨q,e,hs,hu,ht⟩ := hc.cut hab
  refine h (B.crop e) hk (hg.crop hs) (hb.crop e) (hm.crop e) ?_ ht
  intro i j hij
  exact not_not.mp (hd _ _ (hu i).1 (hu j).2 (hs _ _ hij))

end Portion
end Transport
end STLC3
