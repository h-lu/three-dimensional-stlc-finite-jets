/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlanarChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

def PureY (S : Spot) (g : ℝ × ℝ → ℝ) (k : ℕ) :=
  0 < k ∧ (0,k) ∈ front (support g) ∧ S.atPlane g ≍ₐ S.y^k ∧
    S.atPlane (Monom.dy g) ≍ₐ S.y^k

def FrontTerm (S : Spot) (g : ℝ × ℝ → ℝ) :=
  (support g).Nonempty → ∃ a ∈ front (support g), First (support g) a S.x S.y

lemma FrontTerm.regular (hr : S.FrontTerm u₀) (hb : S.Basic) (hf : AnalyticAt ℝ u₀ 0) :
    S.Regular u₀ := by
  by_cases he : (support u₀).Nonempty
  · obtain ⟨a,ha,ht⟩ := hr he
    exact .inr ⟨a,_,ha.1,hb.shows hf ht⟩
  exact .inl (flat hf he)

lemma Basic.pure (h : S.Basic) (hf : AnalyticAt ℝ u₀ 0) (hz : u₀ 0 = 0)
    (hr : S.FrontTerm u₀) (hx : S.atPlane (Monom.dx u₀) ≪ₐ S.atPlane u₀)
    (hn : S.atPlane u₀ ≠ 0) : ∃ k, S.PureY u₀ k := by
  have he : (support u₀).Nonempty := by
    by_contra he
    exact hn (h.at_zero (flat hf he))
  obtain ⟨⟨a,b⟩,ha,ht⟩ := hr he
  have hc : Taylor.cell u₀ a b ≠ 0 := ha.1
  have hs := h.shows hf ht
  have hg := hs.size h hc
  have h₁ : a = 0 := by
    by_contra hh
    have hd := hs.radial.size h (mul_ne_zero (Nat.cast_ne_zero.mpr hh) hc)
    exact hx.not_ge hn (hg.1.trans hd.2)
  subst a
  have hb : b ≠ 0 := by
    intro hb
    subst b
    have hh : S.atPlane u₀ ≪ₐ 1 := by
      have hq : Tendsto (fun s => ((S.q s).1,(S.q s).2.1)) (tiny : Filter ℝ) (𝓝 0) :=
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _ |>.comp h.tends
      exact infinitesimal.mpr (show Tendsto _ _ (𝓝 0) by
        simpa only [hz] using! hf.continuousAt.tendsto.comp hq)
    exact hh.not_ge one_ne_zero (by simpa [val] using hg.2)
  have hd := hs.transverse.size h (mul_ne_zero (Nat.cast_ne_zero.mpr hb) hc)
  exact ⟨b,Nat.pos_of_ne_zero hb,ha,by simpa [val] using hg,by simpa [val] using hd⟩

lemma Basic.zero_trace (h : S.Basic) (hf : AnalyticAt ℝ u₀ 0) (hz : u₀ 0 = 0)
    (hr : S.FrontTerm u₀) (hx : S.atPlane (Monom.dx u₀) ≪ₐ R)
    (hy : S.atPlane (Monom.dy u₀) ≪ₐ R) : S.atPlane u₀ ≪ₐ R := by
  by_contra hh
  have hu := not_not.mp (mt smaller hh)
  have hn : S.atPlane u₀ ≠ 0 := fun he => hh (he.symm ▸ no_cost _)
  obtain ⟨k,hk⟩ := h.pure hf hz hr (hx.trans hu) hn
  exact (hy.trans hu).not_ge hn (hk.2.2.1.1.trans hk.2.2.2.2)

end Spot
end FastSector

end STLC3
