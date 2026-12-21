/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpotTrace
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

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {f g : ℝ × ℝ → ℝ} {a b : ℕ × ℕ} {c : ℝ}


def Regular (S : Spot) (f : ℝ × ℝ → ℝ) :=
  f =ᶠ[𝓝 0] 0 ∨ ∃ a c, c ≠ 0 ∧ S.Shows f a c

def Controlled (S : Spot) (f : ℝ × ℝ → ℝ) (M : Value tiny) :=
  S.atPlane f ≲ₐ M ∧ S.atPlane (Monom.dx f) ≲ₐ M ∧ S.atPlane (Monom.dy f) ≲ₐ M

lemma Controlled.trans (h : S.Controlled f M) (ht : M ≲ₐ R) : S.Controlled f R :=
  ⟨h.1.trans ht,h.2.1.trans ht,h.2.2.trans ht⟩

lemma Basic.at_zero (h : S.Basic) (he : f =ᶠ[𝓝 0] 0) : S.atPlane f = 0 := by
  have ht : Tendsto (fun s => ((S.q s).1,(S.q s).2.1)) (tiny : Filter ℝ) (𝓝 0) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _ |>.comp h.tends
  exact along_eq.mpr (ht.eventually he)

lemma Basic.flat_control (h : S.Basic) (he : f =ᶠ[𝓝 0] 0) (M : Value tiny) :
    S.Controlled f M := by
  have hh : fderiv ℝ f =ᶠ[𝓝 0] fderiv ℝ 0 := he.fderiv
  have hx : Monom.dx f =ᶠ[𝓝 0] 0 := by
    filter_upwards [hh] with x hx
    simp [Monom.dx,hx]
  have hy : Monom.dy f =ᶠ[𝓝 0] 0 := by
    filter_upwards [hh] with x hx
    simp [Monom.dy,hx]
  rw [Controlled,h.at_zero he,h.at_zero hx,h.at_zero hy]
  exact ⟨no_size _,no_size _,no_size _⟩

lemma Regular.control (he : S.Regular f) (hb : S.Basic) : S.Controlled f (S.atPlane f) := by
  rcases he with he|⟨a,c,hc,ht⟩
  · exact hb.flat_control he _
  have hh := (ht.size hb hc).2
  exact ⟨same _,(ht.radial.bound hb).trans hh,(ht.transverse.bound hb).trans hh⟩

end Spot
end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P Q : ℝ → State} {e e' : ℕ × ℕ} {E : Set (ℕ × ℕ)}
namespace Stable
variable (S : h.Stable V Ξ l r) (U : h.BetweenPowers V Ξ l r)
include S U

open FastSector
variable {g₀ : ℝ × ℝ → ℝ} {Y : Spot}

lemma regular (hc : tests (support g₀) ⊆ Ξ) (hg : AnalyticAt ℝ g₀ 0)
    (hb : Y.Basic) (hq : h.Inside l r Q)
    (hx : V.rad Q ≍ₐ Y.x) (hy : V.width Q ≍ₐ Y.y) : Y.Regular g₀ := by
  by_cases he : (support g₀).Nonempty
  · obtain ⟨a,ha,ht⟩ := S.monomial U hc he
    exact .inr ⟨a,_,ha.1,hb.shows hg ((ht _ hq).congr hx hy)⟩
  exact .inl (flat hg he)

end Stable
end Node
end Hierarchy.Family

end STLC3
