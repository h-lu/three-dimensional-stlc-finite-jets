/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RoleChain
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

lemma Pattern.constant_form (h : S.Basic) (hp : P.key ≠ 0) (hz : P.a = 0) :
    P.G S = S.y^P.b := by
  rw [P.positive_form h hp hz.ge]
  rw [Pattern.a,ite_eq_right hp] at hz
  rw [show P.key.1-V.cap = 0 by omega,pow_zero,one_mul]

namespace Spot

lemma Basic.same_height (h : S.Basic) (hd : D.Basic) (hp : P.key ≠ 0)
    (hz : P.a = 0) (hy : S.y ∼ₐ D.y) : P.G S ∼ₐ P.G D := by
  rw [Pattern.constant_form h hp hz,Pattern.constant_form hd hp hz]
  exact hy.pow _

lemma Basic.light_scale (h : S.Basic) (ha : P.Quiet)
    (hg : P.G S ≲ₐ R) (hr : T*S.x ≲ₐ R) : S.RadialScale P T R :=
  ⟨hg,.inr ha,((h.narrow.trans h.small.weak).bounded _).trans hr⟩

lemma Reads.transfer (hs : S.Reads P R r) (hg : P.G S - P.G D ≪ₐ R)
    (hq : S.Q C - D.Q C ≪ₐ R) : D.Reads P R r :=
  (hq.reverse.step hs).step (hg.scaled_sub (scalar_size _ _))

lemma Reads.size (hs : S.Reads P R r) (hg : P.G S ≲ₐ R) : S.Q C ≲ₐ R :=
  add_diff hs.weak ((scalar_size _ _).unit_mul hg)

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
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {M : Value tiny} 
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : 0 < C.ε)
include D₀ ha hk hn
variable (hp : P.key ≠ 0) {x z : Fin n} {σ : ℝ}
variable (U : h.Free P g l r)
include U

variable (hz : P.a = 0)
include hp hz

lemma through_horizontal (hj : h.Centered P g l r false j)
    (hj' : h.Centered P g l r false j') (he : j < j')
    (hh : Gap f P j j' ∨ ∃ u v, h.Complete P g l r true j u v j')
    (hr : h.groupCharge g*(f.spot C j' 0).x ≲ₐ P.G (f.spot C j' 0)) :
    P.B (i j) = P.B (i j') := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hc : (f.spot C j 1).Close (f.spot C j' 0) 0 ∨
      (f.spot C j 1).HPath (f.spot C j' 0) P (h.groupCharge g) := by
    rcases hh with hg|⟨u,v,J⟩
    · exact .inl (W.cross A hj.cell hj'.cell ⟨he,hj.active,hj'.active,hg⟩).1
    exact .inr (W.bridge A hj.toPlay hj'.toPlay J.path J.before J.after J.first J.last)
  have hs := (W.point hj.cell h₁).toBasic
  have hd := (W.point hj'.cell h₀).toBasic
  have hg := hs.same_height hd hp hz (hc.elim (fun h => h.lateral) (fun h => h.level))
  have ht := ((W.follows hj.cell hj'.cell he h₁ h₀).sx hn).weak
  have hu := (ht.mul_left _).trans hr
  have hf := W.reads A D₀ ha hk hn U hj h₁ hg.upper hu
  have hl := W.reads A D₀ ha hk hn U hj' h₀ (same _) hr
  apply Spot.Reads.unique (hf.transfer hg.error _) hl (same _) hp hd
  rcases hc with hc|hc
  · exact (hc.signed C (no_size _) (W.outbound A D₀ ha hk hn hj' h₀ (same _) hr).1).2
  exact hc.travel _ (hs.light_scale ha hg.upper hu) (hd.light_scale ha (same _) hr)
    (hf.size hg.upper)

end Clear
end Node
end Hierarchy.Family

end STLC3
