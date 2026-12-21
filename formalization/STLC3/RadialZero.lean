/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceGap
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


namespace Pattern.Quiet
variable {P : Pattern C} (h : P.Quiet)
include h

lemma exists_lateral (hv : P.Valid) (hn : P.key ≠ 0) :
    ∃ i, (i,false) ∈ P.roles ∧ P.B i ≠ 0 := by
  obtain ⟨⟨i,_|_⟩,hi,hb⟩ := P.realized hn fun _ hd => hv.speed hd
  · exact ⟨i,hi,hb⟩
  exact (hb (h i hi)).elim

lemma degree (hv : P.Valid) (hn : P.key ≠ 0) : 0 < P.b := by
  obtain ⟨_,_,hb⟩ := h.exists_lateral hv hn
  exact (P.B_order hb).1

end Pattern.Quiet

lemma Fan.cheap (H : Fan F X) :
    ∀ᶠ K : ℝ in atTop, ∀ (V : View H) (C : Lens V), C.Cheap K :=
  eventually_all.mpr fun _ => eventually_all.mpr fun C => C.cheap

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

variable {d' : Label m}

lemma compare (hs : l+3 ≤ r) (hk : C.Cheap K)
    (hd : (d,true) ∈ P.roles) (he : (d',true) ∈ P.roles) : P.A d ≤ P.A d' := by
  by_cases hh : d' = d
  · rw [hh]
  obtain ⟨j,hj,rfl,hm⟩ := W.selected hd hs
  have ha := W.charged A hj.cell hj.mem (left_mem_Icc.mpr zero_le_one)
  have hc := W.zone.valid.carrier
  have hn := (ha.distinct hj.mem hc).symm
  exact ha.cheaper hk (zero_lt_one.trans_le f.lower) hc he
    (hm.test A C (W.zone.members _ hc) hn)
    (hm.test A C (W.zone.members _ he) hh)
    (fun hq => W.q_lower A hj hq (first (P.nn ha.toBasic) (mul_pos ha.pos ha.xp).le)
      (last (P.nn ha.toBasic) (mul_pos ha.pos ha.xp).le))

theorem quiet (hs : l+3 ≤ r) (hk : C.Cheap K) : P.Quiet := by
  intro d hd
  have he := W.zone.valid.ref
  exact (le_antisymm (W.compare A hs hk hd he) (W.compare A hs hk he hd)).trans P.A_ref

end Clear
end Node
end Hierarchy.Family

end STLC3
