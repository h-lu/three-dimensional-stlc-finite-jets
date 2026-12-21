/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ThreadExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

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


structure Centered (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ)
    (τ : Bool) (j : Fin n) : Prop extends h.Play P g l r τ j where
  earlier : ∃ x, h.Play P g l r (!τ) x ∧ x < j
  later : ∃ y, h.Play P g l r (!τ) y ∧ j < y

end Node
end Hierarchy.Family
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
include W


lemma cycle (τ : Bool) (ht : l ≤ t) (hr : t < r) :
    ∃ j, h.Play P g t (t+1) τ j ∧ h.Selected j := by
  have hd : ∃ d, (d,τ) ∈ P.roles := by
    cases τ
    · exact ⟨_,W.zone.valid.carrier⟩
    exact ⟨_,W.zone.valid.ref⟩
  obtain ⟨d,hd⟩ := hd
  obtain ⟨j,hj,rfl,hs⟩ := W.pick hd ht hr
  exact ⟨j,⟨hj,hd⟩,hs⟩

lemma center (hj : h.Play P g c e τ j) (hl : l < c) (hr : e < r) (he : c ≤ e) :
    h.Centered P g l r τ j := by
  obtain ⟨x,hx,_⟩ := W.cycle (!τ) (le_refl _) (hl.trans_le (he.trans hr.le))
  obtain ⟨y,hy,_⟩ := W.cycle (!τ) (hl.le.trans he) hr
  exact ⟨hj.extend hl.le hr.le,
    ⟨x,hx.extend le_rfl (by omega),hx.cell.before hj.cell hl⟩,
    ⟨y,hy.extend (by omega) hr,hj.cell.before hy.cell le_rfl⟩⟩

lemma selected (hd : (d,τ) ∈ P.roles) (hs : l+3 ≤ r) :
    ∃ j, h.Centered P g l r τ j ∧ i j = d ∧ h.Selected j := by
  obtain ⟨j,hj,hm,hd'⟩ := W.pick (t := l+1) hd (by omega) (by omega)
  exact ⟨j,W.center ⟨hj,hm.symm ▸ hd⟩ (by omega) (by omega) (by omega),hm,hd'⟩

end Clear
end Node
end Hierarchy.Family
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


lemma q_lower (hj : h.Centered P g l r true j)
    (hq : (f.spot C j 0).Q C ≤ 0) {M : Value tiny}
    (ha : P.G (f.spot C j 0) ≲ₐ M) (ht : f.slotCharge j*(f.spot C j 0).x ≲ₐ M) :
    (f.spot C j 0).Q C ≲ₐ M := by
  have hh := W.point hj.cell (left_mem_Icc.mpr zero_le_one)
  have hu := ((W.charge hj.cell).2.mul_right _).trans ht
  rcases le_total 0 (C.ε*(P.a:ℝ)) with he|he
  · obtain ⟨x,hx,hx'⟩ := hj.earlier
    obtain ⟨z,y,_,hz,J,hy,hg⟩ := hj.toPlay.enter hx hx'
    have hw := W.turn_in A hz.cell J.start.cell hz.mem J.start.mem hy hg
    have hf : (f.spot C y 0).HPath (f.spot C j 0) P (h.groupCharge g) := by
      rcases J.order.eq_or_lt with rfl|hj'
      · exact ⟨hh,hh,fun _ => .of_le hh.xp.le le_rfl,fun _ => .of_le hh.xp.le le_rfl,
          equivalent_self _,fun _ _ _ _ => by rw [sub_self]; exact no_cost _⟩
      exact (W.h_segment A J.start).trans (W.h_middle A J hj')
    exact hw.q_lower hh hf.level (W.charge J.start.cell).1 (hf.profile_start he) (.inl hf) hq ha hu
  obtain ⟨x,hx,hx'⟩ := hj.later
  obtain ⟨y,z,_,hz,J,hy,hg⟩ := hj.toPlay.leave hx hx'
  have hw := W.turn_out A J.stop.cell hz.cell J.stop.mem hz.mem hy hg
  have hf := W.h_whole A J
  exact hw.q_lower hh hf.level.symm (W.charge J.stop.cell).1 (hf.profile_end he) (.inr hf) hq ha hu

end Clear
end Node
end Hierarchy.Family

end STLC3
