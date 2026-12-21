/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowRoles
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

namespace SeparatedPowers
variable (U : h.SeparatedPowers V Ξ l r) (W : h.Stable V Ξ l r)
    (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X)
    (ht : H.tracePowers ⊆ Ξ) (hp : C.flip = V.sy)
include U W

include A hp

include ht in
lemma report (hh : P.roles = h.roles V l r)
    (he : ∀ Q, h.Inside l r Q → P.Leads (V.rad Q) (V.width Q))
    (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) : (f.spot C j ρ).Report P := by
  have hq := hj.slice W.bound hρ
  refine ⟨U.basic (A := A) W.toWindow hp hj hρ,?_,?_,?_⟩
  · rw [Record.x,Record.y f hp]
    exact he _ hq
  · intro e hn
    obtain ⟨a,_,ha⟩ := W.monomial U.between ((C.trace_subset _).trans ht) hn
    refine ⟨a,?_⟩
    rw [Record.x,Record.y f hp]
    exact ha _ hq
  intro d hd
  exact actual_role W.toWindow hp hj hρ (hh ▸ hd)

include hc hr

lemma valid (hh : P.roles = h.roles V l r) (hj : h.Present (l+1) (r-1) j)
    (hm : (C.carrier,false) ∈ P.roles) : P.Valid := by
  obtain ⟨g,hl,hg,_⟩ := hj.group ((Nat.sub_le _ _).trans W.bound)
  refine ⟨hr,hp,hh.symm ▸ role_h.mpr U.horizontal,hm,?_,?_⟩
  · intro d hd
    have hs := role_h.mp (show (d,true) ∈ h.roles V l r from hh ▸ hd)
    obtain ⟨x,hx⟩ := h.letter g hs.1
    have hj' := Present.index (h := h) x ((Nat.le_succ _).trans hl) (hg.trans_le (Nat.sub_le r 1))
    have ha := U.active W.toWindow A hc hr hp hj'
    have he := of_horizontal W.toWindow hp hj' (hx.symm ▸ hs.2)
    rw [← hx]
    exact (ha.horizontal_speed he).1
  intro d hd
  have hs := role_v.mp (show (d,false) ∈ h.roles V l r from hh ▸ hd)
  obtain ⟨x,hx⟩ := h.letter g hs.1
  have hj' := Present.index (h := h) x hl hg
  have hj'' := hj'.extend (Nat.le_succ _) (Nat.sub_le _ _)
  have ha := U.active W.toWindow A hc hr hp hj''
  obtain ⟨n,hv⟩ := of_vertical W.toWindow hp hj'' (hx.symm ▸ hs.2)
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  rw [← hx,V.height_eq hv.1]
  exact (ha.vertical_speed hv h₀ (U.interior W.toWindow A hc hr hp hj' _ h₀)).1

end SeparatedPowers
end Node
end Hierarchy.Family

end STLC3
