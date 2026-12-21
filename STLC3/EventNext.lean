/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OutwardEvent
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

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable (hk : C.Room K 2) (hj : h.Event P g l r j)
include hj

omit A in
lemma event_pos : 0 < eventSize f C j :=
  (W.point hj.cell (right_mem_Icc.mpr zero_le_one)).weight W.zone.valid hj.mem

omit A in
lemma event_small : eventSize f C j ≪ₐ 1 :=
  (W.point hj.cell (right_mem_Icc.mpr zero_le_one)).unit W.zone.valid hj.mem

omit A in
lemma event_radius : h.groupCharge g*(f.spot C j 1).x ≪ₐ f.slotCharge j*eventSize f C j :=
  (W.charge hj.cell).2.mul_faint hj.high

lemma event_mass : (f.spot C j 1).mass ≲ₐ f.slotCharge j*eventSize f C j :=
  (W.guard A hj.toCentered _ (right_mem_Icc.mpr zero_le_one)).control _
    hj.level.1 (W.event_radius hj).weak (same _)

include hk in
lemma event_next :
    ∃ y τ, h.Play P g l r τ y ∧ f.Adjoins j y ∧
      C.unit (i y,τ) (f.spot C j 1) ≲ₐ eventSize f C j := by
  obtain ⟨x,hx,he⟩ := hj.later
  obtain ⟨y,_,hy,hjy,hh⟩ := hj.toPlay.next hx he
  have hc := hy.elim (fun h => h.cell) (fun h => h.cell)
  have hu := hy.elim Play.active Play.active
  obtain ⟨hd,hv⟩ := W.cross A hj.cell hc ⟨hjy,hj.active,hu,hh⟩
  have ha : f.Adjoins j y := by
    refine hv.resolve_right fun h' => ?_
    exact unit_of_ne (h.group_positive g).ne' (h'.trans
      ((W.event_mass A hj).trans ((W.charge hj.cell).1.mul_bound (W.event_small hj).weak)))
  rcases hy with hy|hy
  · have hb := (W.joinL A hk hj.toCentered hy hjy hh hj.level.1 (W.event_radius hj).weak).2
    have hp := (W.charge hj.cell).1.trans (W.charge hy.cell).2
    exact ⟨y,false,hy,ha,((hp.mul (hd.coord C (i y,false)).upper).trans hb).remove_left
      (f.slotCharge_pos j).ne'⟩
  exact ⟨y,true,hy,ha,(W.zone.valid.d_size hy.mem _).1.trans hj.high.weak⟩

include hk in
lemma event_cancel :
    ∃ y, h.Cell g l r y ∧ f.Adjoins j y ∧
      ∃ σ u, (f.spot C j 1).Cancel (C.vector (i j)) (C.vector (i y)) σ 1 u ∧
      σ*eventSize f C j ≲ₐ 1 ∧ u ≲ₐ 1 ∧
      u*(f.spot C j 1).bracket (C.vector (i j)) (C.vector (i y))*eventSize f C j ≲ₐ
        f.slotCharge j := by
  obtain ⟨y,τ,hy,he,hu⟩ := W.event_next A hk hj
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hs := W.charged A hj.cell hj.mem h₁
  have hv := (W.phase A hj.cell hj.mem).lateral_price h₁
  have hb := W.event_mass A hj
  have hz := hs.z_err hb (same _)
  have hh := (hu.mul_right _).faint hz
  have hf := hs.freeze hs.valid hj.mem hb hj.level.1 hv hz
  have hg := hs.freeze hs.valid hy.mem hb hj.level.1 hv hh
  exact ⟨y,hy.cell,he,hf.scaled hg hs.toBasic (W.event_pos hj).ne' hu
    (hs.area_lower hs.valid hy.mem (hh.trans hv))⟩
end Clear
end Node
end Hierarchy.Family

end STLC3
