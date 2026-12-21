/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpotRoles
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

open Monom
variable {Ω : Set (Label m × Bool)} {d : Label m × Bool} {e : ℕ × ℕ} {S : Spot}

namespace Pattern
variable (P : Pattern C)


lemma value (h : S.Basic) (hn : P.key ≠ 0) :
    P.G S * S.x^V.cap = val P.key S.x S.y := by
  rw [G,ite_eq_right hn,div_mul_cancel₀ _ (pow_ne_zero _ h.xp.ne')]

lemma congr (D : Spot) (hx : S.x ∼ₐ D.x) (hy : S.y ∼ₐ D.y) : P.G S ∼ₐ P.G D := by
  unfold G
  split
  · exact equivalent_self _
  exact (val_equiv _ hx hy).div (hx.pow _)

lemma limit (h : S.Basic) (hr : AxisChoice.Ready F X)
    (hs : ∀ d ∈ P.roles, S.Role V d) : P.G S ≲ₐ S.y := by
  by_cases hn : P.key = 0
  · rw [G,ite_eq_left hn]; exact no_size _
  obtain ⟨w,hw⟩ := h.fits
  obtain ⟨d,hd,a,ha,he⟩ := P.mem hn
  have ht := ((C.transverse_bound hr w d.1).2 a.1 a.2 ha)
  have hy := grain_below ht
  rw [PlaneWeight.level,add_assoc,pow_add,show w.x*a.1+w.y*a.2 = wt w a from by
    simp [wt,PlaneWeight.level],← val_wt] at hy
  have hh := (hs _ hd).delay hw h
  have hb : val a S.x S.y ≲ₐ val a w.R w.S :=
    (hw.1.1.pow _).mul (hw.2.1.pow _)
  have hm := ((hh.mul hb).trans hy).trans hw.2.2
  apply Dominated.cancel _ (pow_ne_zero V.cap h.xp.ne')
  rw [P.value h hn,← he,val_add,Lens.shift_eq h,mul_right_comm]
  exact hm.mul_right _

lemma nonempty (ht : P.Leads S.x S.y) (hn : P.key ≠ 0) :
    First (C.joint P.roles) P.key S.x S.y := by
  rcases ht with he|he
  · exact he
  exact (he ⟨_,P.mem hn⟩).elim

lemma raw (h : S.Basic) (ht : P.Leads S.x S.y) (hd : d ∈ P.roles)
    (hs : (support (C.G d.1)).Nonempty → ∃ a, First (support (C.G d.1)) a S.x S.y) :
    Lens.timeScale (V := V) d S * S.atPlane (C.G d.1) -
      scalar tiny (C.gain P.key d) * P.G S ≪ₐ P.G S := by
  by_cases hn : P.key = 0
  · have hz := (h.pool_absent (A := C.series) (C.G_an d.1) (P.nil hn) hd).2
    change S.atPlane (C.G d.1) = 0 at hz
    rw [hz,G,ite_eq_left hn,mul_zero,mul_zero,sub_zero]
    exact no_cost _
  have he := h.pool_read (A := C.series) (C.G_an d.1) (P.nonempty ht hn) hd hs
  rw [← P.value h hn,Lens.shift_eq h,mul_right_comm,← mul_assoc (scalar _ _),← sub_mul] at he
  exact he.cancel (pow_ne_zero _ h.xp.ne')

end Pattern
end FastSector

end STLC3
