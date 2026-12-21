/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorPattern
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


def a : ℤ := if P.key = 0 then 0 else (P.key.1:ℤ) - V.cap
def b := P.key.2
def G (S : Spot) := if P.key = 0 then 0 else val P.key S.x S.y / S.x^V.cap
def main (d : Label m × Bool) := C.gain P.key d / C.speed d
def A (i : Label m) := P.main (i,true)
def B (i : Label m) := P.main (i,false)
def Leads (x y : Value tiny) := First (C.joint P.roles) P.key x y ∨ ¬(C.joint P.roles).Nonempty

lemma key_ne (h : e ∈ C.joint Ω) : e ≠ 0 := by
  obtain ⟨⟨i,_|_⟩,_,hc⟩ := pool_iff.mp h
  · exact fun he => by simpa [he] using (V.coeff_v _ _ _ hc).1
  exact fun he => by simpa [he] using V.coeff_h _ _ _ hc

lemma nil (h : P.key = 0) : ¬(C.joint P.roles).Nonempty :=
  P.valid.elim (fun hh => (key_ne hh.1 h).elim) And.right

lemma mem (h : P.key ≠ 0) : P.key ∈ C.joint P.roles :=
  P.valid.elim And.left (fun hh => (h hh.1).elim)

lemma main_ne (hc : P.main d ≠ 0) : C.gain P.key d ≠ 0 :=
  fun hh => hc (by rw [main,hh,zero_div])

lemma positive (hk : P.key ≠ 0) (h : S.Basic) : 0 < P.G S := by
  rw [G,ite_eq_right hk]
  exact div_pos (val_pos _ h.xp h.yp) (pow_pos h.xp _)

lemma nn (h : S.Basic) : 0 ≤ P.G S := by
  by_cases hk : P.key = 0
  · simp [G,hk]
  exact (P.positive hk h).le

lemma A_pos (ha : P.A i ≠ 0) : 0 < P.a := by
  have hh := V.coeff_h _ _ _ (P.main_ne ha)
  have hn : P.key ≠ 0 := fun he => by simp [he] at hh
  rw [a,ite_eq_right hn]
  omega

lemma B_order (hb : P.B i ≠ 0) : 0 < P.b ∧ 0 ≤ P.a + V.height i := by
  have ht := V.coeff_v _ _ _ (P.main_ne hb)
  have hn : P.key ≠ 0 := fun he => by simpa [he] using ht.1
  rw [a,b,ite_eq_right hn]
  omega

lemma A_ref : P.A V.ref.val = 0 := by rw [A,main,C.gain_reference,zero_div]

lemma B_carrier (hr : AxisChoice.Ready F X) (ho : V.order C.carrier = some k)
    (ha : P.a = 0) : P.B C.carrier = 0 := by
  by_contra hn
  have he := (P.B_order hn).1
  unfold a at ha
  split at ha
  next hh => simp [b,hh] at he
  exact P.main_ne hn (C.gain_carrier hr ho (by omega))

lemma realized (hn : P.key ≠ 0) (hs : ∀ d ∈ P.roles, C.speed d ≠ 0) :
    ∃ d ∈ P.roles, P.main d ≠ 0 := by
  obtain ⟨d,hd,hc⟩ := pool_iff.mp (P.mem hn)
  exact ⟨d,hd,div_ne_zero hc (hs _ hd)⟩

end Pattern
end FastSector

end STLC3
