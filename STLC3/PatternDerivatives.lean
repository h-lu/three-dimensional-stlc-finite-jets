/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PatternJets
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


lemma Entry.regular (h : Entry (C := C) S d) (hb : S.Basic) : S.Regular (C.G d.1) := by
  by_cases he : (support (C.G d.1)).Nonempty
  · obtain ⟨a,ha⟩ := h he
    exact .inr ⟨a,_,ha.1,hb.shows (C.G_an _) ha⟩
  exact .inl (flat (C.G_an _) he)

lemma main_key (hd : d ∈ P.roles) (hc : P.main d ≠ 0) : P.key ≠ 0 :=
  key_ne (Ω := P.roles) (C := C) (pool_iff.mpr ⟨d,hd,P.main_ne hc⟩)

lemma first_derivatives (h : S.Basic) (ht : P.Leads S.x S.y) (hd : d ∈ P.roles)
    (hs : Entry (C := C) S d) :
    P.Scaled S d (Monom.dx (C.G d.1)) ((P.index d).1 * P.main d) ∧
    P.Scaled S d (Monom.dy (C.G d.1)) ((P.index d).2 * P.main d) := by
  by_cases hc : P.main d = 0
  · have hh := P.scaled h ht hd hs
    have hr := (hs.regular h).control h
    rw [Scaled,hc,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero] at hh
    simp only [Scaled,hc,mul_zero,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero]
    exact ⟨(hr.2.1.mul_left _).faint hh,(hr.2.2.mul_left _).faint hh⟩
  obtain ⟨he,hg⟩ := P.scaled_main h ht hd hc
  rw [main,← mul_div_assoc,← mul_div_assoc]
  exact ⟨P.scaled_factor h (P.main_key hd hc) he hg.radial,
    P.scaled_factor h (P.main_key hd hc) he hg.transverse⟩

lemma x_index_h (i : Label m) :
    (P.index (i,true)).1 * P.A i = ((P.a:ℝ)-1) * P.A i := by
  by_cases he : P.A i = 0
  · simp [he]
  have hh := V.coeff_h _ _ _ (P.main_ne he)
  have hn : P.key ≠ 0 := fun h => by simp [h] at hh
  rw [index,View.shift_h,Prod.fst_sub,a,ite_eq_right hn]
  congr 1
  exact_mod_cast (show ((P.key.1-(V.cap+1):ℕ):ℤ) = (P.key.1:ℤ) - V.cap - 1 by omega)

lemma x_index_v (i : Label m) :
    (P.index (i,false)).1 * P.B i = ((P.a:ℝ)+V.height i) * P.B i := by
  by_cases he : P.B i = 0
  · simp [he]
  have hh := V.coeff_v _ _ _ (P.main_ne he)
  have ht := V.height_le i
  have hn : P.key ≠ 0 := fun h => by simp [h] at hh
  rw [index,View.shift_v,Prod.fst_sub,a,ite_eq_right hn]
  congr 1
  exact_mod_cast (show ((P.key.1-(V.cap-V.height i):ℕ):ℤ) =
    (P.key.1:ℤ) - V.cap + V.height i by omega)

end Pattern
end FastSector

end STLC3
