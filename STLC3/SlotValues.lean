/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

open OnStrip

lemma of_constant {x y : ℝ → ℝ} {C : ℝ}
    (h : ∀ᶠ s in tiny, |x s| ≤ C*|y s|) :
    along tiny x ≲ₐ along tiny y := by
  have he := along_le.mpr h
  rw [along_abs,along_mul,along_abs] at he
  exact (via he).trans ((scalar_size tiny C).bounded _ |>.trans
    (Dominated.abs_left.mpr (same _)))

structure Adjusted (B : Slot) (u : ℝ → ℝ) (x : Value tiny) : Prop where
  pos : 0 < x
  fix : observe u B.S = 0 → x = observe u B.speed
  close : x-observe u B.speed ≲ₐ along tiny B.span * observe u B.speed
  value : observe u (B.Z B.V B.d 0) - x * observe u B.S ≲ₐ
    |observe u B.P|+along tiny B.ξ

namespace Checked
variable (h : B.Checked Y d n)
include h

lemma value (hu : Inside u) : ∃ x, B.Adjusted u x := by
  obtain ⟨C,g,_,_,hf⟩ := h.adjust
  have ht := ((hf.filter_mono tiny_le).and hu).mono fun s hs => hs.1 _ hs.2
  let x := observe u g
  have he : observe u (B.Z B.V B.d 0) - x * observe u B.S ≲ₐ
      |observe u B.P|+along tiny B.ξ := by
    rw [← observe_abs]
    exact of_constant (x := fun s => B.Z B.V B.d 0 (s,u s)-g (s,u s)*B.S (s,u s))
      (y := fun s => |B.P (s,u s)|+B.ξ s) (C := C) (ht.mono fun _ hs => hs.2 true)
  by_cases hz : observe u B.S = 0
  · refine ⟨observe u B.speed,h.moving hu,fun _ => rfl,by simp,?_⟩
    simpa only [hz,mul_zero] using he
  have hm : observe u B.speed / 2 ≤ x := by
    unfold observe
    rw [← along_num tiny 2,← along_div]
    exact along_le.mpr (ht.mono fun _ hs => hs.1.1)
  refine ⟨x,(half_pos (h.moving hu)).trans_le hm,fun hh => (hz hh).elim,?_,he⟩
  apply of_constant (x := fun s => g (s,u s)-B.speed (s,u s))
    (y := fun s => B.span s*B.speed (s,u s)) (C := C)
  filter_upwards [ht] with s hs
  have hh := hs.2 false
  simp only [adjustment,mul_one] at hh
  rwa [abs_sub_comm]

lemma paired (hu : Inside u) :
    observe u (B.Z B.V B.d 0) ≲ₐ observe u B.speed * |observe u B.S| +
      (|observe u B.P| + along tiny B.ξ) := by
  obtain ⟨x,hx⟩ := h.value hu
  have hh := hx.close.trans (h.start.short.bounded _)
  have hf : x ≲ₐ observe u B.speed := by
    simpa only [sub_add_cancel] using hh.add (same (observe u B.speed))
  have hp := mul_nonneg (h.moving hu).le (abs_nonneg (observe u B.S))
  have hn := add_nonneg (abs_nonneg (observe u B.P))
    (show 0 ≤ along tiny B.ξ from h.start.core.pos.le)
  have hs := (hf.mul (Dominated.abs_right.mpr (same (observe u B.S)))).trans
    (Scale.first hp hn)
  simpa only [sub_add_cancel] using (hx.value.trans (Scale.last hp hn)).add hs

end Checked
end Slot
end Transport
end STLC3
