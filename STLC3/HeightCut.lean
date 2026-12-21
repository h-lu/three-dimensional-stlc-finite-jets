/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarginContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

/-- Temporary hypothesis in the contact argument. -/
def Divided (A : Study) := ∀ f, Puiseux f → (A.Upper f ↔ ¬ A.Lower f)

lemma divided (ha : A.Valid X) (ho : A.frame.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬ X.PowerBall) (hn : ¬ ∃ f, Puiseux f ∧ A.Neutral f) : A.Divided :=
  fun f hf => ⟨fun hu => hu.not_lower ha hf ho hX hfail,
    fun h => by_contra fun h' => hn ⟨f,hf,h',h⟩⟩

lemma Divided.rev (h : A.Divided) (hf : Puiseux f) : A.Lower f ↔ ¬ A.Upper f :=
  by rw [h f hf,not_not]

lemma Divided.flip (h : A.Divided) : A.flip.Divided := by
  intro f hf
  simpa only [Lower,flip_flip,neg_neg] using h.rev hf.neg

def Span (A : Study) (f : ℝ → ℝ) (k : ℚ) := ∃ v : ℝ, 0 < v ∧
  A.Lower (shift f k (-v)) ∧ A.Upper (shift f k v)

def Edge (A : Study) (f : ℝ → ℝ) (k : ℚ) := ∀ v : ℝ, 0 < v →
  A.Lower (shift f k (-v)) ∧ A.Upper (shift f k v)

lemma shift_neg (f : ℝ → ℝ) (k : ℚ) (v : ℝ) :
    shift (fun x => -f x) k v = fun x => -shift f k (-v) x := by
  ext; simp [shift,add_comm]

lemma Span.flip (h : A.Span f k) : A.flip.Span (fun x => -f x) k := by
  obtain ⟨v,hv,hl,hu⟩ := h
  refine ⟨v,hv,?_,?_⟩
  · simpa only [Lower,flip_flip,shift_neg,neg_neg] using hu
  rw [shift_neg]
  exact hl

lemma Edge.unflip (h : A.flip.Edge (fun x => -f x) k) : A.Edge f k := by
  intro v hv
  obtain ⟨hl,hu⟩ := h v hv
  rw [shift_neg] at hu
  exact ⟨hu,by simpa only [Lower,flip_flip,shift_neg,neg_neg] using hl⟩

lemma shift_add (f : ℝ → ℝ) (k : ℚ) (v w : ℝ) :
    shift (shift f k v) k w = shift f k (v+w) := by
  ext; unfold shift; ring

lemma up_shift (hu : A.Upper f) (ha : A.Valid X) (hf : Puiseux f) (hk : 0 < k) (hv : 0 < v) :
    A.Upper (shift f k v) :=
  hu.mono ha hf (shift_puiseux hf hk v) (by simpa only [shift_zero] using shift_lt f k hv)

lemma down_shift (hl : A.Lower f) (ha : A.Valid X) (hf : Puiseux f) (hk : 0 < k) (hv : 0 < v) :
    A.Lower (shift f k (-v)) :=
  hl.mono ha hf (shift_puiseux hf hk _) (by
    simpa only [shift_zero] using shift_lt f k (neg_neg_of_pos hv))

lemma Edge.improve (he : A.Edge f k) (ha : A.Valid X) (hf : Puiseux f)
    (hc : A.Divided) (hk : 0 < k) : ∃ j : ℚ, k < j ∧ A.Span f j := by
  by_cases hu : A.Upper f
  · obtain ⟨j,hj,hl⟩ := lower_higher ha hf hk (fun v hv => by
      have h := (he v hv).1
      unfold shift at h
      simpa only [neg_mul,sub_eq_add_neg] using h)
    refine ⟨j,hj,1,one_pos,?_,up_shift hu ha hf (hk.trans hj) one_pos⟩
    unfold shift
    simpa only [neg_mul,one_mul,sub_eq_add_neg] using hl
  obtain ⟨j,hj,hu'⟩ := upper_higher ha hf hk (fun v hv => (he v hv).2)
  refine ⟨j,hj,1,one_pos,down_shift ((hc.rev hf).mpr hu) ha hf (hk.trans hj) one_pos,?_⟩
  unfold shift
  simpa only [one_mul] using hu'


theorem Span.threshold (hs : A.Span f k) (ha : A.Valid X) (hf : Puiseux f)
    (hc : A.Divided) (hk : 0 < k) : ∃ c, A.Edge (shift f k c) k := by
  obtain ⟨v,hv,hl,hu⟩ := hs
  let S := {w | A.Lower (shift f k w)}
  have hn : S.Nonempty := ⟨-v,hl⟩
  have hb : BddAbove S := by
    refine ⟨v,?_⟩
    intro w hw
    by_contra! hw'
    exact (hc _ (shift_puiseux hf hk v)).mp hu (Lower.mono hw ha
      (shift_puiseux hf hk w) (shift_puiseux hf hk v) (shift_lt _ _ hw'))
  refine ⟨sSup S,?_⟩
  intro u hu
  rw [shift_add,shift_add]
  obtain ⟨w,hw,hw'⟩ := exists_lt_of_lt_csSup hn (add_lt_of_neg_right (sSup S) (neg_neg_of_pos hu))
  refine ⟨Lower.mono hw ha (shift_puiseux hf hk w) (shift_puiseux hf hk _) (shift_lt _ _ hw'),
    (hc _ (shift_puiseux hf hk _)).mpr ?_⟩
  intro he
  exact (lt_add_of_pos_right (sSup S) hu).not_ge (le_csSup hb he)

lemma Span.refine_upper (hs : A.Span f k) (ha : A.Valid X) (hf : Puiseux f)
    (hc : A.Divided) (hk : 0 < k) (hu : A.Upper f) :
    ∃ j : ℚ, k ≤ j ∧ ∃ c : ℝ, c ≠ 0 ∧ A.Edge (shift f j c) j := by
  obtain ⟨j,hm⟩ := hu.order ha hf
  have hlow (l : ℚ) (hl : 0 < l) (h : A.Span f l) : l ≤ j := by
    obtain ⟨v,hv,hlow,_⟩ := h
    by_contra! hj
    exact (hc.rev (shift_puiseux hf hl _)).mp hlow (hm.persist ha hf hl hj hv.le)
  have hkj := hlow k hk hs
  have hj := hk.trans_le hkj
  obtain ⟨v,hv,hv'⟩ := hm.exit ha hf hj
  have hs' : A.Span f j :=
    ⟨v,hv,(hc.rev (shift_puiseux hf hj _)).mpr hv',up_shift hu ha hf hj hv⟩
  obtain ⟨c,he⟩ := hs'.threshold ha hf hc hj
  refine ⟨j,hkj,c,?_,he⟩
  rintro rfl
  rw [shift_zero] at he
  obtain ⟨l,hl,hs⟩ := he.improve ha hf hc hj
  exact hl.not_ge (hlow l (hj.trans hl) hs)

theorem Span.refine (hs : A.Span f k) (ha : A.Valid X) (hf : Puiseux f)
    (hc : A.Divided) (hk : 0 < k) :
    ∃ j : ℚ, k ≤ j ∧ ∃ c : ℝ, c ≠ 0 ∧ A.Edge (shift f j c) j := by
  by_cases hu : A.Upper f
  · exact hs.refine_upper ha hf hc hk hu
  obtain ⟨j,hj,c,hn,he⟩ := hs.flip.refine_upper ha.flip hf.neg hc.flip hk ((hc.rev hf).mpr hu)
  rw [shift_neg] at he
  exact ⟨j,hj,-c,neg_ne_zero.mpr hn,he.unflip⟩

end Study
end System
end STLC3
