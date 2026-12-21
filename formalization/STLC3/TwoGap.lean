/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NoOverlap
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

variable {A : Study} {r p q z w u v t R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j β : ℚ} {ε η : ℝ}


variable {M N : Move} {i n k d : ℕ} {s δ μ α β' : ℝ}
variable {H : ContactSequence A}

variable {x' y' : State}

open Cut

/-- The direct gaps apply also after two arbitrary initial letters.
Parameter t simultaneously bounds the initial word and the continuation. -/
structure TwoGap (A : Study) (X : System m) (M N : Move) (f g : ℝ → ℝ)
    (a : ℝ) (k : ℕ) (t b : ℝ) : Prop where
  left : ∀ p ∈ Ioc 0 b, ∀ x ∈ X.paths 2 t, ∀ y, M.upto (t,x,y) →
    f p+p^k ≤ A.frame.Z y+a*‖A.frame.P y-p • A.dir‖
  right : ∀ p ∈ Ioc 0 b, ∀ x ∈ X.opposite.paths 2 t, ∀ y, N.upto (t,x,y) →
    A.frame.Z y-a*‖A.frame.P y-p • A.dir‖ ≤ g p-p^k

theorem ContactSequence.two_gap (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) (hn : N.Valid X.opposite (-A.frame.Z)) (hp : 0 < a) :
    ∃ k : ℕ, 1 < k ∧ ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ᶠ b in 𝓝[>] (0:ℝ), A.TwoGap X M N (H.U i) (H.D i) a k t b := by
  obtain ⟨_,hs⟩ := hm.upto.front ((X.paths_sources 2).front _ 0)
  obtain ⟨_,hu⟩ := hn.upto.front ((X.opposite.paths_sources 2).front _ 0)
  obtain ⟨k,hk,he⟩ := H.direct_gap ha hc ho hX hfail hs hu hp
  refine ⟨k,hk,?_⟩
  filter_upwards [he] with i he
  filter_upwards [he] with t he
  obtain ⟨c,hc,hc'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  filter_upwards [Ioo_mem_nhdsGT hc] with b hb
  exact ⟨fun _ h _ hx _ hy => (hc' ⟨h.1,h.2.trans_lt hb.2⟩).1 _ ⟨_,hx,hy⟩,
    fun _ h _ hx _ hy => (hc' ⟨h.1,h.2.trans_lt hb.2⟩).2 _ ⟨_,hx,hy⟩⟩

def FlowTo (M : Move) (t : ℝ) (x y : State) (ε : ℝ) :=
  ∃ u, M.upto (t,x,u) ∧ ‖u-y‖ ≤ ε

lemma FlowTo.shift (h : FlowTo M t x y ε) (hs : Shiftable M t δ)
    (hx : ‖x‖ ≤ δ) (hz : ‖x'‖ ≤ δ) : FlowTo M t x' y (2*‖x'-x‖+ε) := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨u,hu,hh⟩ := hs _ _ hx hv _ hz
  exact ⟨u,hu,(norm_sub_le_norm_sub_add_norm_sub _ v _).trans (add_le_add hh he)⟩

lemma FlowTo.adjust (h : FlowTo M t x y ε) (hy : ‖y-y'‖ ≤ η) :
    FlowTo M t x y' (ε+η) := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,(norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add he hy)⟩

lemma FlowTo.enlarge (h : FlowTo M t x y ε) (he : ε ≤ η) : FlowTo M t x y η :=
  let ⟨u,hu,hv⟩ := h
  ⟨u,hu,hv.trans he⟩

namespace TwoGap
variable (h : A.TwoGap X M N f g a k t b)

include h

lemma left_error (ha : 0 < a) (hp : p ∈ Ioc 0 b)
    (hx : x ∈ X.paths 2 t) (he : FlowTo M t x (A.atRay p (f p)) ε) :
    p^k ≤ A.frame.penaltyNorm a*ε := by
  obtain ⟨y,hy,hh⟩ := he
  have hb := h.left _ hp x hx y hy
  have hv := gain_stable (F := A.frame) ha.le hh (y := A.atRay p (f p))
    (y' := A.atRay p (f p)) (η := 0) (by simp)
  simp only [Frame.gain,A.height,A.plane,sub_self,norm_zero,mul_zero,add_zero] at hv
  linarith only [hv,hb]

lemma right_error (ha : 0 < a) (hp : p ∈ Ioc 0 b)
    (hx : x ∈ X.opposite.paths 2 t) (he : FlowTo N t x (A.atRay p (g p)) ε) :
    p^k ≤ A.frame.penaltyNorm a*ε := by
  obtain ⟨y,hy,hh⟩ := he
  have hb := h.right _ hp x hx y hy
  have hv := gain_stable (F := A.frame) ha.le (x := A.atRay p (g p))
    (x' := A.atRay p (g p)) (ε := 0) (by simp) hh
  simp only [Frame.gain,A.height,A.plane,sub_self,norm_zero,mul_zero,zero_add] at hv
  rw [norm_sub_rev _ (A.frame.P y)] at hv
  linarith only [hv,hb]

end TwoGap

end Study
end System
end STLC3
