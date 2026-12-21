/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RegODE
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


end Study
namespace Move
variable {L : Axis} {M : Move} {s t : ℝ} {x y : State}

def upto (M : Move) : Move := fun z => ∃ s ∈ Icc 0 z.1, M (s,z.2)

lemma mem_upto (ht : s ∈ Icc 0 t) (h : M (s,x,y)) : M.upto (t,x,y) := ⟨s,ht,h⟩

lemma upto_mono (ht : s ≤ t) (h : M.upto (s,x,y)) : M.upto (t,x,y) :=
  let ⟨u,hu,he⟩ := h
  ⟨u,⟨hu.1,hu.2.trans ht⟩,he⟩

lemma Valid.upto (h : M.Valid X L) : M.upto.Valid X L := by
  obtain ⟨R,C,r,hr⟩ := h.local_bound
  refine ⟨?_,fun x t ht => ⟨0,left_mem_Icc.mpr ht,h.hold _ _ le_rfl⟩,R,C,r,hr.coeff,hr.rad,
    ?_,?_,?_⟩
  · have p := Func.fst (E := ℝ × State × State) (F := ℝ)
    have s := Func.snd (E := ℝ × State × State) (F := ℝ)
    exact ((((Func.const 0).le s).and (s.le (Func.fst.comp p))).and
      (h.tame.comp (s.prod (Func.snd.comp p)))).ex
  · rintro t x y ht hx ⟨s,hs,he⟩
    obtain ⟨τ,d,hτ,hh⟩ := hr.sound ⟨hs.1,hs.2.trans ht.2⟩ hx he
    exact ⟨τ,d,hτ,hh.trans (mul_le_mul_of_nonneg_left hs.2 hr.pos.le)⟩
  · rintro t x y ht hx ⟨s,hs,he⟩
    exact (hr.dist ⟨hs.1,hs.2.trans ht.2⟩ hx he).trans
      (mul_le_mul_of_nonneg_left hs.2 hr.pos.le)
  rintro t x y ht hx ⟨s,hs,he⟩ x' hx'
  obtain ⟨y',hy,hy'⟩ := hr.change ⟨hs.1,hs.2.trans ht.2⟩ hx he x' hx'
  exact ⟨y',⟨s,hs,hy⟩,hy'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs.2 hr.pos.le) (norm_nonneg _))⟩

end Move

namespace Study
variable {A : Study} {f g : ℝ → ℝ}
variable {L : Axis} {R : ℝ}

lemma front_cover (h : Ray.Marked X L R (A.frame.ray A.dir f)) (hf : Puiseux f) :
    ∃ S, X.Front L R S ∧ ∀ t : ℝ, 0 < t →
      ∀ᶠ p in 𝓝[>] (0:ℝ), A.atRay p (f p) ∈ S t := by
  obtain ⟨n,γ,hn,_,_,he,hg,_⟩ := h.front hf
  refine ⟨_,hg,?_⟩
  intro t ht
  apply small_powers hn
  filter_upwards [he,Ioo_mem_nhdsGT ht] with p hp hh
  exact ⟨p,⟨hh.1.le,hh.2.le⟩,by
    simpa only [atRay,Frame.ray,abs_of_pos (pow_pos hh.1 n)] using hp⟩



variable {M N : Move}

theorem Upper.compare_both (hu : A.Upper f) (hl : A.Lower g) (ha : A.Valid X)
    (hf : Puiseux f) (hg : Puiseux g)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) (hn : N.Valid X.opposite (-A.frame.Z)) (hp : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Ioo 0 r, ∀ q ∈ Ioo 0 r, ∀ x y,
      M.upto (t,A.atRay p (f p),x) → N.upto (t,A.atRay q (g q),y) →
        A.frame.gain a x y ≤ 0 := by
  obtain ⟨_,h₁⟩ := hu.marked ha hf
  obtain ⟨_,h₂⟩ := hl.marked ha hg
  obtain ⟨S,hs,hs'⟩ := front_cover (A := A) h₁ hf
  obtain ⟨U,hv,hv'⟩ := front_cover (A := A) h₂ hg
  filter_upwards [hm.upto.compare rfl hn.upto hs hv ho hX hfail hp,self_mem_nhdsWithin]
    with t he ht
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hs' t ht).and (hv' t ht))
  exact ⟨r,hr,fun _ h₁ _ h₂ => he _ (hh h₁).1 _ (hh h₂).2⟩

theorem Upper.compare (hu : A.Upper f) (hl : A.Lower g) (ha : A.Valid X)
    (hf : Puiseux f) (hg : Puiseux g)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) (hp : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Ioo 0 r, ∀ q ∈ Ioo 0 r, ∀ x,
      M.upto (t,A.atRay p (f p),x) →
        g q ≤ A.frame.Z x + a*‖A.frame.P x - q • A.dir‖ := by
  filter_upwards [hu.compare_both hl ha hf hg ho hX hfail hm (Move.still_valid ..) hp,
    self_mem_nhdsWithin] with t he ht
  obtain ⟨r,hr,he⟩ := he
  refine ⟨r,hr,?_⟩
  intro p hp q hq x hx
  have hh := he p hp q hq x _ hx ⟨0,left_mem_Icc.mpr (le_of_lt ht),rfl⟩
  rw [Frame.gain,A.height,A.plane] at hh
  linarith

end Study
end System
end STLC3
