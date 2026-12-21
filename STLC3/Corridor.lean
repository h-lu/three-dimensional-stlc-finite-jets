/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreeOutlet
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
variable {j k β : ℚ} {ε η : ℝ}


variable {M N : Move} {i n k d : ℕ} {s δ μ α β' : ℝ}
variable {H : ContactSequence A}

lemma cover_closed {L : Axis} (h : Ray.Marked X L R (A.frame.ray A.dir f)) (hf : Puiseux f) :
    ∃ S, X.Front L R S ∧ ∀ t : ℝ, 0 < t →
      ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ p ∈ Icc 0 b, A.atRay p (f p) ∈ S t := by
  obtain ⟨n,γ,hn,_,hz,he,hg,_⟩ := h.front hf
  refine ⟨_,hg,?_⟩
  intro t ht
  apply ray_local
  · apply small_powers hn
    filter_upwards [he,Ioo_mem_nhdsGT ht] with p hp hh
    exact ⟨p,⟨hh.1.le,hh.2.le⟩,by
      simpa only [atRay,Frame.ray,abs_of_pos (pow_pos hh.1 n)] using hp⟩
  exact ⟨0,left_mem_Icc.mpr ht.le,by rw [hz,hf.zero,at_zero]⟩

def Apart (A : Study) (M N : Move) (f g : ℝ → ℝ) (a t b : ℝ) :=
  ∀ p ∈ Icc 0 b, ∀ q ∈ Icc 0 b, ∀ x y, M.upto (t,A.atRay p (f p),x) →
    N.upto (t,A.atRay q (g q),y) → A.frame.gain a x y ≤ 0

lemma Upper.closed_compare (hu : A.Upper f) (hl : A.Lower g) (ha : A.Valid X)
    (hf : Puiseux f) (hg : Puiseux g)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) (hn : N.Valid X.opposite (-A.frame.Z)) (hp : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), A.Apart M N f g a t b := by
  obtain ⟨_,h₁⟩ := hu.marked ha hf
  obtain ⟨_,h₂⟩ := hl.marked ha hg
  obtain ⟨S,hs,hs'⟩ := cover_closed (A := A) h₁ hf
  obtain ⟨U,hv,hv'⟩ := cover_closed (A := A) h₂ hg
  filter_upwards [hm.upto.compare rfl hn.upto hs hv ho hX hfail hp,self_mem_nhdsWithin]
    with t he ht
  filter_upwards [hs' t ht,hv' t ht] with b hs hv
  exact fun _ h₁ _ h₂ => he _ (hs _ h₁) _ (hv _ h₂)

def Shiftable (M : Move) (t b : ℝ) :=
  ∀ x y, ‖x‖ ≤ b → M.upto (t,x,y) →
    ∀ z : State, ‖z‖ ≤ b → ∃ u, M.upto (t,z,u) ∧ ‖u-y‖ ≤ 2*‖z-x‖

structure Corridor (A : Study) (M N : Move) (f g : ℝ → ℝ)
    (a : ℝ) (d : ℕ) (t b δ : ℝ) : Prop where
  pos : 0 < a
  rad : 0 < b
  size : 0 < δ
  time : 0 < t
  fzero : f 0 = 0
  gzero : g 0 = 0
  bounded : ∀ p ∈ Icc 0 b, ‖A.atRay p (f p)‖ ≤ δ ∧ ‖A.atRay p (g p)‖ ≤ δ
  still : ∀ x, M.upto (t,x,x) ∧ N.upto (t,x,x)
  shiftM : Shiftable M t δ
  shiftN : Shiftable N t δ
  apart : A.Apart M N f g a t b
  left : ∀ p ∈ Ioc 0 b, ∀ x ∈ M.origin t,
    f p+p^d ≤ A.frame.Z x+a*‖A.frame.P x-p • A.dir‖
  right : ∀ p ∈ Ioc 0 b, ∀ y ∈ N.origin t,
    A.frame.Z y-a*‖A.frame.P y-p • A.dir‖ ≤ g p-p^d

lemma ray_limit (A : Study) (hf : Puiseux f) :
    Tendsto (fun r => A.atRay r (f r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (A.frame.ray_continuous A.dir hf).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [A.frame.ray_zero _ hf] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Frame.ray,abs_of_pos hr,atRay]

lemma small_rays (A : Study) (hf : Puiseux f) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ p ∈ Icc 0 b, ‖A.atRay p (f p)‖ ≤ δ :=
  ray_local ((ray_limit A hf).norm.eventually_le_const (by simpa using hδ))
    (by simpa [hf.zero] using hδ.le)

lemma ContactSequence.corridor (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) (hn : N.Valid X.opposite (-A.frame.Z)) (hp : 0 < a) :
    ∃ d : ℕ, 1 < d ∧ ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ δ : ℝ, ∀ᶠ b in 𝓝[>] (0:ℝ), A.Corridor M N (H.U i) (H.D i) a d t b δ := by
  obtain ⟨_,h₁⟩ := hm.origin
  obtain ⟨_,h₂⟩ := hn.origin
  obtain ⟨d,hd,he⟩ := H.direct_gap ha hc ho hX hfail h₁ h₂ hp
  refine ⟨d,hd,?_⟩
  filter_upwards [he] with i he
  have hf := H.puiseuxU i
  have hg := H.puiseuxD i
  filter_upwards [he,(H.upper i).closed_compare (H.lower i) ha hf hg ho hX hfail hm hn hp,
    hm.stable,hn.stable,self_mem_nhdsWithin] with t ht hu hm' hn' ht'
  obtain ⟨e,he,he'⟩ := hm'
  obtain ⟨l,hl,hl'⟩ := hn'
  obtain ⟨c,hc,hc'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  have hv := lt_min he hl
  refine ⟨min e l,?_⟩
  filter_upwards [hu,small_rays A hf hv,small_rays A hg hv,Ioo_mem_nhdsGT hc] with b hu hf' hg' hb
  exact ⟨hp,hb.1,hv,ht',hf.zero,hg.zero,fun p h => ⟨hf' p h,hg' p h⟩,
    fun x => ⟨hm.static (le_of_lt ht') x,hn.static (le_of_lt ht') x⟩,
    fun x y hx hh z hz => he' x y (le_min_iff.mp hx).1 hh z (le_min_iff.mp hz).1,
    fun x y hx hh z hz => hl' x y (le_min_iff.mp hx).2 hh z (le_min_iff.mp hz).2,
    hu,fun _ h => (hc' ⟨h.1,h.2.trans_lt hb.2⟩).1,
    fun _ h => (hc' ⟨h.1,h.2.trans_lt hb.2⟩).2⟩

end Study
end System
end STLC3
