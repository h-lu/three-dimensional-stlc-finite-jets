/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OrdinaryMove
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {L : Axis} {R H C D r s t : ℝ} {x y z : State}

namespace Move
variable {M N : Move}


def Includes (M : Move) (X : System m) (r : ℝ) :=
  ∀ {t x y}, t ∈ Icc 0 r → ‖x‖ ≤ r → ordinary X (t,x,y) → M (t,x,y)

lemma Includes.plan (h : M.Includes X r) {B : X.Region} {δ : ℝ} {w : Plan m}
    (hw : w.Fits B δ x) (ht : w.time ≤ t) (hs : t ≤ r) (hx : ‖x‖ + B.M*w.time ≤ r) :
    M.many w.length (t,x,w.finish X x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨j,d⟩ := i
    obtain ⟨hd,hp⟩ := Plan.pos_cons.mp hw.pos
    change 0 ≤ d at hd
    rw [Plan.time_cons] at hx ht
    have ht' : d ≤ t := (le_add_of_nonneg_right hp.time_nonneg).trans ht
    have hx' : ‖x‖ ≤ r := (le_add_of_nonneg_right
      (mul_nonneg B.Mpos.le (add_nonneg hd hp.time_nonneg))).trans hx
    let y := X.evolve (corner_cube j.1) d x
    have h₁ : ordinary X (t,x,y) := ⟨j.1,d,⟨hd,ht'⟩,rfl⟩
    refine ⟨y,h ⟨hd.trans ht',hs⟩ hx' h₁,ih hw.tail (by linarith only [hd,ht]) ?_⟩
    have h₂ : Plan.Fits [(j,d)] B δ x := Plan.Fits.first (w := [(j,d)]) (v := w) hw
    have he : ‖y‖ ≤ ‖x‖ + B.M*d := by
      simpa [Plan.time_cons,Plan.finish_cons,y] using h₂.bound
    change ‖y‖ + _ ≤ r
    linarith only [he,hx]

theorem combined (X : System m) (L : Axis) (R : ℝ) (h : M.Valid X L) :
    ∃ (N : Move) (r : ℝ), 0 < r ∧ N.Valid X L ∧ N.Includes X r ∧
      (∀ z, M z → N z) ∧ ∀ z, jumps L R z → N z := by
  obtain ⟨W,r,hr,hw,he⟩ := ordinary_valid X L
  exact ⟨W.choose (M.choose (jumps L R)),r,hr,hw.choose (h.choose (jumps_valid ..)),
    fun ht hx hh => .inl ((he ht hx).mp hh),fun _ hh => .inr (.inl hh),
    fun _ hh => .inr (.inr hh)⟩

def fromSet (M : Move) (S : ℝ → Set State) (t : ℝ) : Set State :=
  {y | ∃ x ∈ S t, M (t,x,y)}

theorem Valid.front (h : M.Valid X L) {S : ℝ → Set State} (hf : X.Front L R S) :
    ∃ H, X.Front L H (M.fromSet S) := by
  obtain ⟨H,D,r,hm⟩ := h.local_bound
  obtain ⟨C,hc,he⟩ := hf.budget
  have hd := hm.pos
  refine ⟨max R H,?_,C+D,by positivity,?_⟩
  · obtain ⟨P,hp,hh⟩ := hf.tame
    have z := Func.fst (E := ℝ × State) (F := State)
    have t := Func.fst.comp z
    have hx := Func.snd (E := ℝ × State) (F := State)
    have hy := Func.snd.comp z
    refine ⟨_,((hp.comp (t.prod hx)).and (h.tame.comp (t.prod (hx.prod hy)))).ex,?_⟩
    filter_upwards [hh] with t ht y
    exact exists_congr fun x => (ht _).and Iff.rfl
  filter_upwards [he,Ioo_mem_nhdsGT hm.rad,Ioo_mem_nhdsGT (div_pos hm.rad hc)] with t ht hp hb
  rintro y ⟨x,hx,hxy⟩
  obtain ⟨hu,hv⟩ := ht x hx
  have hr : ‖x‖ ≤ r := hu.trans (by rw [mul_comm]; exact ((lt_div_iff₀ hc).mp hb.2).le)
  have ht' : t ∈ Icc 0 r := ⟨hp.1.le,hp.2.le⟩
  obtain ⟨τ,d,hτ,hτ'⟩ := hm.sound ht' hr hxy
  refine ⟨by linarith only [hu,hm.dist ht' hr hxy,norm_le_norm_sub_add y x],?_⟩
  intro ε hε
  obtain ⟨u,e,hr',hh⟩ := hv ε hε
  have hh' := (hr'.widen (le_max_left R H)).join (hτ.widen (le_max_right R H))
  rw [add_zero] at hh'
  exact ⟨_,_,hh',by linarith only [hτ',hh]⟩


theorem Valid.compare (h : M.Valid X L) {S U : ℝ → Set State} {F : Frame}
    (he : L = F.Z) (h' : N.Valid X.opposite (-L))
    (hf : X.Front L R S) (hf' : X.opposite.Front (-L) H U)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S t, ∀ y ∈ U t, ∀ u v,
      M (t,x,u) → N (t,y,v) → F.gain a u v ≤ 0 := by
  subst L
  obtain ⟨_,h₁⟩ := h.front hf
  obtain ⟨_,h₂⟩ := h'.front hf'
  filter_upwards [h₁.compare h₂ ho hX hfail ha] with t ht x hx y hy u v hu hv
  exact ht u ⟨x,hx,hu⟩ v ⟨y,hy,hv⟩

end Move
end System
end STLC3
