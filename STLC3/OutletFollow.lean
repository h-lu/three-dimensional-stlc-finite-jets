/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Outlet
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {L : Axis} {R H C D r s t : ℝ} {x y z : State}

namespace Outlet
variable {p : ℝ} {A B : Outlet}

variable {M : Move}

def follow (A : Outlet) (M : Move) : Outlet :=
  fun p => ∃ z, A (p.1,p.2.1,p.2.2.1,z) ∧ M (p.1,z,p.2.2.2)

lemma follow_rel (h : Rel A) (h' : Rel M) : Rel (A.follow M) := by
  have hp := Func.fst (E := ℝ × ℝ × State × State) (F := State)
  have ht := Func.fst.comp hp
  have v := Func.fst.comp (Func.snd.comp hp)
  have q := Func.snd.comp (Func.snd.comp hp)
  have hx := Func.fst.comp q
  have hy := Func.snd.comp q
  exact ((h.comp (ht.prod (v.prod (hx.prod Func.snd)))).and
    (h'.comp (ht.prod (Func.snd.prod hy)))).ex


theorem Valid.follow (h : A.Valid X L) (h' : M.Valid X L) : (A.follow M).Valid X L := by
  have hu : ∃ R C r, A.Bound X L R C r ∧ M.Bound X L R C r := by
    obtain ⟨R,C,r,hm⟩ := h.local_bound
    obtain ⟨H,D,s,hn⟩ := h'.local_bound
    have hh := lt_min hm.rad hn.rad
    exact ⟨max R H,max C D,min r s,hm.mono (le_max_left _ _) (le_max_left _ _) hh
      (min_le_left _ _),hn.mono (le_max_right _ _) (le_max_right _ _) hh (min_le_right _ _)⟩
  obtain ⟨R,C,r,hm,hn⟩ := hu
  have hc := hm.pos
  let s := min (r/(1+C)) (1/C)
  have hs : 0 < s := lt_min (div_pos hm.rad (by positivity)) (by positivity)
  have hs' : s*(1+C) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hs'' : s ≤ r := by linarith only [hs',mul_pos hs hc]
  have hz {t p : ℝ} (ht : t ∈ Icc 0 s) {x y : State} (hx : ‖x‖ ≤ s)
      (hp : A (t,p,x,y)) : ‖y‖ ≤ r := by
    have hd := hm.dist ⟨ht.1,ht.2.trans hs''⟩ (hx.trans hs'') hp
    linarith only [hs',hx,norm_le_norm_sub_add y x,hd,mul_le_mul_of_nonneg_left ht.2 hc.le]
  refine ⟨follow_rel h.tame h'.tame,fun t ht p x => ⟨x,h.hold t ht p x,h'.hold x t ht⟩,
    R,3*C,s,by linarith [hm.coeff],hs,?_,?_,?_⟩
  · rintro t p x z ht hx ⟨y,hp,hq⟩ h₀
    have ht' : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans hs''⟩
    obtain ⟨τ,d,h₁,ht₁⟩ := hm.sound ht' (hx.trans hs'') hp h₀
    obtain ⟨σ,e,h₂,ht₂⟩ := hn.sound ht' (hz ht hx hp) hq
    exact ⟨_,_,by simpa using h₁.join h₂,by linarith only [ht₁,ht₂,mul_nonneg hc.le ht.1]⟩
  · rintro t p x z ht hx ⟨y,hp,hq⟩
    have ht' : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans hs''⟩
    have h₁ := hm.dist ht' (hx.trans hs'') hp
    have h₂ := hn.dist ht' (hz ht hx hp) hq
    linarith only [norm_sub_le_norm_sub_add_norm_sub z y x,h₁,h₂,mul_nonneg hc.le ht.1]
  rintro t p x z ht hx ⟨y,hp,hq⟩ x' hx'
  have ht' : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans hs''⟩
  obtain ⟨y',hp',hh⟩ := hm.change ht' (hx.trans hs'') hp x' (hx'.trans hs'')
  obtain ⟨z',hq',hh'⟩ := hn.change ht' (hz ht hx hp) hq y' (hz ht hx' hp')
  have hi : C*t ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hc).mp (ht.2.trans (min_le_right _ _))
  exact ⟨z',⟨y',hp',hq'⟩,Move.Stable.pair hi (mul_nonneg hc.le ht.1) hh hh'⟩

/-- At any nonnegative radius we can follow the chosen list,
and at radius zero we can precede it with any of the actual sources. -/
theorem tests {S : ℝ → Set State} (h : X.Sources S) (hm : M.Valid X L) (n : ℕ) :
    ∃ A : Outlet, A.Valid X L ∧
      (∀ t : ℝ, 0 ≤ t → ∀ p x y, M.many n (t,x,y) → A (t,p,x,y)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S t, ∀ y, M.many n (t,x,y) → A (t,0,0,y) := by
  obtain ⟨A,ha,he⟩ := sources h L
  refine ⟨_,ha.follow (hm.many n),fun t ht p x y hv => ⟨x,ha.hold _ ht _ _,hv⟩,?_⟩
  filter_upwards [he] with t ht x hx y hy
  exact ⟨x,ht x hx,hy⟩
end Outlet
end System
end STLC3
