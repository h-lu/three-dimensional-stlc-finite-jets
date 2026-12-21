/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Travel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

lemma Stable.pair {x' y' z' : State} (hc : C*t ≤ 1) (h₀ : 0 ≤ C*t)
    (hy : ‖(y'-y)-(x'-x)‖ ≤ C*t*‖x'-x‖) (hz : ‖(z'-z)-(y'-y)‖ ≤ C*t*‖y'-y‖) :
    ‖(z'-z)-(x'-x)‖ ≤ 3*C*t*‖x'-x‖ := by
  have hd : ‖y'-y‖ ≤ 2*‖x'-x‖ := by
    linarith only [norm_le_norm_sub_add (y'-y) (x'-x),hy,
      mul_le_mul_of_nonneg_right hc (norm_nonneg (x'-x))]
  have hh := norm_sub_le_norm_sub_add_norm_sub (z'-z) (y'-y) (x'-x)
  linarith only [hh,hz,hy,mul_le_mul_of_nonneg_left hd h₀]

theorem Valid.seq (h : M.Valid X L) (h' : N.Valid X L) : (M.seq N).Valid X L := by
  obtain ⟨R,C,r,hm,hn⟩ := h.common h'
  have hc := hm.pos
  let s := min (r/(1+C)) (1/C)
  have hs : 0 < s := lt_min (div_pos hm.rad (by positivity)) (by positivity)
  have hs' : s*(1+C) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hs'' : s ≤ r := by linarith only [hs',mul_pos hs hc]
  have hz {t : ℝ} (ht : t ∈ Icc 0 s) {x y : State} (hx : ‖x‖ ≤ s)
      (hp : M (t,x,y)) : ‖y‖ ≤ r := by
    have hd := hm.dist ⟨ht.1,ht.2.trans hs''⟩ (hx.trans hs'') hp
    linarith only [hs',hx,norm_le_norm_sub_add y x,hd,mul_le_mul_of_nonneg_left ht.2 hc.le]
  refine ⟨seq_rel h.tame h'.tame,fun x t ht => ⟨x,h.hold x t ht,h'.hold x t ht⟩,
    R,3*C,s,by linarith [hm.coeff],hs,?_,?_,?_⟩
  · rintro t x z ht hx ⟨y,hp,hq⟩
    have ht' : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans hs''⟩
    obtain ⟨τ,d,h₁,ht₁⟩ := hm.sound ht' (hx.trans hs'') hp
    obtain ⟨σ,e,h₂,ht₂⟩ := hn.sound ht' (hz ht hx hp) hq
    exact ⟨_,_,by simpa using h₁.join h₂,by linarith only [ht₁,ht₂,mul_nonneg hc.le ht.1]⟩
  · rintro t x z ht hx ⟨y,hp,hq⟩
    have ht' : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans hs''⟩
    have h₁ := hm.dist ht' (hx.trans hs'') hp
    have h₂ := hn.dist ht' (hz ht hx hp) hq
    linarith only [norm_sub_le_norm_sub_add_norm_sub z y x,h₁,h₂,mul_nonneg hc.le ht.1]
  rintro t x z ht hx ⟨y,hp,hq⟩ x' hx'
  have ht' : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans hs''⟩
  obtain ⟨y',hp',hh⟩ := hm.change ht' (hx.trans hs'') hp x' (hx'.trans hs'')
  obtain ⟨z',hq',hh'⟩ := hn.change ht' (hz ht hx hp) hq y' (hz ht hx' hp')
  have hi : C*t ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hc).mp (ht.2.trans (min_le_right _ _))
  exact ⟨z',⟨y',hp',hq'⟩,Stable.pair hi (mul_nonneg hc.le ht.1) hh hh'⟩

def still : Move := fun z => z.2.1 = z.2.2

theorem still_valid (X : System m) (L : Axis) : still.Valid X L := by
  refine ⟨(Func.fst.comp Func.snd).eq (Func.snd.comp Func.snd),fun _ _ _ => rfl,
    0,1,1,le_rfl,one_pos,?_,?_,?_⟩
  · intro t x y ht _ h
    change x = y at h
    subst y
    exact ⟨_,_,Route.refl _,by simpa using ht.1⟩
  · intro t x y ht _ h
    change x = y at h
    subst y
    simpa using ht.1
  intro t x y ht _ h x' _
  change x = y at h
  subst y
  exact ⟨x',rfl,by simpa using mul_nonneg ht.1 (norm_nonneg (x'-x))⟩

def many (M : Move) (n : ℕ) : Move := Nat.rec still (fun _ N => M.seq N) n

@[simp] lemma many_zero (M : Move) : M.many 0 = still := rfl
lemma many_succ (M : Move) (n : ℕ) : M.many (n+1) = M.seq (M.many n) := rfl

theorem Valid.many (h : M.Valid X L) (n : ℕ) : (M.many n).Valid X L := by
  induction n with
  | zero => exact still_valid ..
  | succ n ih => exact h.seq ih

end Move
end System
end STLC3
