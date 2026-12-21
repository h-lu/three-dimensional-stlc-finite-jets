/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LocalTimeUnit
public import STLC3.FocusDual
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

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}


lemma coefficient {p : ℝ → ℝ} (hp : AnalyticAt ℝ p 0) (hh : along tiny p ≲ₐ grain^L) :
    ∃ a : ℝ → ℝ, AnalyticAt ℝ a 0 ∧ ∀ᶠ s in 𝓝 (0:ℝ), p s = s^L*a s := by
  obtain ⟨_,u,hu,_,he⟩ := (grain_order (k := L) hp).mp (by rw [mag_real,Dominated.abs_left]; exact hh)
  exact ⟨u,hu,he⟩

lemma Basic.focus (h : S.Basic) (C : Lens V) (hw : S.Fits w) (hl : w.y ≤ L)
    (hz : S.z ≲ₐ grain^L) :
    ∃ A : Focus C w 0 L, ∀ᶠ s in tiny, A.site (s,0) = S.q s := by
  obtain ⟨a,ha,hx⟩ := coefficient (L := w.x) h.x_an hw.1.1
  obtain ⟨b,hb,hy⟩ := coefficient (L := w.y) h.y_an hw.2.1
  obtain ⟨c,hc,hz⟩ := coefficient h.z_an hz
  let A : Focus C w 0 L := ⟨_,ha.prod (hb.prod hc),.inl rfl,w.ypos.trans_le hl,Nat.zero_le _⟩
  refine ⟨A,?_⟩
  filter_upwards [tiny_limit.eventually hx,tiny_limit.eventually hy,tiny_limit.eventually hz]
    with s h₁ h₂ h₃
  rw [A.site_eq,map_zero,add_zero,PlaneWeight.D_full]
  exact Prod.ext h₁.symm (Prod.ext h₂.symm h₃.symm)

lemma Basic.normal (h : S.Basic) (hw : S.Fits w) (hc : Cutoff M L) (hm : S.mass ≲ₐ M) :
    ∃ p : ℝ → Space, AnalyticAt ℝ p 0 ∧
      ∀ᶠ s in tiny, ∀ v : Space, dot3 (S.p s) (w.D 0 L s v) = s^L*dot3 (p s) v := by
  have hx := ((hw.1.2.mul_right S.px).trans (S.xp_size.trans hm))
  have hy := ((hw.2.2.mul_right S.py).trans (S.yp_size.trans hm))
  have h₁ : AnalyticAt ℝ (fun s : ℝ => s^w.x * (S.p s).1) 0 :=
    (analyticAt_id.fun_pow _).fun_mul ((analytic_fst _).comp h.dual)
  have h₂ : AnalyticAt ℝ (fun s : ℝ => s^w.y * (S.p s).2.1) 0 :=
    (analyticAt_id.fun_pow _).fun_mul ((analytic_fst _).comp ((analytic_snd _).comp h.dual))
  obtain ⟨u,hu,he⟩ := coefficient h₁ (hc.bound h₁ hx)
  obtain ⟨v,hv,hf⟩ := coefficient h₂ (hc.bound h₂ hy)
  refine ⟨fun s => (u s,v s,(S.p s).2.2),hu.prod
    (hv.prod ((analytic_snd _).comp ((analytic_snd _).comp h.dual))),?_⟩
  filter_upwards [tiny_limit.eventually he,tiny_limit.eventually hf] with s hs ht y
  simp only [id_eq] at hs ht
  simp only [dot3,PlaneWeight.D_full]
  rw [mul_add,mul_add,mul_left_comm _ y.1,mul_left_comm _ y.2.1,← hs,← ht]
  ring
end Spot
end FastSector

end STLC3
