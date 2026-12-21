/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TestArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {F : Frame} {L : Axis} {M N : Move}
    {R C r t s p : ℝ} {x y : State}

namespace Outlet

/-- At a positive radius the source is forced to be the supplied
initial state. Forget the radius but retain the same time budget. -/
def motion (O : Outlet) : Move := fun z => ∃ p : ℝ, 0 < p ∧ O (z.1,p,z.2)

lemma Valid.motion {O : Outlet} (h : O.Valid X L) : O.motion.Valid X L := by
  obtain ⟨R,C,r,hr⟩ := h.local_bound
  refine ⟨?_,fun x t ht => ⟨1,one_pos,h.hold t ht 1 x⟩,R,C,r,hr.coeff,hr.rad,?_,?_,?_⟩
  · have u := Func.fst (E := ℝ × State × State) (F := ℝ)
    exact (((Func.const 0).lt Func.snd).and (h.tame.comp
      ((Func.fst.comp u).prod (Func.snd.prod (Func.snd.comp u))))).ex
  · rintro t x y ht hx ⟨p,hp,he⟩
    exact hr.sound ht hx he (fun e => (hp.ne' e).elim)
  · rintro t x y ht hx ⟨p,_,he⟩
    exact hr.dist ht hx he
  rintro t x y ht hx ⟨p,hp,he⟩ x' hx'
  obtain ⟨y',hh,hh'⟩ := hr.change ht hx he x' hx'
  exact ⟨y',⟨p,hp,hh⟩,hh'⟩

end Outlet

namespace Move

def origin (M : Move) (t : ℝ) : Set State := {x | M.upto (t,0,x)}

lemma Valid.origin (h : M.Valid X L) : ∃ R, X.Front L R M.origin := by
  obtain ⟨R,C,r,hr⟩ := h.upto.local_bound
  have hf := h.upto.tame.comp ((Func.fst (E := ℝ) (F := State)).prod
    ((Func.const 0).prod Func.snd))
  refine ⟨R,⟨_,hf,Eventually.of_forall fun _ _ => Iff.rfl⟩,C,hr.pos,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr.rad] with t ht x hx
  have ht' : t ∈ Icc 0 r := ⟨ht.1.le,ht.2.le⟩
  have hz : ‖(0:State)‖ ≤ r := by simpa using hr.rad.le
  obtain ⟨τ,d,hh,hh'⟩ := hr.sound ht' hz hx
  refine ⟨by simpa only [sub_zero] using hr.dist ht' hz hx,?_⟩
  exact fun ε hε => ⟨_,_,hh.enlarge hε.le,hh'⟩

lemma Valid.stable (h : M.Valid X L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ r : ℝ, 0 < r ∧ ∀ x y, ‖x‖ ≤ r → M.upto (t,x,y) →
      ∀ z : State, ‖z‖ ≤ r → ∃ u, M.upto (t,z,u) ∧ ‖u-y‖ ≤ 2*‖z-x‖ := by
  obtain ⟨R,C,r,hr⟩ := h.upto.local_bound
  filter_upwards [Ioo_mem_nhdsGT hr.rad,Ioo_mem_nhdsGT (one_div_pos.mpr hr.pos)] with t ht hc
  refine ⟨r,hr.rad,?_⟩
  intro x y hx hh z hz
  obtain ⟨u,hu,hu'⟩ := hr.change ⟨ht.1.le,ht.2.le⟩ hx hh z hz
  have he : C*t ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hr.pos).mp hc.2.le
  have hb := hu'.trans (mul_le_of_le_one_left (norm_nonneg _) he)
  exact ⟨u,hu,by linarith only [norm_le_norm_sub_add (u-y) (z-x),hb]⟩

lemma Valid.static (h : M.Valid X L) (ht : 0 ≤ t) (x : State) : M.upto (t,x,x) :=
  ⟨0,left_mem_Icc.mpr ht,h.hold _ _ le_rfl⟩

end Move
end System
end STLC3
