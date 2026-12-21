/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TravelPlans
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {L : Axis} {R H C D r s t : ℝ} {x y z : State}

/-- Arguments are budget, radius, initial state and resulting endpoint.
At radius zero allow an initial source. Translation in height is used
to extend a test beyond the actual source height. -/
abbrev Outlet := ℝ × ℝ × State × State → Prop

namespace Outlet
variable {p : ℝ} {A B : Outlet}

structure Bound (A : Outlet) (X : System m) (L : Axis) (R C r : ℝ) : Prop where
  coeff : 1 ≤ C
  rad : 0 < r
  sound : ∀ {t p x y}, t ∈ Icc 0 r → ‖x‖ ≤ r → A (t,p,x,y) → (p = 0 → x = 0) →
    ∃ τ d, X.Route L R x y τ d 0 ∧ τ+d ≤ C*t
  dist : ∀ {t p x y}, t ∈ Icc 0 r → ‖x‖ ≤ r → A (t,p,x,y) → ‖y-x‖ ≤ C*t
  change : ∀ {t p x y}, t ∈ Icc 0 r → ‖x‖ ≤ r → A (t,p,x,y) →
    ∀ x' : State, ‖x'‖ ≤ r → ∃ y', A (t,p,x',y') ∧ ‖(y'-y)-(x'-x)‖ ≤ C*t*‖x'-x‖

structure Valid (A : Outlet) (X : System m) (L : Axis) : Prop where
  tame : Rel A
  hold : ∀ t : ℝ, 0 ≤ t → ∀ p x, A (t,p,x,x)
  local_bound : ∃ R C r, A.Bound X L R C r

lemma Bound.pos (h : A.Bound X L R C r) : 0 < C := zero_lt_one.trans_le h.coeff

lemma Bound.mono (h : A.Bound X L R C r) (hR : R ≤ H) (hc : C ≤ D) (hs : 0 < s)
    (hr : s ≤ r) : A.Bound X L H D s := by
  refine ⟨h.coeff.trans hc,hs,?_,?_,?_⟩
  · intro t p x y ht hx hm hz
    obtain ⟨τ,d,hh,he⟩ := h.sound ⟨ht.1,ht.2.trans hr⟩ (hx.trans hr) hm hz
    exact ⟨τ,d,hh.widen hR,he.trans (mul_le_mul_of_nonneg_right hc ht.1)⟩
  · intro t p x y ht hx hm
    exact (h.dist ⟨ht.1,ht.2.trans hr⟩ (hx.trans hr) hm).trans
      (mul_le_mul_of_nonneg_right hc ht.1)
  intro t p x y ht hx hm x' hx'
  obtain ⟨y',hh,he⟩ := h.change ⟨ht.1,ht.2.trans hr⟩ (hx.trans hr) hm x' (hx'.trans hr)
  exact ⟨y',hh,he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht.1)
    (norm_nonneg _))⟩

lemma Valid.common (h : A.Valid X L) {Y : System m} {K : Axis} (h' : B.Valid Y K) :
    ∃ R C r, A.Bound X L R C r ∧ B.Bound Y K R C r := by
  obtain ⟨R,C,r,hm⟩ := h.local_bound
  obtain ⟨H,D,s,hn⟩ := h'.local_bound
  have hh := lt_min hm.rad hn.rad
  exact ⟨max R H,max C D,min r s,hm.mono (le_max_left _ _) (le_max_left _ _) hh
    (min_le_left _ _),hn.mono (le_max_right _ _) (le_max_right _ _) hh (min_le_right _ _)⟩

def first (P : ℝ × State → Prop) : Outlet := fun z =>
  z.2.2.1 = z.2.2.2 ∨ (z.2.1 = 0 ∧ 0 < z.1 ∧ P (z.1,z.2.2.2-z.2.2.1))

lemma first_rel {P : ℝ × State → Prop} (hp : Rel P) : Rel (first P) := by
  have q := Func.snd (E := ℝ) (F := ℝ × State × State)
  have x := Func.fst.comp (Func.snd.comp q)
  have y := Func.snd.comp (Func.snd.comp q)
  exact (x.eq y).or (((Func.fst.comp q).eq (Func.const 0)).and
    (((Func.const 0).lt Func.fst).and (hp.comp (Func.fst.prod (y.sub x)))))

theorem sources {S : ℝ → Set State} (h : X.Sources S) (L : Axis) :
    ∃ A : Outlet, A.Valid X L ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S t, A (t,0,0,x) := by
  obtain ⟨P,hp,he⟩ := h.tame
  obtain ⟨C,hc,ha⟩ := h.actual
  have hm := X.region.Mpos
  let D := 1 + C + X.region.M*C
  have hd : 1 ≤ D := by unfold D; linarith [mul_pos hm hc]
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨r,hr,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (he.and (ha.and (Ioo_mem_nhdsGT (div_pos X.region.horizon_pos hc))))
  have hh {t : ℝ} {x : State} (ht : t ∈ Icc 0 (r/2)) (ht' : 0 < t) (hx : P (t,x)) :
      C*t < X.region.horizon ∧ x ∈ X.reachable (C*t) := by
    obtain ⟨h₁,h₂,h₃⟩ := hu ⟨ht',ht.2.trans_lt (half_lt_self hr)⟩
    exact ⟨by rw [mul_comm]; exact (lt_div_iff₀ hc).mp h₃.2,h₂ ((h₁ _).mpr hx)⟩
  refine ⟨first P,⟨first_rel hp,fun _ _ _ _ => .inl rfl,0,D,r/2,hd,half_pos hr,?_,?_,?_⟩,?_⟩
  · rintro t p x y ht hx (hxy|⟨hp',ht',hy⟩) hz
    · change x = y at hxy
      subst y
      exact ⟨_,_,Route.refl _,by simpa using mul_nonneg hd'.le ht.1⟩
    have hx' := hz hp'
    dsimp only at hy
    rw [hx',sub_zero] at hy
    obtain ⟨ha',hb⟩ := hh ht ht' hy
    obtain ⟨τ,hτ,htr⟩ := Route.reachable (L := L) (R := 0) ha' hb
    rw [hx']
    exact ⟨_,_,htr,by rw [add_zero]; exact hτ.trans (mul_le_mul_of_nonneg_right
      (by unfold D; linarith [mul_pos hm hc]) ht.1)⟩
  · rintro t p x y ht hx (hxy|⟨_,ht',hy⟩)
    · change x = y at hxy
      rw [hxy,sub_self,norm_zero]; exact mul_nonneg hd'.le ht.1
    obtain ⟨ha',hb⟩ := hh ht ht' hy
    have hr' := reachable_le ha' hb
    rw [← mul_assoc] at hr'
    exact hr'.trans (mul_le_mul_of_nonneg_right (by unfold D; linarith) ht.1)
  · intro t p x y ht hx hxy x' _
    refine ⟨y+(x'-x),?_,?_⟩
    · unfold first at *
      simp only [show y+(x'-x)-x' = y-x by abel]
      rcases hxy with he|he
      · change x = y at he
        exact .inl (by rw [← he]; abel)
      exact .inr he
    rw [add_sub_cancel_left,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg hd'.le ht.1) (norm_nonneg _)
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht' x hx
  exact .inr ⟨rfl,ht',by simpa using (ht x).mp hx⟩

end Outlet
end System
end STLC3
