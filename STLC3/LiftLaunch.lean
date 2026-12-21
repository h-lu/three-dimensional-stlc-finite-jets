/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LiftSources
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

variable {k : ℚ} {η δ γ D : ℝ} {W : ℝ → ℝ}

variable {S U : ℝ → Set State} {s : State × ℝ} {M : Move}
    {N : ℕ} {H : A.Lifts}

namespace Lifts

variable {T : ℝ} {V : Move} {s' : State × ℝ}

/-- At zero radius a source uses the ambient budget. At a positive
radius the prefix can be compared at its own elapsed time. -/
def Launch (H : A.Lifts) (S : ℝ → Set State) (M : Move) (T : ℝ) :=
  ∀ s ∈ H.starts S T, ∃ p ∈ Icc 0 T, s.2 = H.weight p ∧
    ∀ t ∈ Icc 0 T, (p = 0 → t = T) →
      ∀ x, M (t,s.1,x) → A.left (t,p,(H.point p).1,x)

lemma launch (H : A.Lifts) (ht : Cut.TestsFor A.left S M) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), H.Launch S M T := by
  obtain ⟨δ,hδ,hh⟩ := ht.local_test
  filter_upwards [ht.source,Ioo_mem_nhdsGT hδ,H.initial.small δ hδ] with T hu hv hw s hs
  rcases hs with hs|⟨p,hp,rfl⟩
  · refine ⟨0,left_mem_Icc.mpr hv.1.le,(show s.2 = 0 from hs.2).trans
      H.puiseux.zero.symm,?_⟩
    intro t _ he x hx
    rw [he rfl] at hx ⊢
    rw [point_zero]
    exact hu _ hs.1 _ hx
  refine ⟨p,hp,rfl,?_⟩
  intro t ht _ x hx
  exact hh t ⟨ht.1,ht.2.trans hv.2.le⟩ _ (hw _ ⟨p,hp,rfl⟩) _ hx _

/-- Both endpoint comparisons, including the penalty paid at an
intermediate cut meeting. -/
structure Safe (H : A.Lifts) (T : ℝ) : Prop where
  gap : ∀ p ∈ Icc 0 T, ∀ q ∈ Icc 0 T, ∀ x y,
    A.left (T,p,(H.point p).1,x) → A.right (T,q,(H.flip.point q).1,y) →
    A.frame.gain A.price x y ≤ -(H.c*(H.weight p+H.weight q))
  prefix_cost : ∀ p ∈ Icc 0 T, ∀ q ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x,
    A.left (t,p,(H.point p).1,x) →
    A.frame.gain A.price x (H.point q).1 ≤ H.C*t*H.weight p

lemma safe (H : A.Lifts) (ha : A.Valid X) : ∀ᶠ T in 𝓝[>] (0:ℝ), H.Safe T := by
  obtain ⟨R,C,b,r,hr⟩ := ha.range
  filter_upwards [Ioo_mem_nhdsGT H.rad,Ioo_mem_nhdsGT hr.radius,
    small_height H.top.1 hr.radius,small_height H.bottom.1 hr.radius]
    with T hd ht hu hv
  have he {s : ℝ} (h : s ∈ Icc 0 T) : s ∈ Icc 0 H.δ := ⟨h.1,h.2.trans hd.2.le⟩
  have he' {s : ℝ} (h : s ∈ Icc 0 T) : s ∈ Icc 0 r := ⟨h.1,h.2.trans ht.2.le⟩
  have hT := right_mem_Icc.mpr ht.1.le
  constructor
  · intro p hp q hq x y hx hy
    have hh := hr.upper (he' hT) (he' hp) (he' hq) (hu p hp) (hv q hq)
    have hy' : A.right (T,q,A.atRay q (H.lower q),y) := by
      simpa only [point,flip,at_flip] using hy
    exact (le_csSup ⟨_,hh⟩ ⟨T,hT,x,y,hx,hy',rfl⟩).trans
      (H.charges.gap _ (he hp) _ (he hq) _ (he hT))
  intro p hp q hq t ht x hx
  have hh := hr.upper (he' ht) (he' hp) (he' hq) (hu p hp) (hu q hq)
  exact (le_csSup ⟨_,hh⟩ ⟨t,right_mem_Icc.mpr ht.1,x,(H.point q).1,hx,
    ha.right.hold _ ht.1 q _,rfl⟩).trans
      (H.charges.prefix_left _ (he hp) _ (he hq) _ (he ht))

lemma Safe.compare (h : H.Safe T) (hm : H.Launch S M T) (hv : H.flip.Launch U V T)
    (ht : 0 ≤ T) (hs : s ∈ H.starts S T) (hs' : s' ∈ H.flip.starts U T)
    (hx : M (T,s.1,x)) (hy : V (T,s'.1,y)) :
    A.frame.gain A.price x y ≤ -(H.c*(s.2+s'.2)) := by
  obtain ⟨p,hp,he,hx'⟩ := hm _ hs
  obtain ⟨q,hq,he',hy'⟩ := hv _ hs'
  rw [he,he']
  have hT := right_mem_Icc.mpr ht
  exact h.gap p hp q hq x y (hx' _ hT (fun _ => rfl) _ hx) (hy' _ hT (fun _ => rfl) _ hy)

lemma Safe.meeting (h : H.Safe T) (hm : H.Launch S M T) (ht : t ∈ Icc 0 T)
    (hs : s ∈ H.starts S T) (hx : M (t,s.1,x)) (hx' : M (T,s.1,x)) (hq : q ∈ Icc 0 T) :
    A.frame.gain A.price x (H.point q).1 ≤ H.C*t*s.2 := by
  obtain ⟨p,hp,he,ha⟩ := hm _ hs
  rw [he]
  by_cases hp' : p = 0
  · subst p
    have hT := right_mem_Icc.mpr (ht.1.trans ht.2)
    have hh := h.prefix_cost _ hp _ hq _ hT _ (ha _ hT (fun _ => rfl) _ hx')
    simpa only [H.puiseux.zero,mul_zero] using hh
  exact h.prefix_cost _ hp _ hq _ ht _ (ha _ ht (fun h => (hp' h).elim) _ hx)
end Lifts

end Study
end System
end STLC3
