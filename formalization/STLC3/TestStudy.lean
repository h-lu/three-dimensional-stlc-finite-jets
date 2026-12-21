/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OutletFollow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

/-- Two independently specified finite families of tests at the same
penalty and in the same coordinate frame. The zero-radius source
convention is part of each outlet. -/
structure Study where
  frame : Frame
  dir : Plane
  price : ℝ
  left : Outlet
  right : Outlet


namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

structure Valid (A : Study) (X : System m) : Prop where
  pos : 0 < A.price
  left : A.left.Valid X A.frame.Z
  right : A.right.Valid X.opposite (-A.frame.Z)

def flip (A : Study) : Study := ⟨A.frame.flip,A.dir,A.price,A.right,A.left⟩

@[simp] lemma flip_flip (A : Study) : A.flip.flip = A := by
  cases A
  simp [flip]

lemma flip_height (A : Study) : A.flip.frame.Z = -A.frame.Z := rfl

lemma Valid.flip (h : A.Valid X) : A.flip.Valid X.opposite := by
  refine ⟨h.pos,h.right,?_⟩
  rw [flip_height,neg_neg,opposite_opposite]
  exact h.left

def atRay (A : Study) (p z : ℝ) := A.frame.point (p • A.dir) z

@[simp] lemma height (A : Study) (p z : ℝ) : A.frame.Z (A.atRay p z) = z := A.frame.Z_point _ _
@[simp] lemma plane (A : Study) (p z : ℝ) : A.frame.P (A.atRay p z) = p • A.dir := A.frame.P_point _ _
@[simp] lemma at_zero (A : Study) : A.atRay 0 0 = 0 := by
  simp [atRay,Frame.point,show ((0:Plane),(0:ℝ)) = 0 from rfl]
@[simp] lemma at_flip (A : Study) (p z : ℝ) : A.flip.atRay p (-z) = A.atRay p z := by
  simp [atRay,flip]

/-- All gains with a budget at most t. Both ends may be moved. -/
def gains (A : Study) (t p q z w : ℝ) : Set ℝ :=
  {g | ∃ s ∈ Icc 0 t, ∃ x y, A.left (s,p,A.atRay p z,x) ∧
    A.right (s,q,A.atRay q w,y) ∧ A.frame.gain A.price x y = g}

def value (A : Study) (t p q z w : ℝ) := sSup (A.gains t p q z w)

lemma Valid.empty (h : A.Valid X) (ht : 0 ≤ t) (p q z w : ℝ) :
    w-z-A.price*‖p • A.dir - q • A.dir‖ ∈ A.gains t p q z w :=
  ⟨0,left_mem_Icc.mpr ht,_,_,h.left.hold _ le_rfl _ _,h.right.hold _ le_rfl _ _,
    by simp [Frame.gain]⟩

lemma gains_mono (A : Study) (ht : u ≤ t) (p q z w : ℝ) :
    A.gains u p q z w ⊆ A.gains t p q z w := by
  rintro _ ⟨s,hs,x,y,hx,hy,rfl⟩
  exact ⟨s,⟨hs.1,hs.2.trans ht⟩,x,y,hx,hy,rfl⟩

lemma gains_flip (A : Study) (t p q z w : ℝ) :
    A.flip.gains t q p (-w) (-z) = A.gains t p q z w := by
  ext g
  unfold gains
  simp only [mem_ofPred_eq,at_flip]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact ⟨y,x,hy,hx,by simp [flip,Frame.gain,norm_sub_rev]; ring⟩
  rintro ⟨x,y,hx,hy,rfl⟩
  exact ⟨y,x,hy,hx,by simp [flip,Frame.gain,norm_sub_rev]; ring⟩

lemma value_flip (A : Study) (t p q z w : ℝ) :
    A.flip.value t q p (-w) (-z) = A.value t p q z w := by rw [value,gains_flip,value]

abbrev Args := ℝ × (ℝ × ℝ) × ℝ × ℝ

def eval (A : Study) (u : Args) := A.value u.1 u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2

lemma ray_func (A : Study) : Func (fun u : ℝ × ℝ => A.atRay u.1 u.2) :=
  (Func.linear A.frame.symm.toContinuousLinearMap).comp
    ((Func.fst.smul (Func.const A.dir)).prod Func.snd)

theorem Valid.func (h : A.Valid X) : Func A.eval := by
  have a := Func.fst (E := Args × ℝ) (F := ℝ × State × State)
  have arg := Func.fst.comp a
  have b := Func.snd (E := Args × ℝ) (F := ℝ × State × State)
  have s := Func.fst.comp b
  have xy := Func.snd.comp b
  have pq := Func.fst.comp (Func.snd.comp arg)
  have zw := Func.snd.comp (Func.snd.comp arg)
  have p := Func.fst.comp pq
  have q := Func.snd.comp pq
  have hp := h.left.tame.comp (s.prod (p.prod
    ((A.ray_func.comp (p.prod (Func.fst.comp zw))).prod (Func.fst.comp xy))))
  have hq := h.right.tame.comp (s.prod (q.prod
    ((A.ray_func.comp (q.prod (Func.snd.comp zw))).prod (Func.snd.comp xy))))
  have hg := ((A.frame.gain_func A.price).comp xy).eq (Func.snd.comp a)
  have ht := ((Func.const 0).le s).and (s.le (Func.fst.comp arg))
  have hrel : Rel (fun z : Args × ℝ =>
      z.2 ∈ A.gains z.1.1 z.1.2.1.1 z.1.2.1.2 z.1.2.2.1 z.1.2.2.2) := by
    refine (ht.and (hp.and (hq.and hg))).ex.congr ?_
    intro z
    simp only [Prod.exists,gains,mem_ofPred_eq,mem_Icc]
    exact exists_congr fun t => by
      constructor
      · rintro ⟨x,y,ht,hv⟩
        exact ⟨ht,x,y,hv⟩
      rintro ⟨ht,x,y,hv⟩
      exact ⟨x,y,ht,hv⟩
  exact hrel.sup

end Study
end System
end STLC3
