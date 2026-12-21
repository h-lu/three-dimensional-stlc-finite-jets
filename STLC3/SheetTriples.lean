/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TaylorValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}

def loc (A : Sheet) (F : Frame) (z : Domain) := (Box.axes F).symm (A.q z)

def row3 (F : Frame) (p : Axis) : Space := (p F.ex,p F.ey,p F.ez)
def mom (A : Sheet) (F : Frame) (z : Domain) := row3 F (A.p z)

def dot3 (p v : Space) := v.1*p.1 + v.2.1*p.2.1 + v.2.2*p.2.2

lemma pay3 (F : Frame) (p : Axis) (v : Space) : p (Box.axes F v) = dot3 (row3 F p) v := by
  rw [F.row_eq,Box.first_axis,Box.second_axis,Box.third_axis]
  rfl

lemma loc_an (h : AnalyticAt ℝ A.q z) (F : Frame) : AnalyticAt ℝ (A.loc F) z :=
  ((Box.axes F).symm.analyticAt _).comp h

lemma eval_an (h : AnalyticAt ℝ A.p z) (v : State) : AnalyticAt ℝ (fun y => A.p y v) z :=
  analytic_eval h analyticAt_const

lemma mom_an (h : AnalyticAt ℝ A.p z) (F : Frame) : AnalyticAt ℝ (A.mom F) z :=
  (eval_an h _).prod ((eval_an h _).prod (eval_an h _))

def X (A : Sheet) (F : Frame) (z : Domain) := (A.loc F z).1
def Y (A : Sheet) (F : Frame) (z : Domain) := (A.loc F z).2.1
def Z (A : Sheet) (F : Frame) (z : Domain) := (A.loc F z).2.2

def P (A : Sheet) (F : Frame) (z : Domain) := A.p z F.ex
def Q (A : Sheet) (F : Frame) (z : Domain) := A.p z F.ey
def H (A : Sheet) (F : Frame) (z : Domain) := A.p z F.ez

lemma x_an (h : AnalyticAt ℝ A.q z) (F : Frame) : AnalyticAt ℝ (A.X F) z :=
  (analytic_fst _).comp (loc_an h F)

lemma y_an (h : AnalyticAt ℝ A.q z) (F : Frame) : AnalyticAt ℝ (A.Y F) z :=
  (analytic_fst _).comp ((analytic_snd _).comp (loc_an h F))

lemma z_an (h : AnalyticAt ℝ A.q z) (F : Frame) : AnalyticAt ℝ (A.Z F) z :=
  (analytic_snd _).comp ((analytic_snd _).comp (loc_an h F))

lemma pos_eq (A : Sheet) (F : Frame) (z : Domain) :
    A.q z = Box.axes F (A.X F z,A.Y F z,A.Z F z) :=
  ((Box.axes F).apply_symm_apply (A.q z)).symm

lemma mom_eq (A : Sheet) (F : Frame) (z : Domain) :
    A.mom F z = (A.P F z,A.Q F z,A.H F z) := rfl

end Transport.Sheet

end STLC3
