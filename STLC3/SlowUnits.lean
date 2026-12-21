/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowFirstScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

open Tame Tame.Radius

namespace FlowWord
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {i j a : Fin n}
    {L : Axis} {r M N : Value tiny} {u v : ℝ → ℝ} {w : ℝ} {b e : κ}
    {W V : Field}

variable {o : State}

def identityMap : BasisMap := ContinuousLinearEquiv.refl ℝ State

lemma unscaled (A : Sheet) : A.linear identityMap 1 1 = A := by
  have he : (fun u => (1:ℝ) • (A.p u).comp identityMap.symm.toContinuousLinearMap) = A.p := by
    funext v
    rw [one_smul]
    ext; rfl
  simp only [Sheet.linear,he,div_one]
  rfl

lemma unscaled_field (V : Field) : units identityMap 1 V = V := by
  funext x
  rw [units,one_smul]
  rfl


section Plain
variable (G : FlowWord κ n) (e : κ) (i : Fin n) (u : ℝ → ℝ)

def plain : Portion κ n :=
  ⟨G.A,G.l,e,univ,G.Y,G.F,fun _ => identityMap,fun _ _ => 1,
    fun _ => 1,fun _ => 1,fun _ => 1,G.ξ⟩

lemma body (s : ℝ) : ((G.plain e).slot i).body s = G.A i := unscaled _

lemma weight (s : ℝ) : ((G.plain e).slot i).weight s = s := mul_one s

lemma span : ((G.plain e).slot i).span = (G.A i).τ := by
  funext s
  rw [Slot.span,G.body]

lemma field (W : Field) (s : ℝ) :
    ((G.plain e).slot i).field W 1 s = W := unscaled_field W

lemma atArc : ((G.plain e).slot i).atArc u = G.site e i u := by
  have he : (fun s => ((G.plain e).slot i).point (Sheet.path u s)) =
      (fun s => (G.A i).based G.F (G.Y e) s (s,u s)) := by
    funext s
    rw [Slot.point,G.body,G.weight]
    change (G.A i).based G.F (units identityMap 1 (G.Y e)) s (s,u s) = _
    rw [unscaled_field]
  rw [Slot.atArc,he]
  rfl

lemma read (W : Field) :
    ((G.plain e).slot i).sample W 1 u = G.sample i u W := by
  funext s
  rw [Slot.sample,G.body,G.field]
  rfl

lemma live : ((G.plain e).slot i).active u = G.sample i u (G.Y (G.l i)) :=
  G.read e i u _

lemma probe (W : Field) (k : ℕ) :
    ((G.plain e).slot i).probe W 1 k u = G.sample i u (ad (G.Y e) W k) := by
  funext s
  rw [Slot.probe,G.body,G.field]
  change jet (ad (units identityMap 1 (G.Y e)) W k) _ = _
  rw [unscaled_field]
  rfl

lemma curve : ((G.plain e).slot i).curve u =
    fun s => Transport.hessian (G.Y (G.l i)) (G.q i u s) := by
  funext s
  rw [Slot.curve,G.body]
  change Transport.hessian (units identityMap 1 (G.Y (G.l i))) _ = _
  rw [unscaled_field]
  rfl

end Plain
end FlowWord
end Transport
end STLC3
