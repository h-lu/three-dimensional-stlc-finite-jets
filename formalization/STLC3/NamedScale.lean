/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastElapsed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame Tame.Radius Tame.Preparation

/-- A scalar represented by a definable function on the right of zero.
In particular, representatives can be used in the uniform strip estimates. -/
def Named (x : Value tiny) := ∃ f, one.known f ∧ along tiny f = x

namespace Named
variable {x y : Value tiny} {f : ℝ → ℝ}

lemma analytic (hf : AnalyticAt ℝ f 0) : Named (along tiny f) :=
  ⟨f,regular.point.call (tendsto_id.mono_left nhdsWithin_le_nhds) hf,rfl⟩

lemma unit : Named 1 := ⟨_,one.const 1,rfl⟩

lemma zero : Named 0 := ⟨_,one.const 0,rfl⟩

lemma mul (h : Named x) (k : Named y) : Named (x*y) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := k
  exact ⟨_,one.mul hf hg,rfl⟩

lemma div (h : Named x) (k : Named y) : Named (x/y) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := k
  exact ⟨_,one.div hf hg,rfl⟩

lemma inv (h : Named x) : Named x⁻¹ := by simpa using unit.div h

lemma abs (h : Named x) : Named |x| := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨_,one.abs hf,along_abs ..⟩

lemma pow (h : Named x) (k : ℕ) : Named (x^k) := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨_,one.pow hf k,along_pow ..⟩

lemma axis (h : Named x) (o : Option ℕ) : Named (AxisChoice.size o x) := by
  cases o with
  | none => exact zero
  | some k => exact h.pow k

lemma min (h : Named x) (k : Named y) : Named (min x y) := by
  rcases le_total x y with he|he
  · rwa [min_eq_left he]
  rwa [min_eq_right he]

lemma positive (hf : one.known f) (hp : 0 < along tiny f) : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f s := by
  rcases one.dichotomy hf (one.const 0) with hh|hh
  · obtain ⟨s,hs,he⟩ := ((hh.filter_mono tiny_le).and (along_pos.mp hp)).exists
    exact (he.not_ge hs).elim
  exact hh

lemma represented (h : Named x) (hp : 0 < x) : ∃ f, one.known f ∧
    (∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f s) ∧ along tiny f = x := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨f,hf,positive hf hp,rfl⟩

end Named
end Scale

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

structure Extent (G : FlowWord κ n) (L : Axis) (M : Value tiny) : Prop where
  attained : ∃ i, ∃ w ∈ Icc (0:ℝ) 1, |G.coordAt i (fun _ => w) L| = M
  upper : ∀ i u, Inside u → G.coordAt i u L ≲ₐ M
  pos : 0 < M
  small : M ≪ₐ 1
  solid : Solid M
  named : Named M

namespace Fast
variable (h : G.Fast e o)
include h

lemma extent (L : Axis) (hn : ∀ i u, Inside u → G.coordAt i u L ≠ 0) :
    ∃ M, G.Extent L M := by
  obtain ⟨a,_⟩ := h.occurs e
  obtain ⟨i,w,hw,hb⟩ := h.highest a L
  have hz := hn i _ (fixed_inside hw)
  have hs := h.slice i hw L
  have ht := real_solid hs hz
  refine ⟨_,⟨i,w,hw,rfl⟩,?_,abs_pos.mpr hz,Faint.abs_left.mpr (h.coord_small _ (fixed_inside hw) L),
    ht.trans (Dominated.abs_right.mpr (same _)),(Named.analytic hs).abs⟩
  intro j u hu
  rw [Dominated.abs_right]
  exact real_strip ((h.trace L).analytic j) ht (hb j) hu

lemma extents : ∃ R S, G.Extent G.F.X₁ R ∧ G.Extent G.F.Y₁ S := by
  obtain ⟨R,hR⟩ := h.extent _ (fun i _ hu => h.x_ne i hu)
  obtain ⟨S,hS⟩ := h.extent _ (fun i _ hu => h.y_ne i hu)
  exact ⟨R,S,hR,hS⟩

end Fast
end Transport.FlowWord

end STLC3
