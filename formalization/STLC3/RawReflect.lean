/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RawChain
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {a b B A C δ ε : ℝ} {α f g R : ℝ → ℝ} {d : ℕ}


variable {e : ℝ} {Z : ℕ → ℝ → ℝ}


def reflected (k : ℕ) (Z : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  (-1:ℝ)^(j+k)*Z j (-t)

lemma reflect_mem {x : ℝ} (hx : x ∈ Icc (-b) (-a)) : -x ∈ Icc a b :=
  ⟨le_neg.mp hx.2,neg_le.mp hx.1⟩

lemma reflect_measure (a b : ℝ) : QuasiMeasurePreserving (fun t : ℝ => -t)
    (volume.restrict (Icc (-b) (-a))) (volume.restrict (Icc a b)) :=
  ((volume : Measure ℝ).measurePreserving_neg).quasiMeasurePreserving.restrict
    (fun _ hx => reflect_mem hx)

theorem Raw.reflect (h : Raw Z d α f C e a b) (k : ℕ) :
    Raw (reflected k Z) d (fun t => α (-t)) (fun t => f (-t)) C e (-b) (-a) := by
  refine ⟨neg_le_neg h.le,h.pos,h.nn,?_,?_,?_,?_,?_,?_⟩
  · exact ((IntervalIntegrable.iff_comp_neg (f := α) (a := a) (b := b)
      (by simp)).mp h.alpha).symm
  · exact (reflect_measure a b).ae h.an
  · apply h.bound.mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,reflect_mem hx,rfl⟩
  · exact fun j hj => (ac_reflect h.le (h.regular j hj)).const_mul _
  · ext t
    simp [reflected,h.stop]
  intro j hj
  filter_upwards [(reflect_measure a b).ae (h.rate j hj)] with t ht
  obtain ⟨y,hy,he⟩ := ht
  have h₁ := hy.comp t (hasDerivAt_id' t).neg
  refine ⟨_,h₁.const_mul ((-1:ℝ)^(j+k)),fun L hL => ?_⟩
  have hh := he L (fun i hi => by
    have he' := hL i hi
    simpa only [reflected,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using he')
  unfold reflected
  rw [show j+1+k = j+k+1 by omega,pow_succ]
  rw [show (-1:ℝ)^(j+k)*(y* -1) - α (-t)*((-1:ℝ)^(j+k)*(-1)*Z (j+1) (-t)) =
    -((-1:ℝ)^(j+k))*(y-α (-t)*Z (j+1) (-t)) by ring]
  rwa [abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul]

lemma reflected_tail (Z : ℕ → ℝ → ℝ) :
    (fun i => reflected 1 Z (i+1)) = reflected 2 (fun i => Z (i+1)) := rfl

end IntervalChain
end STLC3
