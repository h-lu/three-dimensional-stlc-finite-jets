/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation Tame.OnStrip Transport
variable {f g : Domain → ℝ} {p q : ℝ → Value tiny} {M N : Value tiny} {u v : ℝ}

variable {x y : ℝ → Value tiny}


lemma ArcRate.power (h : ArcRate f p) (n : ℕ) :
    ArcRate (fun z => f z^n) (fun w =>
      scalar tiny n * arc f w^(n-1) * p w) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,show scalar tiny 0 = 0 from rfl,zero_mul]
    exact ArcRate.fixed (a := fun _ => 1) analyticAt_const
  | succ n ih =>
    simp only [pow_succ, Nat.add_sub_cancel]
    apply (ih.product h).rename
    intro w
    have he : arc (fun z => f z ^ n) w = arc f w^n := along_pow ..
    rw [he,Nat.cast_succ,show scalar tiny ((n:ℝ)+1) = scalar tiny n+1 from rfl]
    cases n with
    | zero =>
      rw [Nat.cast_zero,show scalar tiny 0 = 0 from rfl]
      ring
    | succ n =>
      rw [Nat.add_sub_cancel,pow_succ]
      ring

lemma StripRate.rename (h : StripRate x p) (he : ∀ w, x w = y w)
    (hd : ∀ w ∈ Icc (0:ℝ) 1, p w = q w) : StripRate y q := by
  obtain ⟨a,f,ha,hn,hf,hx⟩ := h
  refine ⟨a,f,ha,hn,⟨hf.an,fun w hw => (hf.rate w hw).trans (by rw [hd w hw])⟩,
    fun w => (hx w).trans (by rw [he])⟩

lemma ArcRate.monomial (h : ArcRate f p) (n : ℕ) (ha : RegularValue M)
    (hb : RegularValue N) (hn : N ≠ 0) (hp : ∀ w ∈ Icc (0:ℝ) 1, arc f w ≠ 0) :
    StripRate (fun w => M*arc f w^n/N)
      (fun w => scalar tiny n*(M*arc f w^n/N)*(p w/arc f w)) := by
  apply (((StripRate.of_arc (h.power n)).factor ha).divide hb hn).rename
  · intro w
    change M*(along tiny (fun s => f (s,w)^n))/N = _
    rw [along_pow]; rfl
  intro w hw
  cases n with
  | zero =>
    rw [Nat.cast_zero,show scalar tiny 0 = 0 from rfl]
    ring
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ]
    have hu := hp w hw
    field_simp

end Taylor

end STLC3
