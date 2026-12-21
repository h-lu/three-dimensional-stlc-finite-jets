/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcLinear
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

namespace ArcRate
variable (h : ArcRate f p)
include h


lemma slow (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ≪ₐ arc f w)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : arc f u ∼ₐ arc f v := by
  obtain ⟨z,hz,hmax⟩ := h.highest
  have he (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      arc f x - arc f y ≪ₐ arc f z := h.small (fun _ hw => (hd _ hw).trans (hmax _ hw)) hx hy
  exact (he _ _ hu hv).trans (he _ _ hv hz).close.2

lemma keep (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ≪ₐ |arc f w| + |M|)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (he : arc f v ≲ₐ M) :
    arc f u ≲ₐ M ∧ arc f u - arc f v ≪ₐ M := by
  obtain ⟨z,hz,hmax⟩ := h.highest
  have hg (w) (hw : w ∈ Icc (0:ℝ) 1) := (hd _ hw).trans
    (abs_sum ((hmax _ hw).trans (left_abs _ M)) (right_abs (arc f z) M))
  have hs := (h.small hg hz hv).shift he (same _)
  exact ⟨(hmax _ hu).trans hs,(h.small hg hu hv).trans (abs_sum hs (same _))⟩

lemma coupled (hg : ArcRate g q)
    (hd : ∀ w ∈ Icc (0:ℝ) 1, let N := |M| + (|arc f w| + |arc g w|); p w ≪ₐ N ∧ q w ≪ₐ N)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hf : arc f v ≲ₐ M) (hh : arc g v ≲ₐ M) :
    arc f u - arc f v ≪ₐ M ∧ arc g u - arc g v ≪ₐ M := by
  obtain ⟨z,hz,hmax⟩ := h.highest
  obtain ⟨w,hw,hmax'⟩ := hg.highest
  let D := |arc f z| + |arc g w|
  have he (x) (hx : x ∈ Icc (0:ℝ) 1) :
      |M| + (|arc f x| + |arc g x|) ≲ₐ |D|+|M| :=
    (Dominated.abs_left.mpr (right_abs _ _)).add
      ((abs_sum ((hmax x hx).trans (left_abs _ _)) ((hmax' x hx).trans (right_abs _ _))).trans
        (left_abs D M))
  have ha x hx := (hd x hx).1.trans (he x hx)
  have hb x hx := (hd x hx).2.trans (he x hx)
  have hs : D ≲ₐ M := by
    by_contra hn
    have hD := abs_sum (same D) (smaller hn).weak
    have h₁ := ((h.small ha hz hv).trans hD).sum_small ((hg.small hb hw hv).trans hD)
    have h₂ := (hf.faint (smaller hn)).sum_small (hh.faint (smaller hn))
    have hl : D ≲ₐ |arc f z - arc f v| + |arc g w - arc g v| +
        (|arc f v|+|arc g v|) := by
      apply below (add_nonneg (abs_nonneg _) (abs_nonneg _))
      unfold D
      linarith [abs_sub_abs_le_abs_sub (arc f z) (arc f v),abs_sub_abs_le_abs_sub (arc g w) (arc g v)]
    exact unit_of_ne (by intro hz; rw [hz] at hn; exact hn (no_size _)) (hl.faint (h₁.add h₂))
  exact ⟨(h.small ha hu hv).trans (abs_sum hs (same _)),
    (hg.small hb hu hv).trans (abs_sum hs (same _))⟩

end ArcRate
end Taylor

end STLC3
