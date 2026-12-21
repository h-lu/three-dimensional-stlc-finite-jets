/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

open OnStrip

variable {l r x y : ℝ → ℝ} {M H J K T : Value tiny}

structure Range (l r : ℝ → ℝ) : Prop where
  left : Inside l
  right : Inside r
  order : along tiny l ≤ along tiny r

def Between (l r u : ℝ → ℝ) :=
  along tiny u ∈ Icc (along tiny l) (along tiny r)

def elapsed (B : Slot) (l r : ℝ → ℝ) :=
  along tiny B.span * (along tiny r - along tiny l)

def Smooth (f : Domain → ℝ) :=
  ∀ᶠ s in tiny, ∀ v ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (fun t => f (s,t)) v

lemma inside_iff : Inside u ↔ along tiny u ∈ Icc (0:Value tiny) 1 :=
  (along_icc (a := fun _ => 0) (b := fun _ => 1)).symm

lemma Between.of_eventually (h : ∀ᶠ s in tiny, u s ∈ Icc (l s) (r s)) :
    Between l r u := along_icc.mpr h

lemma Between.eventually (h : Between l r u) : ∀ᶠ s in tiny, u s ∈ Icc (l s) (r s) :=
  along_icc.mp h

namespace Range
variable (p : Range l r)
include p

lemma start : Between l r l := left_mem_Icc.mpr p.order
lemma stop : Between l r r := right_mem_Icc.mpr p.order

lemma inside (hu : Between l r u) : Inside u :=
  inside_iff.mpr (Icc_subset_Icc (inside_iff.mp p.left).1 (inside_iff.mp p.right).2 hu)

lemma sub (hx : Between l r x) (hy : Between l r y)
    (hxy : along tiny x ≤ along tiny y) : Range x y :=
  ⟨p.inside hx,p.inside hy,hxy⟩

omit p in
lemma subset (hx : Between l r x) (hy : Between l r y)
    (hu : Between x y u) : Between l r u := by
  exact Icc_subset_Icc hx.1 hy.2 hu

lemma fraction : along tiny r - along tiny l ≤ 1 :=
  (sub_le_self _ (inside_iff.mp p.left).1).trans (inside_iff.mp p.right).2

lemma positive (ht : 0 < along tiny B.span) : 0 ≤ B.elapsed l r :=
  mul_nonneg ht.le (sub_nonneg.mpr p.order)

lemma upper (ht : 0 < along tiny B.span) : B.elapsed l r ≤ along tiny B.span :=
  mul_le_of_le_one_right ht.le p.fraction

lemma short (ht : 0 < along tiny B.span) (hs : along tiny B.span ≪ₐ 1) :
    B.elapsed l r ≪ₐ 1 :=
  (below (p.positive ht) (p.upper ht)).faint hs

lemma term (ht : 0 < along tiny B.span) (hx : Between l r x) (hy : Between l r y)
    (hxy : along tiny x ≤ along tiny y) :
    B.elapsed x y ≲ₐ B.elapsed l r :=
  below ((p.sub hx hy hxy).positive ht)
    (mul_le_mul_of_nonneg_left (sub_le_sub hy.2 hx.1) ht.le)

lemma peak (hf : Smooth f) :
    ∃ u, Between l r u ∧ ∀ x, Between l r x → |observe x f| ≤ |observe u f| := by
  have hh : ∀ᶠ s in tiny, ∃ v ∈ Icc (l s) (r s),
      ∀ w ∈ Icc (l s) (r s), |f (s,w)| ≤ |f (s,v)| := by
    filter_upwards [p.left,p.right,along_le.mp p.order,hf] with s ha hb hc hd
    exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc)
      (show ContinuousOn (fun v => |f (s,v)|) (Icc (l s) (r s)) from
        fun v hv => (hd v (Icc_subset_Icc ha.1 hb.2 hv)).continuousAt.abs.continuousWithinAt)
  obtain ⟨v,hv⟩ := select_eventually hh
  refine ⟨v,Between.of_eventually (hv.mono fun _ h => h.1),fun x hx => ?_⟩
  rw [observe,observe,← along_abs,← along_abs]
  exact along_le.mpr ((hv.and hx.eventually).mono fun _ h => h.1.2 _ h.2)

lemma mean (ht : 0 < along tiny B.span) (hf : Smooth f) :
    ∃ u, Between l r u ∧
      observe r f - observe l f = B.elapsed l r * observe u (B.slope f) := by
  have hh : ∀ᶠ s in tiny, ∃ v ∈ Icc (l s) (r s),
      f (s,r s) - f (s,l s) = B.span s * (r s - l s) * B.slope f (s,v) := by
    filter_upwards [p.left,p.right,along_le.mp p.order,hf,along_pos.mp ht]
      with s ha hb hc hd he
    rcases hc.eq_or_lt with h|h
    · exact ⟨l s,left_mem_Icc.mpr hc,by simp [h]⟩
    have hg (v) (hv : v ∈ Icc (l s) (r s)) := hd v (Icc_subset_Icc ha.1 hb.2 hv)
    obtain ⟨v,hv,he'⟩ := exists_deriv_eq_slope (fun w => f (s,w)) h
      (fun _ hw => (hg _ hw).continuousAt.continuousWithinAt)
      (fun _ hw => (hg _ (Ioo_subset_Icc_self hw)).differentiableWithinAt)
    refine ⟨v,Ioo_subset_Icc_self hv,?_⟩
    simp only [slope,he']
    have hn := (sub_pos.mpr h).ne'
    field_simp
  obtain ⟨u,hu⟩ := select_eventually hh
  exact ⟨u,Between.of_eventually (hu.mono fun _ h => h.1),along_eq.mpr (hu.mono fun _ h => h.2)⟩

end Range
end Slot
end Transport
end STLC3
