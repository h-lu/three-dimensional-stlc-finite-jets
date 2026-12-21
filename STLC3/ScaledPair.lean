/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotStrip
public import STLC3.TimeShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

/-- The scales and the size of the intervening time intervals in
Lemma 13 (compressed pairs). All indices are original word indices. -/
structure ScaledPair (f : Family B D F i X univ K) (u : Ultrafilter α)
    (s : α → ℝ) (j k : Fin n) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  lt : j < k
  base : Tendsto s (u : Filter α) (𝓝[>] 0)
  φ : α × E → State
  start : ∀ᶠ a in u, φ (a,0) = (Visit.after f j).q (s a)
  d : Fin n → α → ℝ
  U : Fin n → α × E → E
  field : ∀ l ∈ Icc j k, Rescaled u X (corner (i l)) φ (d l) (U l)
  pos : ∀ l ∈ Icc j k, ∀ᶠ a in u, 0 < d l a
  short : ∀ l ∈ Ioo j k, Tendsto (fun a => f.dur (s a) l / d l a) (u : Filter α) (𝓝 0)

namespace ScaledPair
variable (A : ScaledPair f u s j k E)

def τ (a : α) : Times n := fun l => if l ∈ Ioo j k then f.dur (s a) l / A.d l a else 0

lemma time : Tendsto A.τ (u : Filter α) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro l
  by_cases h : l ∈ Ioo j k
  · simpa only [τ,ite_eq_left h,Pi.zero_apply] using A.short l h
  simp [τ,h]

lemma actual (hl : l ∈ Ioo j k) :
    ∀ᶠ a in u, A.d l a * A.τ a l = f.dur (s a) l := by
  filter_upwards [A.pos l (Ioo_subset_Icc_self hl)] with a ha
  rw [τ,ite_eq_left hl,mul_div_cancel₀ _ ha.ne']

lemma center : Tendsto A.φ (Tame.Preparation.box u E) (𝓝 0) :=
  (A.field j (left_mem_Icc.mpr A.lt.le)).center

include A in
lemma small : Tendsto s (u : Filter α) (𝓝 0) :=
  A.base.mono_right nhdsWithin_le_nhds

def Ψ (a : α) (x : E) := f.suffix (s a) (j.val+1) (A.φ (a,x))

lemma stop : ∀ᶠ a in u, A.Ψ a 0 = f.stop (s a) := by
  filter_upwards [A.start,A.base.eventually (f.suffix_end j)] with a ha hb
  rw [Ψ,ha,hb]

def Arrives (r : α × Times n × E → E) (h : ℕ) : Prop :=
  ∀ᶠ z in Tame.Preparation.box u E, A.Ψ z.1 z.2 = f.suffix (s z.1) h (A.φ (z.1,r (z.1,A.τ z.1,z.2)))

lemma arrives_first : A.Arrives (fun z => z.2.2) (j.val+1) :=
  Eventually.of_forall fun _ => rfl

variable {r : α × Times n × E → E} {g : α × ℝ × E → E}
lemma advance (hr : Shift u r) (he : A.Arrives r l.val) (hl : l ∈ Ioo j k)
    (hg : ∀ᶠ z in Tame.Preparation.box u (ℝ × E), A.φ (z.1,g z) =
      X.evolve (corner_cube (i l)) (A.d l z.1*z.2.1) (A.φ (z.1,z.2.2))) :
    A.Arrives (Shift.next r g (ContinuousLinearMap.proj l)) (l.val+1) := by
  have ht := A.time
  have ht' := (tendsto_pi_nhds.mp ht l).comp (tendsto_fst (g := 𝓝 (0:E)))
  have hx : Tendsto (fun z : α × E => r (z.1,A.τ z.1,z.2)) (Tame.Preparation.box u E) (𝓝 0) :=
    hr.small.comp (Shift.fixedTime ht)
  have hq := A.center.comp (box_lift hx)
  have hh := (A.small.comp (tendsto_fst (g := 𝓝 (0:E)))).prodMk_nhds hq
  filter_upwards [he,hh.eventually (f.suffix_step l),
    (box_lift (ht'.prodMk_nhds hx)).eventually hg,tendsto_fst.eventually (A.actual hl)]
    with z hz hs hf ha
  simp only [Function.comp_apply] at hs hf
  rw [ha] at hf
  rw [hz,hs]
  exact congrArg (f.suffix (s z.1) (l.val+1)) hf.symm


variable [CompleteSpace E]

theorem arrive {h : ℕ} (h₁ : j.val+1 ≤ h) (h₂ : h ≤ k.val) :
    ∃ r, Shift u r ∧ A.Arrives r h := by
  induction h, h₁ using Nat.le_induction with
  | base => exact ⟨_,Shift.stationary u _ _,A.arrives_first⟩
  | succ h h₁ ih =>
    obtain ⟨r,hr,he⟩ := ih (by omega)
    let l : Fin n := ⟨h,by omega⟩
    have hl : l ∈ Ioo j k := ⟨h₁,h₂⟩
    obtain ⟨g,hg,hf⟩ := (A.field l (Ioo_subset_Icc_self hl)).flow (corner_cube (i l))
    exact ⟨_,hr.append hg (ContinuousLinearMap.proj l),A.advance hr he hl hf⟩

lemma later (hl : l ∈ Ioc j k) (hr : Shift u r) (he : A.Arrives r l.val) :
    ∀ᶠ a in u, Relates (A.Ψ a) 0 (fun x => Shift.pull r (A.U l) (a,A.τ a,x))
        (A.d l a • f.terminal (s a) l) := by
  have hx := hr.small.comp (Shift.atTime (E := E) A.time)
  have ht := tendsto_id.prodMk hx
  have hq := A.center.comp ht
  have hu := (A.field l (Ioc_subset_Icc_self hl)).field
  filter_upwards [(box_zero u E).eventually (box_local he),ht.eventually hu,
    (A.small.prodMk_nhds hq).eventually (f.suffix_enters l),
    (Shift.atTime A.time).eventually (hr.pull_relates (A.U l))]
    with a ha hv hs hp
  apply ((hp.comp hv).comp (hs.smul (A.d l a))).congr
  exact EventuallyEq.symm ha

omit [CompleteSpace E] in
lemma earlier :
    ∀ᶠ a in u, Relates (A.Ψ a) 0 (fun x => A.U j (a,x))
      (A.d j a • f.terminal (s a) j) := by
  have ht := box_zero u E
  have hq := A.center.comp ht
  have hu := (A.field j (left_mem_Icc.mpr A.lt.le)).field
  filter_upwards [ht.eventually hu,(A.small.prodMk_nhds hq).eventually (f.suffix_relates j)]
    with a hv hs
  exact hv.comp (hs.smul (A.d j a))

end ScaledPair
end Hierarchy.Family
end STLC3
