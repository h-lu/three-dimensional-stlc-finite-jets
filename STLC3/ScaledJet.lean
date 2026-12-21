/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledEntry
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

def skew (f : Family B D F i X univ K) (t : ℝ) (j k : Fin n) :=
  f.covector t (VectorField.lieBracket ℝ (f.terminal t j) (f.terminal t k) (f.stop t))

namespace ScaledPair
variable (A : ScaledPair f u s j k E) {V W : α → E → E}

structure Lift (l : Fin n) (V : α → E → E) : Prop where
  rel : ∀ᶠ a in u, Relates (A.Ψ a) 0 (V a) (A.d l a • f.terminal (s a) l)
  diff : ∀ᶠ a in u, DifferentiableAt ℝ (V a) 0
  value : Tendsto (fun a => V a 0) (u : Filter α) (𝓝 (A.velocity l))
  linear : Tendsto (fun a => fderiv ℝ (V a) 0) (u : Filter α) (𝓝 (A.slope l))

variable [CompleteSpace E]

theorem lift (hl : l ∈ Icc j k) : ∃ V, A.Lift l V := by
  have hu := (A.field l hl).pack
  rcases hl.1.eq_or_lt with e|h
  · subst l
    refine ⟨fun a x => A.U j (a,x),A.earlier,?_,A.velocity_limit hl,A.slope_limit hl⟩
    exact ((box_zero u E).eventually (pack_analytic hu)).mono fun _ ha => ha.differentiableAt
  obtain ⟨r,hr,he⟩ := A.arrive (h := l.val) h hl.2
  refine ⟨fun a x => Shift.pull r (A.U l) (a,A.τ a,x),A.later ⟨h,hl.2⟩ hr he,?_,
    hr.pull_limit hu A.time (A.velocity_limit hl),hr.pull_deriv hu A.time (A.slope_limit hl)⟩
  filter_upwards [(Shift.atTime A.time).eventually (pack_analytic (hr.pull_pack hu))]
    with a ha
  exact (ha.comp_of_eq (f := fun x => (A.τ a,x)) (x := (0:E))
    (analyticAt_const.prod analyticAt_id) rfl).differentiableAt

omit [CompleteSpace E] in
lemma limit_eval {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : α → E →L[ℝ] H} {x : α → E} {w : E →L[ℝ] H} {v : E}
    (hl : Tendsto L (u : Filter α) (𝓝 w)) (hx : Tendsto x (u : Filter α) (𝓝 v)) :
    Tendsto (fun a => L a (x a)) (u : Filter α) (𝓝 (w v)) := by
  have hc : Continuous (fun y : (E →L[ℝ] H) × E => y.1 y.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp (hl.prodMk_nhds hx)

def comm (l : Fin n) := A.slope k (A.velocity l) - A.slope l (A.velocity k)

variable {A}
omit [CompleteSpace E] in
lemma Lift.comm_limit (hv : A.Lift l V) (hw : A.Lift k W) :
    Tendsto (fun a => VectorField.lieBracket ℝ (V a) (W a) 0)
      (u : Filter α) (𝓝 (A.comm l)) :=
  (limit_eval hw.linear hv.value).sub (limit_eval hv.linear hw.value)

omit [CompleteSpace E] in
lemma Lift.pairing (hv : A.Lift l V) (hw : A.Lift k W) :
    ∀ᶠ a in u, f.covector (s a) (fderiv ℝ (A.Ψ a) 0
      (VectorField.lieBracket ℝ (V a) (W a) 0)) =
        A.d l a * A.d k a * f.skew (s a) l k := by
  filter_upwards [hv.rel,hw.rel,hv.diff,hw.diff,A.stop,A.base.eventually f.moving_regular]
    with a hl hk ha hb hs hg
  have e := f.related_cross l hg hs hl hk ha hb
  rw [f.terminal_cross] at e
  exact e


variable (A)
def spatialD (a : α) := fderiv ℝ (fun x => A.φ (a,x)) 0

def dual (M : α → ℝ) (a : α) :=
  (M a)⁻¹ • ((Visit.after f j).p (s a)).comp (A.spatialD a)

omit [CompleteSpace E] in
lemma chain :
    ∀ᶠ a in u, ∀ v, fderiv ℝ (A.Ψ a) 0 v =
        fderiv ℝ (f.suffix (s a) (j.val+1)) ((Visit.after f j).q (s a)) (A.spatialD a v) := by
  have hq := A.center.comp (box_zero u E)
  filter_upwards [A.start,(box_zero u E).eventually (A.field j (left_mem_Icc.mpr A.lt.le)).field,
    (A.small.prodMk_nhds hq).eventually (f.suffix_relates j)] with a hh ha hs v
  have he := (hs.analytic.differentiableAt.hasFDerivAt.comp 0 ha.analytic.differentiableAt.hasFDerivAt)
  rw [← hh]
  exact DFunLike.congr_fun he.fderiv v

omit [CompleteSpace E] in
lemma dual_eq (M : α → ℝ) :
    ∀ᶠ a in u, ∀ v, A.dual M a v = f.covector (s a) (fderiv ℝ (A.Ψ a) 0 v) / M a := by
  filter_upwards [A.chain,A.base.eventually (f.suffix_covector j)] with a hh hp v
  rw [hh,hp,div_eq_inv_mul]
  rfl

theorem skew_limit {M : α → ℝ} {p : E →L[ℝ] ℝ}
    (hp : Tendsto (A.dual M) (u : Filter α) (𝓝 p)) (hl : l ∈ Icc j k) :
    Tendsto (fun a => A.d l a * A.d k a * f.skew (s a) l k / M a)
      (u : Filter α) (𝓝 (p (A.comm l))) := by
  obtain ⟨V,hv⟩ := A.lift hl
  obtain ⟨W,hw⟩ := A.lift (right_mem_Icc.mpr A.lt.le)
  apply (limit_eval hp (hv.comm_limit hw)).congr'
  filter_upwards [A.dual_eq M,hv.pairing hw] with a ha he
  rw [ha,he]

lemma bracket_limit {M : α → ℝ} {p : E →L[ℝ] ℝ}
    (hp : Tendsto (A.dual M) (u : Filter α) (𝓝 p)) (hl : l ∈ Icc j k) :
    Tendsto (fun a => A.dual M a (VectorField.lieBracket ℝ (fun x => A.U l (a,x))
      (fun x => A.U k (a,x)) 0)) (u : Filter α) (𝓝 (p (A.comm l))) :=
  limit_eval hp ((limit_eval (A.slope_limit (right_mem_Icc.mpr A.lt.le)) (A.velocity_limit hl)).sub
    (limit_eval (A.slope_limit hl) (A.velocity_limit (right_mem_Icc.mpr A.lt.le))))

end ScaledPair
end Hierarchy.Family
end STLC3
