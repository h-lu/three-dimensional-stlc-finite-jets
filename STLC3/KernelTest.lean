/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotChoice

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Quadratic
open Module Sturm

universe v
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter E} {A : E → V →L[ℝ] W} {Q : E → Form V}

lemma remove_family {L : E → V →L[ℝ] ℝ} (hL : LinearFamily L) (w : V)
    (S : Submodule ℝ V) :
    LinearFamily (fun x => (remove w (L x)).comp S.subtypeL) := by
  intro u hu
  have hv := (S.subtypeL.analyticAt _).comp hu
  exact ((hL (fun _ => w) analyticAt_const).fun_smul hv).fun_sub
    ((hL _ hv).fun_smul analyticAt_const)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Decide nonnegativity on the moving kernel using only signs of
analytic expressions. No constant-rank assumption is needed. -/
theorem fixed [l.NeBot] (hl : Stable l) (ha : LinearFamily A) (hq : BilinearFamily Q) :
    Fixed l (fun x => OnKernel (A x) (Q x)) := by
  suffices ∀ n, finrank ℝ V < n → Fixed l (fun x => OnKernel (A x) (Q x)) from
    this _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing V with
  | zero => exact fun h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro hn
    have reduceStep (w : V) (hw : w ≠ 0) (L : E → V →L[ℝ] ℝ) (hL : LinearFamily L) :
        ∃ (S : Submodule ℝ V), (∀ v, ∃ u : S, ∀ D : V →L[ℝ] ℝ, remove w D u = remove w D v) ∧
          Fixed l (fun x =>
            let M := (remove w (L x)).comp S.subtypeL
            OnKernel ((A x).comp M) ((Q x).bilinearComp M M)) := by
      obtain ⟨S,hS,he⟩ := hyperplane hw
      have hm := remove_family hL w S
      refine ⟨S,he,ih (V := S) (fun u hu => ha _ (hm _ hu))
        (fun u v hu hv => hq _ _ (hm _ hu) (hm _ hv)) ?_⟩
      exact hS.trans_le (Nat.le_of_lt_succ hn)
    rcases constraint_pivot hl ha with hz|⟨w,D,hd⟩
    · rcases form_pivot hl hq with h|⟨w,hp|hm⟩
      · exact ⟨True,h.mono (fun x hx => eq_true (fun v _ => (hx v).ge))⟩
      · have hw : w ≠ 0 := by
          obtain ⟨x,hx⟩ := hp.exists
          intro he
          simp [he] at hx
        have hh : LinearFamily (fun x => pair (Q x) w) := by
          intro u hu
          exact (hq (fun _ => w) u analyticAt_const hu).fun_add
            (hq u (fun _ => w) hu analyticAt_const)
        obtain ⟨S,hS,hr⟩ := reduceStep w hw _ hh
        refine hr.congr ?_
        filter_upwards [hz,hp] with x hx hx'
        apply propext
        have hb := square hS hx'
        exact ⟨fun h v _ => hb.mpr (fun u => h u (hx _)) v,
          fun h u _ => hb.mp (fun v => h v (hx v)) u⟩
      · exact ⟨False,(hz.and hm).mono (fun x hx =>
          eq_false (fun h => hx.2.not_ge (h w (hx.1 w))))⟩
    · have hw : w ≠ 0 := by
        obtain ⟨x,hx⟩ := hd.exists
        intro he
        simp [he] at hx
      have hh : LinearFamily (fun x => D.comp (A x)) :=
        fun u hu => (D.analyticAt _).comp (ha u hu)
      obtain ⟨S,hS,hr⟩ := reduceStep w hw _ hh
      exact hr.congr (hd.mono fun x hx => propext (constraint hS hx (Q x)).symm)

theorem finite (ha : LinearFamily A) (hq : BilinearFamily Q) :
    FiniteTest (fun x => OnKernel (A x) (Q x)) := by
  intro u
  let : (tests u).NeBot := Filter.NeBot.mono inferInstance (le_tests u)
  obtain ⟨b,hb⟩ := fixed (tests_stable u) ha hq
  exact ⟨b,hb.filter_mono inf_le_left⟩

end Quadratic
end STLC3
