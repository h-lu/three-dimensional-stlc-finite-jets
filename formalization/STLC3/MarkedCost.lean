/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CostSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {M N : Move}
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Pack
variable {P : Pack E} {j : Label m}

open Study Study.ContactSequence
variable {A : Study} {f : ℝ → ℝ}

abbrev Witness (E : Type) := Pieces E × ℝ

def witnesses (P : Pack E) : Set (Witness E) := P.pieces ×ˢ Icc (-1:ℝ) 0

lemma compact_witnesses (P : Pack E) : IsCompact P.witnesses := P.pieces_compact.prod isCompact_Icc

lemma tame_witnesses (P : Pack E) : Rel (· ∈ P.witnesses) :=
  (P.pieces_tame.comp Func.fst).and
    (((Func.const (-1)).le Func.snd).and (Func.snd.le (Func.const 0)))

abbrev Defect := Plane × State × ℝ

def loss (z : Defect) := max (max ‖z.1‖ ‖z.2.1‖) z.2.2

lemma loss_func : Func loss :=
  func_max (func_max Func.fst.norm (Func.fst.comp Func.snd).norm) (Func.snd.comp Func.snd)

lemma loss_cont : Continuous loss := by unfold loss; fun_prop

def defect (P : Pack E) (A : Study) (X : System m) (j : Label m)
    (z : BandPoint × Witness E) : Defect :=
  let p := (z.1.1.1,z.2.1)
  let q := centre A z.1
  let y := P.first X j (p,0,q)
  (A.frame.P y-z.2.2 • A.dir,P.last (p,0,y)-q,z.1.1.2^2-z.1.1.1*z.2.1.2.1)

def cost (P : Pack E) (A : Study) (X : System m) (j : Label m) :=
  loss ∘ P.defect A X j

lemma defect_analytic (A : Study) (X : System m) (j : Label m)
    {p : Witness E} (hp : p ∈ P.witnesses) :
    AnalyticAt ℝ (P.defect A X j) (0,p) := by
  let a := ((0:BandPoint),p)
  have z := analytic_fst a
  have w := analytic_snd a
  have b := (analytic_fst _).comp z
  have t := (analytic_fst _).comp b
  have r := (analytic_snd _).comp b
  have u := (analytic_fst _).comp w
  have hq := A.analytic_ray.comp_of_eq (r.prod ((analytic_snd _).comp z)) rfl
  have h₁ := (first_analytic (X := X) (j := j) hp.1).comp_of_eq
    ((t.prod u).prod (analyticAt_const.prod hq)) (Prod.ext rfl (Prod.ext rfl (A.at_zero)))
  have he : P.first X j ((0,p.1),0) = 0 := by
    exact (first_base (X := X) (j := j) hp.1).self_of_nhds.trans (X.evolve_zero _)
  have h₂ := (last_analytic hp.1).comp_of_eq
    ((t.prod u).prod (analyticAt_const.prod h₁)) (by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change P.first X j ((0,p.1),0,A.atRay 0 0) = 0
      rw [A.at_zero]
      exact he)
  have h₃ := (A.frame.P.analyticAt _).comp h₁
  have h₄ := ((analytic_snd _).comp w).fun_smul (analyticAt_const (v := A.dir))
  have h₅ := t.fun_mul ((analytic_fst _).comp ((analytic_snd _).comp u))
  exact (h₃.fun_sub h₄).prod ((h₂.fun_sub hq).prod ((r.fun_pow 2).fun_sub h₅))

theorem tame_cost [FiniteDimensional ℝ E] (P : Pack E) (A : Study) (X : System m) (j : Label m) :
    ∃ G, Func G ∧ ∀ᶠ z in 𝓝 (0:BandPoint), ContinuousOn (fun p => G (z,p)) P.witnesses ∧
      ∀ p ∈ P.witnesses, P.cost A X j (z,p) = G (z,p) := by
  have hc := (isCompact_singleton (x := (0:BandPoint))).prod P.compact_witnesses
  have ha : ∀ z ∈ {(0:BandPoint)} ×ˢ P.witnesses, AnalyticAt ℝ (P.defect A X j) z := by
    rintro ⟨z,p⟩ ⟨(rfl : z = 0),hp⟩
    exact defect_analytic _ _ _ hp
  obtain ⟨g,hg,he⟩ := near_compact hc ha
  have hh : ∀ᶠ z in 𝓝 (0:BandPoint), ∀ p ∈ P.witnesses,
      ContinuousAt g (z,p) ∧ P.defect A X j (z,p) = g (z,p) := by
    apply tube (P := fun y => ContinuousAt g y ∧ P.defect A X j y = g y) P.compact_witnesses
    intro p hp
    have ht := he (0,p) ⟨rfl,hp⟩
    exact (((defect_analytic A X j hp).congr ht).eventually_analyticAt.and ht).mono
      fun _ h => ⟨h.1.continuousAt,h.2⟩
  refine ⟨_,loss_func.comp hg,?_⟩
  filter_upwards [hh] with z hz
  exact ⟨fun p hp => (loss_cont.continuousAt.comp ((hz p hp).1.comp
    (continuousAt_const.prodMk_nhds continuousAt_id))).continuousWithinAt,
    fun p hp => congrArg loss (hz p hp).2⟩


lemma cost_le {z : BandPoint} {p : Witness E} {ε : ℝ}
    (h : P.cost A X j (z,p) ≤ ε) :
    let q := centre A z
    let y := P.first X j ((z.1.1,p.1),0,q)
    (‖A.frame.P y-p.2 • A.dir‖ ≤ ε ∧
      ‖P.last ((z.1.1,p.1),0,y)-q‖ ≤ ε) ∧ z.1.2^2-z.1.1*p.1.2.1 ≤ ε :=
  max_le_iff.mp h |>.imp_left max_le_iff.mp

lemma cost_zero {z : BandPoint} {p : Witness E} (h : P.cost A X j (z,p) ≤ 0) :
    let q := centre A z
    let y := P.first X j ((z.1.1,p.1),0,q)
    (A.frame.P y = p.2 • A.dir ∧ P.last ((z.1.1,p.1),0,y) = q) ∧
      z.1.2^2 ≤ z.1.1*p.1.2.1 := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := cost_le h
  exact ⟨⟨sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h₁ (norm_nonneg _))),
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h₂ (norm_nonneg _)))⟩,sub_nonpos.mp h₃⟩

end Pack
end System
end STLC3
