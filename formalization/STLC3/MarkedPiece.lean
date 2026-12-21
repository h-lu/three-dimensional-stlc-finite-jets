/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Pack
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

abbrev Pieces (E : Type) := E × ℝ × E × E
abbrev Point (E : Type) := ((ℝ × Pieces E) × ℝ × State)

def pieces (P : Pack E) : Set (Pieces E) :=
  P.box ×ˢ Icc (0:ℝ) 1 ×ˢ P.box ×ˢ P.box

lemma pieces_compact (P : Pack E) : IsCompact P.pieces :=
  P.compact.prod (isCompact_Icc.prod (P.compact.prod P.compact))

lemma pieces_tame (P : Pack E) : Rel (· ∈ P.pieces) := by
  have y := Func.snd (E := E) (F := ℝ × E × E)
  have u := Func.fst.comp y
  have z := Func.snd.comp y
  exact (P.tame.comp Func.fst).and ((((Func.const 0).le u).and (u.le (Func.const 1))).and
    ((P.tame.comp (Func.fst.comp z)).and (P.tame.comp (Func.snd.comp z))))

def duration (z : Point E) := z.1.1*z.1.2.2.1 + z.2.1

def beginAt (P : Pack E) (z : Point E) := P.eval ((z.1.1,z.1.2.1),z.2.2)

def mark (P : Pack E) (X : System m) (j : Label m) (z : Point E) :=
  X.evolve (corner_cube j) (duration z) (P.beginAt z)

def first (P : Pack E) (X : System m) (j : Label m) (z : Point E) :=
  P.eval ((z.1.1,z.1.2.2.2.1),P.mark X j z)

def last (P : Pack E) (z : Point E) :=
  P.eval ((z.1.1,z.1.2.2.2.2),z.2.2)

variable {p : Pieces E}

lemma begin_analytic (hp : p ∈ P.pieces) : AnalyticAt ℝ P.beginAt ((0,p),0) := by
  let z : Point E := ((0,p),0)
  have a := analytic_fst z
  exact (P.analytic _ hp.1).comp_of_eq
    ((((analytic_fst _).comp a).prod ((analytic_fst _).comp ((analytic_snd _).comp a))).prod
      ((analytic_snd _).comp (analytic_snd z))) rfl

lemma mark_analytic (hp : p ∈ P.pieces) :
    AnalyticAt ℝ (P.mark X j) ((0,p),0) := by
  let z : Point E := ((0,p),0)
  have a := analytic_fst z
  have b := (analytic_snd _).comp ((analytic_snd _).comp a)
  have hd : AnalyticAt ℝ (duration (E := E)) z :=
    (((analytic_fst _).comp a).fun_mul ((analytic_fst _).comp b)).fun_add
      ((analytic_fst _).comp (analytic_snd z))
  exact X.evolve_comp_analytic _ hd (begin_analytic hp) (by simp [duration]) (P.zero hp.1)

lemma mark_zero (hp : p ∈ P.pieces) : P.mark X j ((0,p),0) = 0 := by
  change X.evolve _ (0*p.2.1+0) (P.eval ((0,p.1),0)) = 0
  rw [zero_mul,add_zero,P.zero hp.1,X.evolve_zero]

lemma first_analytic (hp : p ∈ P.pieces) : AnalyticAt ℝ (P.first X j) ((0,p),0) := by
  let z : Point E := ((0,p),0)
  have a := analytic_fst z
  have b := (analytic_snd _).comp ((analytic_snd _).comp ((analytic_snd _).comp a))
  have h := ((analytic_fst _).comp a).prod ((analytic_fst _).comp b)
  exact (P.analytic _ hp.2.2.1).comp_of_eq (h.prod (mark_analytic (X := X) (j := j) hp))
    (Prod.ext rfl (mark_zero hp))

lemma last_analytic (hp : p ∈ P.pieces) : AnalyticAt ℝ P.last ((0,p),0) := by
  let z : Point E := ((0,p),0)
  have a := analytic_fst z
  have b := (analytic_snd _).comp ((analytic_snd _).comp ((analytic_snd _).comp a))
  have h := ((analytic_fst _).comp a).prod ((analytic_snd _).comp b)
  exact (P.analytic _ hp.2.2.2).comp_of_eq (h.prod ((analytic_snd _).comp (analytic_snd z))) rfl

lemma first_base (hp : p ∈ P.pieces) :
    ∀ᶠ z : ℝ × State in 𝓝 0, P.first X j ((0,p),z) = X.evolve (corner_cube j) z.1 z.2 := by
  filter_upwards [continuousAt_snd.tendsto.eventually (P.base _ hp.1),
    (X.evolve_tendsto (corner_cube j)).eventually (P.base _ hp.2.2.1)] with z h₁ h₂
  simp only [first,mark,duration,beginAt,zero_mul,zero_add,h₁]
  exact h₂

lemma last_base (hp : p ∈ P.pieces) : ∀ᶠ z : ℝ × State in 𝓝 0, P.last ((0,p),z) = z.2 :=
  (continuousAt_snd (p := (0:ℝ × State))).tendsto.eventually (P.base _ hp.2.2.2)

end Pack
end System
end STLC3
