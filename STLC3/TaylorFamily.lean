/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TaylorTerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
variable {f g : ℝ → ℝ} {k n : ℕ} {a c : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tail (F : ℝ × E → ℝ) (p : ℝ × E) := dslope (fun s => F (s,p.2)) 0 p.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma tail_mul (F : ℝ × E → ℝ) (x : ℝ) (y : E) :
    x * tail F (x,y) = F (x,y) - F (0,y) := split (fun s => F (s,y)) _

variable {F : ℝ × E → ℝ}

lemma tail_analytic (h : AnalyticAt ℝ F 0) : AnalyticAt ℝ (tail F) 0 := by
  have ht : AnalyticAt ℝ Prod.swap (0 : E × ℝ) := (analytic_snd _).prod (analytic_fst _)
  have hu : AnalyticAt ℝ Prod.swap (0 : ℝ × E) := (analytic_snd _).prod (analytic_fst _)
  obtain ⟨q,hq,he,hd⟩ := Division.taylor (h.comp_of_eq ht rfl)
  apply (hq.comp_of_eq hu rfl).congr
  filter_upwards [hu.continuousAt.eventually he, (continuousAt_snd.eventually hd)] with p hp hg
  rcases p with ⟨x,y⟩
  by_cases hx : x = 0
  · subst x
    change q (y,0) = dslope (fun s => F (s,y)) 0 0
    rw [dslope_same]
    exact hg.1.symm
  apply mul_left_cancel₀ hx
  rw [tail_mul]
  exact hp.symm

def row (F : ℝ × E → ℝ) (k : ℕ) (y : E) := term (fun s => F (s,y)) k

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma row_succ (F : ℝ × E → ℝ) (k : ℕ) : row F (k+1) = row (tail F) k := rfl

lemma row_analytic (h : AnalyticAt ℝ F 0) (k : ℕ) : AnalyticAt ℝ (row F k) 0 := by
  induction k generalizing F with
  | zero => exact h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  | succ k ih => exact ih (tail_analytic h)

def cell (G : ℝ × ℝ → ℝ) (k l : ℕ) := term (row G k) l

lemma cell_succ (G : ℝ × ℝ → ℝ) (k l : ℕ) : cell G (k+1) l = cell (tail G) k l := rfl

lemma row_zero {G : ℝ × ℝ → ℝ} (h : ∀ᶠ y in 𝓝 0, row G k y = 0) (l : ℕ) :
    cell G k l = 0 := (term_congr (g := fun _ => 0) h l).trans (leading_term (Leading.zero _))

lemma cell_axis {G : ℝ × ℝ → ℝ} (h : Leading k (fun x => G (x,0)) a) :
    cell G k 0 = a := leading_term (k := k) (f := fun x => G (x,0)) h

end Taylor

end STLC3
