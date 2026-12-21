/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialSuffix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

lemma exit_factor (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) :
    ∃ G : (ℝ × Space) × (ℝ × Space) → Space →L[ℝ] State, AnalyticAt ℝ G 0 ∧
      G 0 = fderiv ℝ C.write 0 ∧
      ∀ᶠ p in 𝓝 (0 : (ℝ × Space) × (ℝ × Space)), p.1.1 = p.2.1 →
        f.exitMap C j p.1 - f.exitMap C j p.2 = G p (p.1.2 - p.2.2) := by
  obtain ⟨D,hD,h₀,he⟩ := Average.factor (f.exitMap_an C j)
  let A := ContinuousLinearMap.inr ℝ ℝ Space
  let G := fun p => (D p).comp A
  let M := (ContinuousLinearMap.compL ℝ Space (ℝ × Space) State).flip A
  have hm := (M.analyticAt _).comp hD
  refine ⟨G,hm,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    rw [show G 0 v = D 0 (0,v) from rfl,h₀,f.exitMap_derivative]
  filter_upwards [he] with p hp hq
  have hh : p.1 - p.2 = (0,p.1.2-p.2.2) := Prod.ext (sub_eq_zero.mpr hq) rfl
  rw [hp,hh]
  rfl

lemma exit_unit (h : (f.spot C j 0).Basic) (hL : 0 < L) :
    ∃ G : ℝ × Space → State, AnalyticAt ℝ G 0 ∧
      (∀ v, G (0,v) = fderiv ℝ C.write 0 v) ∧ (∀ s, G (s,0) = 0) ∧
      ∀ᶠ p in Tame.Preparation.box tiny Space, f.exitMap C j
        (p.1, (f.spot C j 0).q p.1 + p.1^L • p.2) = f.stop p.1 + p.1^L • G p := by
  obtain ⟨D,hD,h₀,he⟩ := f.exit_factor C j
  let q := (f.spot C j 0).q
  let a := fun p : ℝ × Space =>
    ((p.1,q p.1+p.1^L • p.2),(p.1,q p.1))
  have ha : AnalyticAt ℝ a 0 := by
    have hq := h.state.comp_of_eq (analytic_fst (0:ℝ × Space)) rfl
    exact ((analytic_fst _).prod (hq.fun_add
      (((analytic_fst _).fun_pow _).smul (analytic_snd _)))).prod ((analytic_fst _).prod hq)
  have hz (v : Space) : a (0,v) = 0 := by
    simp only [a,q,zero_pow hL.ne',zero_smul,add_zero,h.origin]; rfl
  let G := fun p : ℝ × Space => D (a p) p.2
  refine ⟨G,analytic_eval (hD.comp_of_eq ha (hz _)) (analytic_snd _),fun v => by
    simp [G,hz,h₀],fun s => by simp [G],?_⟩
  have ht := ha.continuousAt.tendsto
  rw [show a 0 = 0 from hz _] at ht
  filter_upwards [(ht.mono_left Coupled.Tube.box_zero).eventually he,
    tendsto_fst.eventually (f.exitMap_eq C j)] with p hp hs
  have hh := hp rfl
  simp only [a,add_sub_cancel_left,map_smul] at hh
  rw [← hs,add_comm (f.exitMap _ _ _)]
  exact sub_eq_iff_eq_add.mp hh

end Hierarchy.Family

end STLC3
