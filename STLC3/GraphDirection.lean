/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GraphSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {r x y t d a σ : ℝ} {j} {l : Fin n}

open STLC3.Crossing Tame
variable {p q p' q' : State → ℝ}

variable {f} {g : ℝ → ℝ}

open Radius
lemma graph_regular (hg : Func g) : ∀ᶠ r in 𝓝[>] (0:ℝ), AnalyticAt ℝ g r :=
  regular.scalar (hg one regular.point).scalar

lemma regular_near (hp : Level F p) (hg : Func g) :
    ∀ᶠ x in 𝓝 (0:State), 0 < p x → AnalyticAt ℝ g (p x) := by
  have ht := hp.analytic.continuousAt.tendsto
  rw [hp.zero] at ht
  exact ht.eventually (eventually_nhdsWithin_iff.mp (graph_regular hg))

lemma graph_radial {P Q : ℝ → ℝ} (ha : AnalyticAt ℝ P 0) (h₀ : P 0 = 0)
    (hg : Func g) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < P t ∧ Q t = g (P t)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < radial P t ∧ radial Q t = radial P t * deriv g (P t) := by
  obtain ⟨n,hn,hu⟩ := radial_ratio ha h₀ (h.mono fun _ h => h.1)
  have ht : Tendsto P (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [h₀] using ha.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)),h.mono fun _ h => h.1⟩
  filter_upwards [ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    ht.eventually (graph_regular hg),hu.eventually_const_lt (show 0 < (n:ℝ) by positivity),
    right_open h] with t ha hg hp he
  have hh : Q =ᶠ[𝓝 t] g ∘ P := he.mono fun _ h => h.2
  have hd := hg.differentiableAt.hasDerivAt.scomp t ha.differentiableAt.hasDerivAt
  refine ⟨(div_pos_iff_of_pos_right he.self_of_nhds.1).mp hp,?_⟩
  rw [radial,hh.deriv_eq,hd.deriv,radial,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_assoc]

lemma plane_radial {P Q : ℝ → ℝ} (hp : AnalyticAt ℝ P 0) (hq : AnalyticAt ℝ Q 0) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      radial (plane P Q) s = plane (radial P) (radial Q) s := by
  filter_upwards [hp.eventually_analyticAt,hq.eventually_analyticAt] with s h₁ h₂
  have hd := (h₁.differentiableAt.hasDerivAt.smul_const (basis 0)).fun_add
    (h₂.differentiableAt.hasDerivAt.smul_const (basis 1))
  unfold radial plane
  dsimp only
  rw [hd.deriv,smul_add,smul_smul,smul_smul,smul_eq_mul,smul_eq_mul]

lemma graph_sign {Q : ℝ → State} {l : Label m}
    (hp : Level F p) (hq : Level F q) (hg : Func g)
    (ha : AnalyticAt ℝ Q 0) (hz : Q 0 = 0)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), OnGraph p q g (Q t))
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < σ * projected (plane p q) Q (X.vertex l) t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Crosses X l p q g σ (Q t) := by
  have ht := ha.continuousAt.tendsto
  rw [hz] at ht
  have h₁ := hp.analytic.comp_of_eq ha hz
  have h₂ := hq.analytic.comp_of_eq ha hz
  have h₃ := graph_radial (Q := q ∘ Q) h₁ (by simp [hz,hp.zero]) hg he
  filter_upwards [hs,h₃,(plane_radial h₁ h₂).filter_mono nhdsWithin_le_nhds,
    (ht.eventually (hp.analytic.eventually_analyticAt.and hq.analytic.eventually_analyticAt)).filter_mono
      nhdsWithin_le_nhds] with t hs h' hr h _
  change 0 < σ * det (radial (plane (p ∘ Q) (q ∘ Q)) t)
    (fderiv ℝ (plane p q) (Q t) (X.vertex l (Q t))) at hs
  rw [hr,plane_deriv h.1 h.2,det,plane_fst,plane_snd,plane_snd,plane_fst,h'.2,mul_assoc,
    ← mul_sub,mul_left_comm] at hs
  exact pos_of_mul_pos_right hs h'.1.le

end Hierarchy.Family
end STLC3
