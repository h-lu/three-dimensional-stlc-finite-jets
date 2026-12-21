/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ShortGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation STLC3.System System.Cut Motion Motion.Profile

variable {n : ℕ} {X : System n} {M : Pattern} {x y e : State}
    {K B τ C η ε σ c b w ρ s t r m : ℝ} {f a k : ℝ → ℝ}

variable {R R' : Move} {Z : Axis} {μ δ δ' : ℝ} {ι : Type} {V : Ultrafilter ι} {D : Duo X}
    {J : ι → Space → State} {W : ι → Row} {scale height d : ι → ℝ}
    {Q : ι → ℝ → State}

variable {F : Frame} {α : ℝ} {q : ℝ → State} {p : ℝ → ℝ}

/-- The plotted states all belong to the selected arc. Their
parameters tend uniformly to zero from the right, and their prices
have a common bound in terms of the lower mass scale. -/
def Along (V : Ultrafilter ι) (Q : ι → ℝ → State) (d : ι → ℝ)
    (q : ℝ → State) (p : ℝ → ℝ) :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ U ∈ 𝓝[>] (0:ℝ), ∀ᶠ i in V, ∀ s : ℝ, |s| < δ →
    ∃ a ∈ U, q a = Q i s ∧ p a ≤ C*d i

lemma choose_tolerance (A : ℝ) : ∃ η : ℝ, 0 < η ∧ η*A ≤ 1/2 := by
  have ht : Tendsto (fun η => η*A) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const A)
  exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (ht.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists

theorem Short.conflict (h : Short V R (F.point 0 1) Q d)
    (hu : Along V Q d q p) (ha : 0 ≤ α) :
    ¬ ArcFlow.Protected F α q p (R.many 3) := by
  rintro ⟨r,hr,hb⟩
  obtain ⟨C,δ,hC,hδ,hs⟩ := hu
  obtain ⟨ε,hε,hε'⟩ := choose_tolerance (F.penaltyNorm α)
  rw [mul_comm] at hε'
  obtain ⟨τ,hτ,hτ',c,hc,hc'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hr)).and (h ε δ hε hδ))).exists
  obtain ⟨θ,hθ,hθ'⟩ := choose_tolerance (2*(C/c)+(ε+‖F.point 0 1‖))
  obtain ⟨U,hU,U',hU',hh⟩ := mem_prod_iff.mp (hb θ hθ)
  obtain ⟨i,hi,hi',s,t,hs',ht',h₀⟩ := ((hs U hU).and ((hs U' hU').and hc')).exists
  obtain ⟨a,ha',he,h₁⟩ := hi s hs'
  obtain ⟨b,hb',he',h₂⟩ := hi' t ht'
  rw [← he,← he'] at h₀
  obtain ⟨z,hz,hg⟩ := h₀.gain ha hε' hc hC.le hθ.le hθ' h₁ h₂
  exact hg.not_gt (hh (a := (a,b)) ⟨ha',hb'⟩ τ ⟨le_of_lt hτ,hτ'⟩ z hz)

end Comparison
end STLC3
