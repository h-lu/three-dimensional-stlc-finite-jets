/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadiusCoordinates

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

namespace Radius

variable {K : Base l}

open RayHeight

variable {f u : α × ℝ → ℝ}

/-- A preparation on an entire tail of each parameter fibre, with no
assumption of a common radius of convergence across fibres. -/
def Prepared (K : Base l) (f : α × ℝ → ℝ) (d : ℕ) (q : ℚ) :=
  ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P)
    (p : α → P) (F : P × (ℝ × ℝ) → ℝ) (a b : α → ℝ), K.Tuple p ∧ K.known a ∧ K.known b ∧ Func F ∧
    ∀ᶠ x in l, 0 < a x ∧ AnalyticAt ℝ F (p x,0) ∧ F (p x,0) ≠ 0 ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), f (x,r) = a x * r ^ (q:ℝ) * F (p x,b x * root d r,0)

theorem prepare (hf : (field K).known f) :
    (∀ᶠ z in near l, f z = 0) ∨ ∃ d : ℕ, 0 < d ∧ ∃ q, Prepared K f d q := by
  let := proper K
  rcases (fixed_scale K).cases_factor hf with h₀|⟨q,m,u,hm,⟨i,hu⟩,⟨y,hy,ht⟩,he⟩
  · exact Or.inl h₀
  obtain ⟨a,ha,ha',he'⟩ := weight hm
  obtain ⟨b,hb,hb'⟩ := chart i
  obtain ⟨hz,P,_,_,_,z,c,F,hz',hl,hF,hU⟩ := hu
  obtain ⟨p,hp,hp',hh⟩ := tuple hz' hl
  have hne : F (c,0) ≠ 0 := by
    have hv : Tendsto u (near l) (𝓝 (F (c,0))) :=
      (hF.continuousAt.tendsto.comp (hl.prodMk_nhds hz)).congr' (EventuallyEq.symm hU)
    exact (tendsto_nhds_unique hv ht).trans_ne hy
  obtain ⟨G,hG,heq⟩ := analytic_germ hF
  have hg := hF.congr heq
  have hn := heq.self_of_nhds.symm.trans_ne hne
  have hlim := hp'.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ × ℝ)))
  refine Or.inr ⟨i.d,i.hd,q,P,inferInstance,inferInstance,inferInstance,
    p,G,a,b,hp,ha,hb,hG,?_⟩
  have hr : ∀ᶠ z in near l, f z =
      a z.1 * z.2 ^ (q:ℝ) * G (p z.1,b z.1 * root i.d z.2,0) := by
    filter_upwards [he,he',hh,hU,hb',(hl.prodMk_nhds hz).eventually heq] with w hw hw' hw'' hu' hb'' heq'
    change u w = F (z w,i.chart w) at hu'
    change F (z w,i.chart w) = G (z w,i.chart w) at heq'
    rw [hw,hw',hu',heq',hw'',hb'']
  filter_upwards [ha',hlim.eventually hg.eventually_analyticAt,
    hlim.eventually (hg.continuousAt.eventually_ne hn),
    eventually_curry_iff.mp hr] with x hx hy hz hw
  exact ⟨hx,hy,hz,hw⟩

end Radius
end Tame
end STLC3
