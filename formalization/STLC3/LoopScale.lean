/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SplitLoop
import Mathlib.Tactic.Abel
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

variable {M : Move} {k : ℕ} {V W : State} {Q : ℝ → State}

lemma sections {E : Type*} [TopologicalSpace E] [Zero E]
    {P : ℝ × E → Prop} (h : ∀ᶠ p in 𝓝 0, P p) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝 0, P (s,v) := by
  have ht : Tendsto (fun s : ℝ => (s,(0:E))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually h.eventually_nhds] with s hs
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hs

abbrev Params := ℝ × ℝ
abbrev LoopDomain := ℝ × State × Params

/-- G is the displacement relative to the perturbed initial point,
in units of the leading displacement of the first segment. -/
structure Normalized (M : Move) (Q : ℝ → State) (k : ℕ) (V W : State)
    (G : LoopDomain → State) : Prop where
  analytic : AnalyticAt ℝ G 0
  shape : ∀ᶠ y : Params in 𝓝 0, G (0,0,y) = y.1 • V + y.2 • W
  zero : ∀ᶠ s in 𝓝[>] (0:ℝ), G (s,0,0) = 0
  move : ∀ t : ℝ, 0 < t → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ p : State × Params in 𝓝 0,
    M.upto (t,Q s+s^k • p.1,Q s+s^k • p.1+s^k • G (s,p))

namespace SplitLoop
variable (D : A.SplitLoop M f)

def scale (k : ℕ) (p : LoopDomain) := root k (1+p.2.2.1)

lemma scale_analytic (k : ℕ) : AnalyticAt ℝ (scale k) 0 := by
  have ha : AnalyticAt ℝ (fun p : LoopDomain => 1+p.2.2.1) 0 :=
    analyticAt_const.fun_add ((analytic_fst _).comp ((analytic_snd _).comp (analytic_snd _)))
  exact (real_power_analytic (show (0:ℝ) < 1+(0:LoopDomain).2.2.1 by norm_num)
    (k:ℝ)⁻¹).comp (f := fun p : LoopDomain => 1+p.2.2.1) ha

lemma formula (hk : 0 < k) (hle : k ≤ D.d) (h : Leading k D.delta V) :
    ∃ G : LoopDomain → State, AnalyticAt ℝ G 0 ∧
      (∀ᶠ y : Params in 𝓝 0, G (0,0,y) = y.1 • V + y.2 • (D.B.column + D.C.column)) ∧
      ∀ᶠ p : LoopDomain in 𝓝 0,
        let x := D.Q p.1+p.1^k • p.2.1
        let b := p.1^k*p.2.2.2
        D.C (p.1,b,D.B (p.1*scale k p,b,x)) = x+p.1^k • G p := by
  obtain ⟨hb,hc⟩ := D.heads hk hle h
  obtain ⟨_,hq⟩ := D.base
  obtain ⟨_,u,hu,_,he⟩ := hq.lower hle
  have ht := analytic_fst (0 : LoopDomain)
  have hx : AnalyticAt ℝ (fun p : LoopDomain => u p.1 + p.2.1) 0 :=
    (hu.comp (f := Prod.fst) ht).fun_add ((analytic_fst _).comp (analytic_snd _))
  have ha : AnalyticAt ℝ (fun p : LoopDomain => p.2.2.2) 0 :=
    (analytic_snd _).comp ((analytic_snd _).comp (analytic_snd _))
  obtain ⟨Y,hY,h₁⟩ := D.left.rescale hk hb ht rfl (scale_analytic k) ha hx
  obtain ⟨Z,hZ,h₂⟩ := D.right.rescale hk hc ht rfl (analyticAt_const (v := (1:ℝ))) ha hY
  let i := fun y : Params => ((0:ℝ),(0:State),y)
  have hi : Tendsto i (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  refine ⟨_,hZ.fun_sub hx,?_,?_⟩
  · filter_upwards [hi.eventually h₁,hi.eventually h₂,
      (continuousAt_const.add (continuousAt_fst (p := (0:Params)))).eventually
        (lt_mem_nhds (show (0:ℝ) < 1+(0:Params).1 by norm_num))] with y h₁ h₂ hp
    change Z (i y) - (u 0 + 0) = _
    rw [h₂.2 rfl,h₁.2 rfl,scale,root_pow hk (show 0 ≤ 1+(i y).2.2.1 from le_of_lt hp)]
    simp only [i,one_pow,one_smul,add_smul,smul_add]
    abel
  filter_upwards [h₁,h₂,ht.continuousAt.tendsto.eventually he] with p h₁ h₂ he
  dsimp only
  have hh := h₂.1
  simp only [mul_one] at hh
  rw [he,← smul_add,h₁.1,hh,smul_sub,add_sub_cancel]


theorem normalize (hk : 0 < k) (hle : k ≤ D.d) (h : Leading k D.delta V) :
    ∃ G, Normalized M D.Q k V (D.B.column + D.C.column) G := by
  obtain ⟨G,hg,hy,he⟩ := D.formula hk hle h
  have hs := sections he
  have hz (s : ℝ) : scale k (s,0,0) = 1 := by simp [scale,root]
  refine ⟨G,hg,hy,?_,?_⟩
  · filter_upwards [hs,D.closed,self_mem_nhdsWithin] with s hs hc hp
    have h₀ := hs.self_of_nhds
    change D.C (s,s^k*0,D.B (s*scale k (s,0,0),s^k*0,D.Q s+s^k • (0:State))) =
      D.Q s+s^k • (0:State)+s^k • G (s,0,0) at h₀
    rw [hz,mul_zero,mul_one,smul_zero,add_zero,hc] at h₀
    exact (smul_eq_zero.mp (left_eq_add.mp h₀)).resolve_left (pow_pos hp k).ne'
  intro t ht
  filter_upwards [hs,D.vary t ht] with s hs hv
  let g := fun p : State × Params =>
    (s*scale k (s,p),s^k*p.2.2,D.Q s+s^k • p.1)
  have hg₀ : g 0 = (s,0,D.Q s) := by simp [g,show scale k (s,0) = 1 from hz s]
  have hg : ContinuousAt g 0 := by
    have hh : ContinuousAt (fun p : State × Params => scale k (s,p)) 0 :=
      (show ContinuousAt (root k) (1+(0:State × Params).2.1) from
        Real.continuousAt_rpow_const _ _ (.inl (by simp))).comp
          (f := fun p : State × Params => 1+p.2.1) (by fun_prop)
    exact (continuousAt_const.mul hh).prodMk_nhds
      ((continuousAt_const.mul (by fun_prop)).prodMk_nhds
        (continuousAt_const.add (by fun_prop)))
  have hg' := hg.tendsto
  rw [hg₀] at hg'
  filter_upwards [hs,hg'.eventually hv] with p hp hm
  rw [← hp]
  exact hm

end SplitLoop

end Study
end System
end STLC3
