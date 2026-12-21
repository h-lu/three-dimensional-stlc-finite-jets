/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionDerivative
public import STLC3.PositionActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Average Tame Tame.Radius RayHeight
variable {ι : Type} [Fintype ι] {m : ℕ} {v : ι → Input m}
  {a : Coeff ι} {w : Signal m} {X : System m}
  {f : ℝ → State} {p : PathSpace} {d : ℕ} {s r t C K : ℝ}

lemma ext_eq (p : PathSpace) (t : UnitTime) : extPath p t.val = p t := by
  simp [extPath,projIcc_of_mem _ t.property]

/-- A parametrized path with prescribed continuous nonnegative time
densities reaches its last point under a measurable cube control. -/
lemma follow (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0:Coeff ι × PathSpace), Nonnegative z.1 →
      extPath z.2 0 = 0 → (∀ s ∈ Ioo (0:ℝ) 1,
        HasDerivAt (extPath z.2) (rhs v X z.1 z.2 s) s) →
      z.2 finish ∈ X.reachable (budget z.1) := by
  have h₀ : Tendsto (fun z : Coeff ι × PathSpace => (z.1,(0:State))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  have h₁ : Tendsto (fun z : Coeff ι × PathSpace => (driver hv z.1,z.2)) (𝓝 0) (𝓝 0) := by
    have ht := (driver_analytic hv).continuousAt.tendsto
    rw [map_zero] at ht
    exact (ht.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  have h₂ : Tendsto (@Prod.snd (Coeff ι) PathSpace) (𝓝 0) (𝓝 0) := continuousAt_snd.tendsto
  filter_upwards [h₀.eventually (actual hv X),h₁.eventually X.response.recover,
    h₂.eventually X.response.subst,h₂.eventually (closedBall_mem_nhds 0 X.region.rpos)]
      with z ha hr hs hb hn hz hd
  rw [dist_zero_right] at hb
  have hc := continuous_rhs v z.1 (X := X) (q := z.2) hb
  have he : path hv X (z.1,0) = z.2 := by
    apply hr 0
    ext t : 1
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      (extPath_cont z.2).continuousOn (f' := rhs v X z.1 z.2)
      (fun s h => hd s ⟨h.1,h.2.trans_le t.property.2⟩) (hc.intervalIntegrable _ _)
    rw [ext_eq,hz,sub_zero] at hi
    simp only [ContinuousMap.sub_apply,driver_eval,hs]
    change z.2 t - (∫ r in (0:ℝ)..t.val, rhs v X z.1 z.2 r) = 0
    rw [hi,sub_self]
  obtain ⟨w,q,hq,_,_,hf⟩ := ha hn
  exact ⟨_,duration_nonneg hn,duration_le _,w.val,q,w.admissible _,hq,
    hf.symm.trans (congrArg (fun p : PathSpace => p finish) he)⟩

end Motion
end STLC3
