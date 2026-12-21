/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GenericSection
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

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}

def unit (L : Axis) (V : Field) : Field := fun p => (L (V p))⁻¹ • V p

lemma unit_analytic (hv : AnalyticAt ℝ V 0) (h : L (V 0) ≠ 0) :
    AnalyticAt ℝ (unit L V) 0 :=
  (((L.analyticAt _).comp hv).inv h).smul hv

lemma unit_hit (hv : AnalyticAt ℝ V 0) (h : L (V 0) ≠ 0) :
    ∀ᶠ q in 𝓝 0, L (unit L V q) = 1 := by
  filter_upwards [((L.analyticAt _).comp hv).continuousAt.eventually_ne h] with q hq
  simp [unit] at hq ⊢
  exact inv_mul_cancel₀ hq

/-- Signed transverse displacement is the time coordinate. The two inverse
identities hold on joint neighborhoods including arbitrary initial states. -/
structure Transit (X : System m) (L : Axis) (i : Label m) where
  moves : X.speed L i ≠ 0
  time : State × ℝ → ℝ
  analytic : AnalyticAt ℝ time 0
  zero : time 0 = 0
  hit : ∀ᶠ z in 𝓝 (0 : State × ℝ),
    L (X.evolve (corner_cube i) (time z) z.1) - L z.1 = z.2
  recover : ∀ᶠ z in 𝓝 (0 : State × ℝ),
    time (z.1,L (X.evolve (corner_cube i) z.2 z.1) - L z.1) = z.2

theorem transit_exists (h : X.speed L i ≠ 0) : Nonempty (Transit X L i) := by
  obtain ⟨G⟩ := orbit_exists h
  let d := fun z : State × ℝ => L (X.evolve (corner_cube i) (G.time z.2) z.1) - L z.1
  have hd : AnalyticAt ℝ d 0 :=
    ((L.analyticAt _).comp (X.evolve_comp_analytic _ (G.analytic.comp (f := Prod.snd) (analytic_snd (0:State × ℝ)))
      (analytic_fst _) G.zero rfl)).fun_sub ((L.analyticAt _).comp (analytic_fst _))
  have hd₀ : ∀ᶠ t in 𝓝 (0:ℝ), d (0,t) = t := by
    simpa [d] using G.hit
  obtain ⟨g,hg,hg₀,hr,hl⟩ := implicit_id hd hd₀
  have hc : AnalyticAt ℝ G.time (g 0) := by rw [hg₀]; exact G.analytic
  refine ⟨h,G.time ∘ g,hc.comp hg,by simp [hg₀,G.zero],hr,?_⟩
  have hne : deriv G.time 0 ≠ 0 := ne_of_apply_ne (fun x => x*L (X.vertex i (G.q 0)))
    (by simp only [zero_mul]; exact G.unit_speed.self_of_nhds.trans_ne one_ne_zero)
  obtain ⟨v,hv,hv₀,hi,_⟩ := scalar_inverse G.analytic hne
  rw [G.zero] at hv hv₀ hi
  have ht : Tendsto (fun z : State × ℝ => (z.1,v z.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds
      ((show Tendsto v (𝓝 0) (𝓝 0) by simpa [hv₀] using hv.continuousAt.tendsto).comp
        continuousAt_snd.tendsto)
  filter_upwards [ht.eventually hl, (continuousAt_snd (p := (0 : State × ℝ))).tendsto.eventually hi]
    with z hz he
  simp only [d,he] at hz
  simp only [Function.comp_apply,hz,he]

namespace Transit
variable (D : Transit X L i)

def flow (z : State × ℝ) := X.evolve (corner_cube i) (D.time z) z.1

@[simp] lemma origin : D.flow 0 = 0 := by simp [flow,D.zero]

lemma analytic_flow : AnalyticAt ℝ D.flow 0 :=
  X.evolve_comp_analytic _ D.analytic (analytic_fst _) D.zero rfl

lemma tends : Tendsto D.flow (𝓝 0) (𝓝 0) := by
  simpa using D.analytic_flow.continuousAt.tendsto

lemma time_limit : Tendsto D.time (𝓝 0) (𝓝 0) := by
  simpa [D.zero] using D.analytic.continuousAt.tendsto

lemma time_zero : ∀ᶠ q in 𝓝 0, D.time (q,0) = 0 := by
  have ht : Tendsto (fun q : State => (q,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually D.recover,X.evolve_zero_time] with q hq he
  simpa [he] using hq

lemma flow_zero : ∀ᶠ q in 𝓝 0, D.flow (q,0) = q := by
  filter_upwards [D.time_zero,X.evolve_zero_time] with q hq he
  simp [flow,hq,he]

lemma shift : ∀ᶠ z in 𝓝 (0 : State × ℝ), L (D.flow z) = L z.1 + z.2 := by
  filter_upwards [D.hit] with z hz
  exact (sub_eq_iff_eq_add'.mp hz)

end Transit

end Cut
end System
end STLC3
