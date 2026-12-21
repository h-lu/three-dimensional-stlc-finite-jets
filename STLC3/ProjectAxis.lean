/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SelectionChart
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
variable {A E H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace A] [CompleteSpace E] [SecondCountableTopology A]
    {s : Set A} {ι : Type*} [Finite ι] {a : A} {x : A → H} {v : H}
    {U : Set (Data A H)} {f : ι → Data A H → ℝ} {R : E × ℝ → H}
    {σ : ι → SignType} {K : H → E} {Y : H → ℝ}

theorem Selects.axis (h : Selects A E) (ha : GraphPoint s x a)
    (hf : ∀ i, Axis (f i) a (x a) v)
    (hU : U ∈ 𝓝 ((a,x a),(0:ℝ)))
    (hw : ∀ p ∈ s, ∃ᶠ z in fibre p (x p), ∀ i, SignType.sign (f i z) = σ i)
    (hr : ∀ z, AnalyticAt ℝ R z) (hk : Continuous K) (hy : Continuous Y)
    (hy₀ : Y (x a) = 0) (hr' : ∀ t, R (K (x a),t) = x a + t • v)
    (hid : ∀ z, R (K z,Y z) = z) :
    Selection s (fun z => ∀ i, SignType.sign (f i z) = σ i) U := by
  let b : Data A E := ((a,K (x a)),0)
  obtain ⟨g,δ,hd,hg,hc⟩ := prepare_chart hf hU hr hr'
  obtain ⟨u,hu,hu',he⟩ := ha.ultra hw
  let G := fun z : Data A H => ((z.1.1,K z.1.2),z.2)
  let w := u.map G
  have hs : (w : Filter _) ≤ fibres s (K ∘ x) := by
    rw [Ultrafilter.coe_map]
    exact (fibres_map s x hk).mono_left hu
  have ht : Tendsto G u (𝓝 b) :=
    (show ContinuousAt G ((a,x a),0) by unfold G; fun_prop).tendsto.mono_left hu'
  have hb : (w : Filter _) ≤ 𝓝 b := by rw [Ultrafilter.coe_map]; exact ht
  have hc' : Chart g σ b R U (fun z => ∀ i, SignType.sign (f i z) = σ i) δ :=
    fun z hz y hy' => ⟨(hc z hz y hy').1, fun hp hσ i =>
      ((hc z hz y hy').2 hp i).trans (hσ i)⟩
  apply h.project hs hb hd hg hc' hr
  have hy' : Tendsto (fun z : Data A H => Y z.1.2) u (𝓝 0) := by
    rw [← hy₀]
    exact (show ContinuousAt (fun z : Data A H => Y z.1.2) ((a,x a),0) by
      fun_prop).tendsto.mono_left hu'
  rw [Ultrafilter.coe_map,eventually_map]
  filter_upwards [he,ht.eventually (ball_mem_nhds _ hd),
    hy'.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hd) hd),
    (fibres_pos s x).filter_mono hu] with z hz hz' hY hp
  refine ⟨Y z.1.2,hY,fun i => ?_⟩
  have hrz : rebuild R (G z) (Y z.1.2) = z := by simp [rebuild,G,hid]
  exact ((hc (G z) hz' _ (Ioo_subset_Icc_self hY)).2 hp i).symm.trans (by rw [hrz]; exact hz i)

end Param
end STLC3
