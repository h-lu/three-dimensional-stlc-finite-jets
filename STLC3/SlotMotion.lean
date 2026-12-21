/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BridgeModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Times
variable {m n : ℕ} {i : Fin n → Label m} {X : System m} {j j' x y z : Fin n}
    {t u v : Times n} {a b c : State} {s r : ℝ}

lemma isolated (i : Fin n → Label m) (X : System m) (j : Fin n) :
    ∀ᶠ z in 𝓝 (0:ℝ × State),
      endpoint i X z.2 (z.1 • unit j) = X.evolve (corner_cube (i j)) z.1 z.2 := by
  let g := fun z : ℝ × State => (z.1 • unit j,z.2)
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by
    have hc : Continuous g := by unfold g; fun_prop
    simpa [g] using! hc.tendsto 0
  have hs := (cut_analytic i X j).continuousAt.tendsto
  rw [cut_zero] at hs
  filter_upwards [ht.eventually (split_at i X j),(hs.comp ht).eventually (flow_id i X),
    (continuousAt_snd (p := (0:ℝ × State))).tendsto.eventually (flow_id i X)]
    with z he hc h₀
  have hd : Divided j (z.1 • unit j) (z.1 • unit j) :=
    ⟨fun k hk => by simp [unit_apply,hk.ne'],fun k hk => by simp [unit_apply,hk.ne]⟩
  simp only [flow,Function.comp_apply,g,hd.left] at he hc
  rw [hc] at he
  rw [he,cutState,headState,hd.right,h₀]
  simp [unit_apply]

lemma concatenate (i : Fin n → Label m) (X : System m) (y : Fin n) :
    ∀ᶠ p in 𝓝 (0 : Times n × ℝ × Times n × State),
      Divided y p.1 p.2.2.1 →
      endpoint i X (X.evolve (corner_cube (i y)) p.2.1
        (endpoint i X p.2.2.2 p.1)) p.2.2.1 =
        endpoint i X p.2.2.2 (p.1 + p.2.1 • unit y + p.2.2.1) := by
  let E := Times n × ℝ × Times n × State
  let l := 𝓝 (0:E)
  have hu : Tendsto (fun p => p.1) l (𝓝 (0:Times n)) := continuousAt_fst
  have hs : Tendsto (fun p => p.2.1) l (𝓝 (0:ℝ)) := continuousAt_fst.comp continuousAt_snd
  have hv : Tendsto (fun p => p.2.2.1) l (𝓝 (0:Times n)) :=
    continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)
  have ha : Tendsto (fun p => p.2.2.2) l (𝓝 (0:State)) :=
    continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)
  have hw := hs.smul_const (unit y)
  rw [zero_smul] at hw
  have hh := hu.add hw
  rw [zero_add] at hh
  filter_upwards [(hs.prodMk_nhds ((flow_limit i X).comp
      (hu.prodMk_nhds ha))).eventually (isolated i X y),
    (hu.prodMk_nhds (hw.prodMk_nhds ha)).eventually (divided_flow i X y),
    (hh.prodMk_nhds (hv.prodMk_nhds ha)).eventually (divided_flow i X y)]
    with p he h₁ h₂ hd
  simp only [Function.comp_apply,flow] at he h₁ h₂
  rw [← he,h₁ ⟨hd.1,fun k hk => by simp [unit_apply,hk.ne]⟩]
  exact h₂ ⟨fun k hk => by simp [hd.1 _ hk,unit_apply,hk.ne'],hd.2⟩

end Times

end STLC3
