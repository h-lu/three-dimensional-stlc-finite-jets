/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame Tame.Radius RayHeight
variable {m : ℕ} {X : System m} {f g : ℝ → State}
  {d : ℕ} {s r t C K : ℝ} {i j : Label m}

lemma Supply.arc (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hC : 0 < C) (he : ∀ᶠ s in 𝓝[>] (0:ℝ), f s ∈ X.reachable (C*s)) :
    ∃ D : Supply X, ∀ t, D.sets t = f '' Icc 0 t := by
  let S := fun t => f '' Icc 0 t
  have hi : Initial S := by
    filter_upwards [Motion.short_icc hf.eventually_analyticAt,self_mem_nhdsWithin] with t ht hp
    exact ⟨isCompact_Icc.image_of_continuousOn
      (fun _ h => (ht _ h).continuousAt.continuousWithinAt),
      ⟨0,left_mem_Icc.mpr (le_of_lt hp),hz⟩⟩
  have hS : X.Sources S := by
    refine ⟨?_,C,hC,?_⟩
    · obtain ⟨g,hg,he⟩ := analytic_germ hf
      have u := Func.fst (E := ℝ × State) (F := ℝ)
      have a := Func.snd (E := ℝ × State) (F := ℝ)
      have h := (((Func.const 0).le a).and (a.le (Func.fst.comp u))).and
        ((hg.comp a).eq (Func.snd.comp u))
      refine ⟨_,h.ex,?_⟩
      filter_upwards [Motion.short_icc he] with t ht x
      apply exists_congr
      intro v
      exact and_congr_right fun h => by rw [ht v h]
    filter_upwards [Motion.short_ioc he,self_mem_nhdsWithin] with t ht hp x hx
    obtain ⟨v,hv,rfl⟩ := hx
    rcases hv.1.eq_or_lt with hh|hh
    · rw [← hh,hz]
      exact X.zero_reachable (mul_nonneg hC.le (le_of_lt hp))
    exact X.reachable_mono (mul_le_mul_of_nonneg_left hv.2 hC.le) (ht _ ⟨hh,hv.2⟩)
  exact ⟨⟨S,hS,hi⟩,fun _ => rfl⟩

lemma Supply.lift (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hd : 0 < d)
    (hC : 0 < C) (he : ∀ᶠ s in 𝓝[>] (0:ℝ), g (s^d) = f s ∧ f s ∈ X.reachable (C*s)) :
    ∃ D : Supply X, D.Contains g := by
  obtain ⟨D,hD⟩ := Supply.arc hf hz hC (he.mono fun _ h => h.2)
  refine ⟨D,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply small_powers hd
  filter_upwards [he,Ioo_mem_nhdsGT (show 0 < t from ht)] with s hs hp
  rw [hD]
  exact ⟨s,Ioo_subset_Icc_self hp,hs.1.symm⟩

end System

namespace Motion

open Average Tame Tame.Radius RayHeight
variable {ι : Type} [Fintype ι] {m : ℕ} {v : ι → Input m}
  {a : Coeff ι} {w : Signal m} {X : System m}
  {f : ℝ → State} {p : PathSpace} {d : ℕ} {s r t C K : ℝ}

variable {c : ι → ℝ → ℝ}

theorem Weighted.supply (H : Weighted X v f c) (hv : ∀ i, InCube (v i)) :
    ∃ D : X.Supply, D.Contains f := by
  obtain ⟨d,C,q,hd,hC,hq,hz,he⟩ := H.realize hv
  exact System.Supply.lift hq hz hd hC he

end Motion
end STLC3
