/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SupplyArc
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

namespace Supply
variable (D : Supply X) {v : Input m} {x y : State}

lemma small_pair {P : ℝ × State → Prop} (hp : ∀ᶠ z in 𝓝 (0:ℝ × State), P z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 t, ∀ x ∈ D.sets t, P (s,x) := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp hp
  filter_upwards [D.small (eventually_mem_set.mpr (ball_mem_nhds (0:State) hδ)),
    Ioo_mem_nhdsGT hδ] with t ht h s hs x hx
  apply he
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact max_lt (hs.2.trans_lt h.2) (by simpa [mem_ball] using ht x hx)

def extended (hv : InCube v) :=
  Front.image D.sets (fun z : ℝ × ℝ => z.2 ∈ Icc 0 z.1) (Function.uncurry (X.evolve hv))

lemma extended_tame (hv : InCube v) : Fibres (D.extended hv) := by
  obtain ⟨C,hC,he⟩ := (D.sources.front 0 0).budget
  apply Front.tame_image D.sources.tame
    (((Func.const 0).le Func.snd).and (Func.snd.le Func.fst)) (X.evolve_analytic hv)
    (B := 1+C) (by positivity)
  filter_upwards [he,self_mem_nhdsWithin] with t he ht z hz hx
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hx.1,add_mul,one_mul]
  exact max_le (hx.2.trans (le_add_of_nonneg_right (mul_nonneg hC.le (le_of_lt ht))))
    ((he _ hz).1.trans (le_add_of_nonneg_left (le_of_lt ht)))

lemma extended_sources (hv : InCube v) : X.Sources (D.extended hv) := by
  obtain ⟨C,hC,he⟩ := D.sources.actual
  obtain ⟨δ,hδ,hp⟩ := X.evolve_path X.region
  have h : 0 < C+1 := by positivity
  refine ⟨D.extended_tame hv,_,h,?_⟩
  filter_upwards [he,D.small (eventually_mem_set.mpr (closedBall_mem_nhds 0 hδ)),
    Ioo_mem_nhdsGT hδ,Ioo_mem_nhdsGT (div_pos X.region.horizon_pos h)] with t ht hh h₁ h₂ y hy
  obtain ⟨⟨s,x⟩,hx,hs,rfl⟩ := hy
  change s ∈ Icc 0 t at hs
  obtain ⟨q,hq,hq',hr⟩ := hp (a := x) hv (by simpa [mem_closedBall] using hh _ hx)
  have hu : s ∈ Icc 0 δ := ⟨hs.1,hs.2.trans h₁.2.le⟩
  have hl : C*t+s ≤ (C+1)*t := by linarith [hs.2]
  have hw := hl.trans_lt (show (C+1)*t < X.region.horizon by
    rw [mul_comm]; exact (lt_div_iff₀ h).mp h₂.2)
  change X.evolve hv s x ∈ _
  rw [hr _ hu]
  exact X.reachable_mono hl (follow X.region hs.1 hw (ht hx)
    ((Signal.constant v hv).admissible _) (hq.restrict hu)
    (fun _ h => hq' _ (Icc_subset_Icc_right hu.2 h)))

lemma extended_initial (hv : InCube v) : Initial (D.extended hv) := by
  filter_upwards [D.initial,D.small_pair (X.evolve_analytic hv).eventually_analyticAt,
    self_mem_nhdsWithin] with t ht ha hp
  have he : D.extended hv t =
      (Function.uncurry (X.evolve hv)) '' (Icc 0 t ×ˢ D.sets t) := by
    ext y
    apply exists_congr
    intro z
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
  rw [he]
  exact ⟨(isCompact_Icc.prod ht.1).image_of_continuousOn
    (fun z h => (ha _ h.1 _ h.2).continuousAt.continuousWithinAt),
    ⟨(0,0),⟨left_mem_Icc.mpr (le_of_lt hp),ht.2⟩,X.evolve_zero hv⟩⟩

def append (hv : InCube v) : Supply X where
  sets := D.extended hv
  sources := D.extended_sources hv
  initial := D.extended_initial hv

lemma add (hv : InCube v) (hx : x ∈ D.sets t) (hs : s ∈ Icc 0 t) :
    X.evolve hv s x ∈ (D.append hv).sets t := ⟨(s,x),hx,hs,rfl⟩

end Supply
end System
end STLC3
