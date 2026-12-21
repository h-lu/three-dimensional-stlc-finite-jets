/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CutRestart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open STLC3.System
variable {m : ℕ} {X : System m} {F : Frame} {a c t δ : ℝ} {B : X.Region}
    {b : ℝ≥0} {M N : System.Move} {n k : ℕ} {S U : Set (State × ℝ)}
    {x y : State} {p : Plane} {s r : State × ℝ} {w u v : Plan m}
    {D : PriceData X} {J : PriceData X.opposite}

variable {γ : ℝ → Plane} {C η ε l α q : ℝ} {j : Label m}

lemma RegularCut.ray {e : Plane} (h : e ≠ 0) : RegularCut (fun r : ℝ => r • e) := by
  refine ⟨analyticAt_id.fun_smul analyticAt_const,zero_smul _ _,?_⟩
  simpa only [((hasDerivAt_id' (0:ℝ)).smul_const e).deriv,one_smul] using h

namespace System

variable {i : Label m} {L : Axis}

lemma paths_one (X : System m) (i : Label m) (ht : q ∈ Icc 0 t) :
    X.evolve (corner_cube i) q 0 ∈ X.paths 1 t :=
  ⟨[(i,fun _ => q)],le_rfl,by simp [Word.Positive,ht.1],by simpa using ht.2,rfl⟩

lemma Orbit.out_paths (G : X.Orbit L i) (h : 0 < X.speed L i) (ht : 0 < t) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), G.q p ∈ X.paths 1 t := by
  have hu := G.analytic.continuousAt.tendsto
  rw [G.zero] at hu
  filter_upwards [G.time_leading.pos (inv_pos.mpr h),
    (hu.eventually_le_const ht).filter_mono nhdsWithin_le_nhds] with p hp he
  exact X.paths_one i ⟨hp.le,he⟩

lemma Orbit.in_paths (G : X.Orbit L i) (h : X.speed L i < 0) (ht : 0 < t) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), G.q p ∈ X.opposite.paths 1 t := by
  have hu := G.analytic.continuousAt.tendsto.neg
  rw [G.zero,neg_zero] at hu
  have hv := hu.prodMk_nhds (tendsto_const_nhds (x := (0:State)))
  filter_upwards [G.time_leading.neg.pos (neg_pos.mpr (inv_lt_zero.mpr h)),
    (hu.eventually_le_const ht).filter_mono nhdsWithin_le_nhds,
    (hv.eventually (X.opposite_evolve (corner_cube i))).filter_mono nhdsWithin_le_nhds]
    with p hp he hh
  have hh' : X.opposite.evolve (corner_cube i) (-G.time p) 0 = G.q p := by
    simpa only [neg_neg,Orbit.q] using hh
  rw [← hh']
  exact X.opposite.paths_one i ⟨hp.le,he⟩

namespace Cut

lemma regular_axis (G : X.Orbit (T F a) i) : RegularCut (fun r => F.P (G.q r)) := by
  refine ⟨(F.P.analyticAt _).comp G.q_analytic,by simp,?_⟩
  have hd := (G.leading.map F.P).deriv.value
  simp only [Nat.cast_zero,zero_add,one_smul] at hd
  rw [hd]
  intro he
  have hh : T F a ((X.speed (T F a) i)⁻¹ • X.vertex i 0) = 0 :=
    move_x (b := 0) (by rw [zero_smul]; exact he)
  rw [map_smul,smul_eq_mul,show T F a (X.vertex i 0) = X.speed (T F a) i from rfl,
    inv_mul_cancel₀ G.moves] at hh
  exact one_ne_zero hh

theorem shared_cut (h : ¬Distinct X (T F a)) (ht : 0 < t) :
    ∃ (γ : ℝ → Plane) (η : ℝ), RegularCut γ ∧ 0 < η ∧
      ∀ q ∈ Icc 0 η, ∃ x ∈ X.paths 1 t, x ∈ X.opposite.paths 1 t ∧ F.P x = γ q := by
  unfold Distinct at h
  push Not at h
  obtain ⟨i,j,hi,hj,G,J,hg⟩ := h
  have he : ∀ᶠ p in 𝓝[>] (0:ℝ), G.q p ∈ X.paths 1 t ∧ G.q p ∈ X.opposite.paths 1 t := by
    filter_upwards [G.out_paths hi ht,J.in_paths hj ht,hg.filter_mono nhdsWithin_le_nhds]
      with p hp hq he
    exact ⟨hp,he.symm ▸ hq⟩
  have hs (Y : System m) : (0:State) ∈ Y.paths 1 t :=
    ⟨[],Nat.zero_le _,by simp [Word.Positive],ht.le,rfl⟩
  have hz : G.q 0 ∈ X.paths 1 t ∧ G.q 0 ∈ X.opposite.paths 1 t := by
    rw [G.q_zero]; exact ⟨hs _,hs _⟩
  obtain ⟨η,hη,hh⟩ := (eventually_mem_nhdsWithin.and (ray_local he hz)).exists
  exact ⟨_,η,regular_axis G,hη,fun q hq => ⟨_,(hh q hq).1,(hh q hq).2,rfl⟩⟩

end Cut
end System

end STLC3
