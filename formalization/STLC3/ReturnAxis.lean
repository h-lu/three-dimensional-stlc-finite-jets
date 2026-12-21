/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpreadError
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

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

def twoPaths (X : System m) (t : ℝ) := X.paths 2 t ∪ X.opposite.paths 2 t

lemma two_mem (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x+y ≤ t) :
    X.evolve (corner_cube i) y (X.evolve (corner_cube j) x 0) ∈ X.paths 2 t := by
  refine ⟨[(j,fun _ => x),(i,fun _ => y)],by simp,by simp [Word.Positive,hx,hy],by simpa using ht,rfl⟩

lemma two_signed (X : System m) (i j : Label m) (ht : 0 < t) :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), (0 < z.1 ∧ 0 < z.2 ∨ z.1 < 0 ∧ z.2 < 0) →
      X.evolve (corner_cube i) z.2 (X.evolve (corner_cube j) z.1 0) ∈ twoPaths X t := by
  have hu : Tendsto (fun z : ℝ × ℝ => (-z.1,(0:State))) (𝓝 0) (𝓝 0) :=
    (show Tendsto (fun z : ℝ × ℝ => -z.1) (𝓝 0) (𝓝 0) by simpa using (continuousAt_fst (p := (0:ℝ × ℝ))).tendsto.neg).prodMk_nhds tendsto_const_nhds
  have hv : Tendsto (fun z : ℝ × ℝ => (-z.2,X.evolve (corner_cube j) z.1 0)) (𝓝 0) (𝓝 0) :=
    (show Tendsto (fun z : ℝ × ℝ => -z.2) (𝓝 0) (𝓝 0) by simpa using (continuousAt_snd (p := (0:ℝ × ℝ))).tendsto.neg).prodMk_nhds
      ((X.evolve_tendsto (corner_cube j)).comp (show Tendsto
        (fun z : ℝ × ℝ => (z.1,(0:State))) (𝓝 0) (𝓝 0) from
          continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds))
  have hh : Tendsto (fun z : ℝ × ℝ => |z.1|+|z.2|) (𝓝 0) (𝓝 0) := by
    simpa using! (show ContinuousAt (fun z : ℝ × ℝ => |z.1|+|z.2|) 0 by fun_prop).tendsto
  filter_upwards [hu.eventually (X.opposite_evolve (corner_cube j)),
    hv.eventually (X.opposite_evolve (corner_cube i)),hh.eventually_le_const ht] with z he hg hb hj
  rcases hj with h|h
  · exact .inl (two_mem h.1.le h.2.le ((add_le_add (le_abs_self _) (le_abs_self _)).trans hb))
  simp only [neg_neg] at he hg
  right
  rw [← hg,← he]
  exact two_mem (neg_nonneg.mpr h.1.le) (neg_nonneg.mpr h.2.le)
    ((add_le_add (neg_le_abs _) (neg_le_abs _)).trans hb)

namespace Transit
variable (D : Transit X L i) (W : Transit X L j)

lemma negative :
    ∀ᶠ z in 𝓝 (0 : State × ℝ), z.2 * X.speed L i < 0 → D.time z < 0 := by
  obtain ⟨c,ha,hc,he⟩ := D.time_factor
  have h := (ha.continuousAt.mul continuousAt_const).eventually_const_lt
    (show 0 < c 0 * X.speed L i by rw [hc,inv_mul_cancel₀ D.moves]; exact one_pos)
  filter_upwards [he,h] with z hz hp hz₁
  rw [hz]
  change 0 < c z * X.speed L i at hp
  have hh := mul_neg_of_neg_of_pos hz₁ hp
  rw [mul_mul_mul_comm] at hh
  exact neg_of_mul_neg_left hh (mul_self_nonneg _)

def Opposed (X : System m) (L : Axis) (i j : Label m) :=
  X.speed L i < 0 ∧ 0 < X.speed L j ∨ 0 < X.speed L i ∧ X.speed L j < 0

lemma two_reach (ho : Opposed X L i j) (ht : 0 < t) :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), 0 < z.1 → z.2 < z.1 →
      D.flow (D.castBack W z.1,z.2) ∈ twoPaths X t := by
  let v := fun z : ℝ × ℝ => (W.orbit.q z.1,z.2-z.1)
  let w := fun z : ℝ × ℝ => ((0:State),z.1)
  have hf : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  have hs : Tendsto (@Prod.snd ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_snd.tendsto
  have hv : Tendsto v (𝓝 0) (𝓝 0) :=
    (W.orbit.q_tendsto.comp hf).prodMk_nhds (by simpa [v] using hs.sub hf)
  have hw : Tendsto w (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds hf
  have hh := (W.time_limit.comp hw).prodMk_nhds (D.time_limit.comp hv)
  filter_upwards [hh.eventually (two_signed X i j ht),hv.eventually D.positive,hv.eventually D.negative,
    hw.eventually W.positive,hw.eventually W.negative,
    ((W.orbit.q_tendsto.comp hf).prodMk_nhds hs).eventually D.along_from,
    hf.eventually W.orbit.hit] with z hh hp hn hp' hn' he hq h₁ h₂
  change L (W.orbit.q z.1) = z.1 at hq
  change D.flow (D.castBack W z.1,z.2) = D.flow (W.orbit.q z.1,z.2-L (W.orbit.q z.1)) at he
  rw [he,hq]
  apply hh
  rcases ho with h|h
  · exact .inl ⟨hp' (mul_pos h₁ h.2),hp (mul_pos_of_neg_of_neg (sub_neg.mpr h₂) h.1)⟩
  exact .inr ⟨hn' (mul_neg_of_pos_of_neg h₁ h.2),hn (mul_neg_of_neg_of_pos (sub_neg.mpr h₂) h.1)⟩

end Transit

end Cut
end System
end STLC3
