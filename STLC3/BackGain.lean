/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BackDuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}


def forth (p : ℝ × Space) := X.evolve hv p.1 (D.I p.2)

lemma forth_an : AnalyticAt ℝ (D.forth hv) 0 :=
  X.evolve_comp_analytic hv (analytic_fst _) (D.inv.regular.comp_of_eq (analytic_snd _) rfl)
    rfl D.inv.zero

lemma forth_gain (a : ℝ) :
    ∀ᶠ p in 𝓝 (0:ℝ × Space × Space), p.2.1.1 = p.2.2.1 → p.2.1.2.1 = p.2.2.2.1 →
      p.2.2.2.2 < p.2.1.2.2 →
      0 < F.gain a (D.forth hv (p.1,p.2.2)) (D.forth hv (p.1,p.2.1)) := by
  obtain ⟨J,hJ,hJ₀,he⟩ := factor_state (D.forth_an hv)
  let V := fun p => J p (0,0,1)
  have h₁ : (fun w => D.forth hv (0,w)) =ᶠ[𝓝 (0:Space)] D.I :=
    (D.inv.tends.eventually X.evolve_zero_time).mono fun _ h => h hv
  have hv' : AnalyticAt ℝ V 0 := analytic_eval hJ analyticAt_const
  have h₀ : V 0 = F.point 0 1 := by
    rw [show V 0 = J 0 (0,0,1) from rfl,hJ₀,h₁.fderiv_eq,D.inv.differential.fderiv,← D.up]
    exact D.L.symm_apply_apply _
  have ht := hv'.continuousAt.tendsto
  rw [h₀] at ht
  have hp := ((tendsto_const_nhds (x := a)).mul
    (((F.P.continuous.tendsto _).comp ht).norm)).eventually_lt
    ((F.Z.continuous.tendsto _).comp ht) (by simp)
  filter_upwards [he,hp] with p hp hh ht ha hz
  refine displacement (p := V p) ?_ (sub_pos.mpr hz) hh
  have hs : p.2.1-p.2.2 = (p.2.1.2.2-p.2.2.2.2) • ((0,0,1):Space) := by
    ext <;> simp [ht,ha]
  rw [hp,hs,map_smul]

lemma Outer.back_return (ha : Outer k C A H) :
    ∀ᶠ p in stageNear, D.forth hv (p.2,D.back hv A H p) = D.target A H p.1 := by
  have ht := ha.back_state D
  filter_upwards [ht.eventually (X.evolve_inverse hv),
    ((X.evolve_tendsto hv).comp ht).eventually D.inv.reverse] with p he hh
  simp only [Function.comp_apply,neg_neg] at he hh
  simp only [Function.uncurry] at hh
  simp only [forth,back,ride,hh,he]

def below (Z : ℝ → ℝ) (w : Space) :=
  (w.1,w.2.1,Singular.height Z (max w.2.1 0))

lemma below_limit (hz : FiniteGerm Z) : Tendsto (below Z) (𝓝 0) (𝓝 0) := by
  have h₀ : ContinuousWithinAt (Singular.height Z) (Ioi 0) 0 := by
    rw [ContinuousWithinAt,height_zero]
    exact hz.height_limit
  have ht : Tendsto (fun w : Space => max w.2.1 0) (𝓝 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun _ => le_max_right _ _⟩
    have hf : Continuous (fun w : Space => max w.2.1 0) := by fun_prop
    simpa using! hf.tendsto 0
  refine continuousAt_fst.tendsto.prodMk_nhds
    ((continuousAt_fst.tendsto.comp continuousAt_snd.tendsto).prodMk_nhds ?_)
  simpa using! (continuousWithinAt_Ioi_iff_Ici.mp h₀).tendsto.comp ht

lemma Outer.back_gain (ha : Outer k C A H) (hz : FiniteGerm Z) (a : ℝ) :
    ∀ᶠ p in stageNear, let w := D.back hv A H p
      0 ≤ w.2.1 → Singular.height Z w.2.1 < w.2.2 →
        0 < F.gain a (D.forth hv (p.2,below Z w)) (D.target A H p.1) := by
  have ht := ha.back_limit D hv
  have ht' := stage_length.prodMk_nhds (ht.prodMk_nhds ((below_limit hz).comp ht))
  filter_upwards [ht'.eventually (D.forth_gain hv a),ha.back_return D hv] with p hh he w hx hz
  dsimp only [w] at hx hz ⊢
  rw [← he]
  exact hh rfl rfl (by simpa only [Function.comp_apply,below,max_eq_left hx] using! hz)

end Channel
end MonotoneChart
end STLC3
