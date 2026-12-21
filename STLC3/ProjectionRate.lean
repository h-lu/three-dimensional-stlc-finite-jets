/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProjectError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
variable {F : Frame} {n : Axis} {L : Projector} {H : EndPlane}
    {x y : Plane} {u v : State} {s b : ℝ}

def area (F : Frame) (L : Projector) := jac (L.comp F.horizontal)

lemma restrict_zero (F : Frame) (L : Projector) :
    restrict F F.Z L = L.comp F.horizontal := by
  ext x
  simp [restrict,section_apply]

/-- The rate restriction uses only the frame and the derivative at zero.
It is uniform over all selected words, prices and their radial orders. -/
def Rate (F : Frame) (L : Projector) (b : ℝ) : Prop :=
  area F L ≠ 0 ∧ ∀ N : Axis, ‖N-F.Z‖ ≤ (‖F.P‖+1)*b →
    ∀ J : Projector, ‖J-L‖ ≤ b →
      |jac (restrict F N J) - area F L| ≤ |area F L| / 4 ∧
      overhead F N J * (5*b) ≤ |area F L| / 4

theorem rate (h : area F L ≠ 0) : ∀ᶠ b in 𝓝 (0:ℝ), Rate F L b := by
  let z : (Axis × Projector) × ℝ := ((F.Z,L),0)
  have h₀ : 0 < |area F L| / 4 := by positivity
  have hj : ∀ᶠ p in 𝓝 z, |jac (restrict F p.1.1 p.1.2) - area F L| < |area F L| / 4 := by
    apply (((jac_cont.comp ((restrict_cont F).comp continuous_fst)).sub continuous_const).abs.continuousAt).eventually_lt_const
    change |jac (restrict F F.Z L) - area F L| < _
    rw [restrict_zero,← area,sub_self,abs_zero]
    exact h₀
  have hm : ∀ᶠ p in 𝓝 z, overhead F p.1.1 p.1.2 * (5*p.2) < |area F L| / 4 := by
    apply (((overhead_cont F).comp continuous_fst).mul
      (continuous_const.mul continuous_snd)).continuousAt.eventually_lt_const
    change overhead F F.Z L * (5*0) < _
    rwa [mul_zero,mul_zero]
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (hj.and hm)
  have ht : Tendsto (fun b : ℝ => (‖F.P‖+1)*b) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id (α := ℝ) (x := 𝓝 (0:ℝ))).const_mul (‖F.P‖+1)
  filter_upwards [ht.eventually_lt_const hr,ball_mem_nhds (0:ℝ) hr] with b hb hb'
  refine ⟨h,fun N hn J hJ => ?_⟩
  have hm' : ((N,J),b) ∈ ball z r := by
    change dist ((N,J),b) ((F.Z,L),0) < r
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_eq_norm N,dist_eq_norm J]
    exact ⟨⟨hn.trans_lt hb,hJ.trans_lt ((le_abs_self b).trans_lt (by
      simpa [mem_ball,Real.dist_eq] using hb'))⟩,hb'⟩
  exact ⟨(hh hm').1.le,(hh hm').2.le⟩

theorem rates {ι : Type*} [Finite ι] (L : ι → Projector) (h : ∀ i, area F (L i) ≠ 0) :
    ∀ᶠ b in 𝓝 (0:ℝ), ∀ i, Rate F (L i) b :=
  eventually_all.mpr fun i => rate (h i)

end Turn
end STLC3
