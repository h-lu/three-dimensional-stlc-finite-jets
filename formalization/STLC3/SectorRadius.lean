/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TangentMagnitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

variable {S : Set State}

namespace Fan
variable (H : Fan F X) {j₀ : Bool} {M : Set (FastLabel F X)}

open Scale Tame.Preparation
variable {Q : ℝ → State} {d : Bool}


lemma cross (d : Bool) : det (H.dir d).W (H.dir (!d)).W ≠ 0 := by
  cases d
  · exact H.apart
  · exact (det_swap _ _).trans_ne (neg_ne_zero.mpr H.apart)

lemma cover (hs : ∀ᶠ s in tiny,
    |(H.dir (!d)).line (Q s)| < |(H.dir d).line (Q s)|) :
    mag tiny (F.P ∘ Q) ≲ₐ Scale.along tiny ((H.dir d).line ∘ Q) := by
  let U := H.dir d
  let V := H.dir (!d)
  have he : Scale.along tiny (V.line ∘ Q) ≲ₐ Scale.along tiny (U.line ∘ Q) := by
    apply weak
    rw [← along_abs,← along_abs,along_le]
    exact hs.mono fun _ h => h.le
  have ha : 1 ≲ₐ Scale.along tiny (fun _ => det U.W V.W) := by
    simpa only [mag_real,Dominated.abs_right] using
      mag_unit (tendsto_const_nhds (x := det U.W V.W)) (H.cross d)
  refine cancel_vector ha one_ne_zero ?_
  rw [mul_one]
  rw [show (fun s => det U.W V.W • (F.P ∘ Q) s) =
      (fun s => (U.line ∘ Q) s • V.W - (V.line ∘ Q) s • U.W) from
        funext fun s => Transport.det_rebuild _ _ _]
  apply mag_difference
  · rw [mag_smul]
    exact (Dominated.abs_left.mpr (same _)).mul_bound (mag_const _)
  · rw [mag_smul]
    exact (Dominated.abs_left.mpr he).mul_bound (mag_const _)

lemma time_lower (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0))
    (hp : mag tiny Q ≲ₐ Scale.along tiny ((H.dir d).line ∘ Q)) (a : FastLabel F X) :
    mag tiny Q ≲ₐ Scale.along tiny (H.x d a ∘ Q) := by
  let h := H.box d a
  have he := Scale.tangent h.D.Y.time.differentiableAt h.D.Y.base.1 ht
  have hh : Scale.along tiny ((H.dir d).line ∘ Q) =
      Scale.along tiny (fun s => fderiv ℝ h.D.Y.T 0 (Q s)) *
      scalar tiny ((H.dir d).line (X.vertex a 0)) := by
    rw [← along_const,← along_mul,Scale.along_eq]
    exact Eventually.of_forall fun s => by
      rw [h.longitudinal,div_mul_cancel₀ _ ((H.dir d).line_ne a)]
      rfl
  rw [hh] at hp
  have hh' := hp.trans ((same _).mul_bound (scalar_size _ _))
  exact hh'.trans (he.trans hh').close.2

end Fan
end FastSector
end STLC3
