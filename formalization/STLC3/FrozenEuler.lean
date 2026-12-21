/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Mathlib.Analysis.Calculus.Deriv.Inv
public import STLC3.SingularLaw
public import STLC3.UniformEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Singular
variable {f g d e u v w : ℝ → ℝ} {b C : ℝ}


lemma tiny_bound (h : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 b)) : along tiny f ≲ₐ 1 := by
  have ht : ∀ᶠ s in tiny, |f s| ≤ |b|+1 :=
    ((h.abs.eventually (gt_mem_nhds (lt_add_one |b|))).filter_mono tiny_le).mono fun _ hs => hs.le
  exact (via (show |along tiny f| ≤ scalar tiny (|b|+1) by rw [← along_abs]; exact along_le.mpr ht)).trans
    (scalar_size _ _)

lemma finite_of_tiny (hf : one.known f) (hb : along tiny f ≲ₐ 1) : FiniteGerm f := by
  obtain ⟨n,hn⟩ := dominated_iff.mp (show along tiny f ≲ₐ along tiny (fun _ => 1) from hb)
  simp only [abs_one,mul_one] at hn
  have hp := one.transfer_lt tiny_le (one.abs hf) (one.const ((n:ℝ)+1))
    (hn.mono fun s hs => hs.trans_lt (lt_add_one _))
  exact FiniteGerm.of_bound hf (hp.mono fun _ hs => hs.le)

/-- The logarithmic Euler rate has a finite limit even if the
selected scalar has a pole. The zero germ uses total division. -/
lemma logarithmic (hf : one.known f) :
    ∃ b : ℝ, Tendsto (fun s => radial f s / f s) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  rcases finite_cases hf with hz|hn
  · exact ⟨0,tendsto_const_nhds.congr' (hz.mono fun _ h => by simp only [h,div_zero])⟩
  rcases one.dichotomy (one.abs hf) (one.const 1) with hb|hb
  · obtain ⟨b,_,he⟩ := (FiniteGerm.of_bound hf hb).log_derivative hn
    exact ⟨b,he⟩
  have hg : FiniteGerm (fun s => (f s)⁻¹) := by
    apply FiniteGerm.of_bound (one.inv hf) (C := 1)
    filter_upwards [hb] with s hs
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ hs.le
  obtain ⟨b,_,he⟩ := hg.log_derivative (hn.mono fun _ hs => inv_ne_zero hs)
  refine ⟨-b,he.neg.congr' ?_⟩
  filter_upwards [regular.scalar hf,hn] with s hs hn'
  have hd : HasDerivAt (fun y => (f y)⁻¹) (-deriv f s / (f s)^2) s :=
    hs.differentiableAt.hasDerivAt.inv hn'
  simp only [radial,smul_eq_mul,hd.deriv]
  field_simp

lemma euler (hf : one.known f) : along tiny (radial f) ≲ₐ along tiny f := by
  obtain ⟨b,hb⟩ := logarithmic hf
  have he := (tiny_bound hb).bounded (along tiny f)
  have eq : along tiny (fun s => radial f s / f s) * along tiny f = along tiny (radial f) := by
    apply along_eq.mpr
    rcases finite_cases hf with hz|hn
    · filter_upwards [(localize hz).filter_mono tiny_le] with s hs
      have hh : f =ᶠ[𝓝 s] fun _ => 0 := hs
      change radial f s / f s * f s = radial f s
      rw [hh.eq_of_nhds,mul_zero,radial,hh.deriv_eq,deriv_const,smul_zero]
    exact (hn.filter_mono tiny_le).mono fun _ hs => div_mul_cancel₀ _ hs
  rwa [eq] at he

lemma euler_small (hf : one.known f) (hb : along tiny f ≲ₐ 1) :
    along tiny (radial f) ≪ₐ 1 :=
  infinitesimal.mpr ((finite_of_tiny hf hb).euler.2.mono_left tiny_le)

/-- Frozen factors, possibly unbounded, are retained on both sides.
The weight w is the multiplier converting the Euler derivative into
the logarithmic derivative of the common price. -/
lemma frozen (hf : one.known f) (hw : along tiny w ≲ₐ 1)
    (hv : ∀ᶠ s in tiny, v s = d s*f s)
    (hu : ∀ᶠ s in tiny, u s = d s*(w s*radial f s)) : along tiny u ≲ₐ along tiny v := by
  rw [along_eq.mpr hv,along_eq.mpr hu]
  exact (hw.unit_mul (euler hf)).mul_left (along tiny d)

end Transport
end STLC3
