/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProbeCompare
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

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


lemma expand {G : ℝ × ℝ → ℝ} (h : AnalyticAt ℝ G 0) :
    ∃ J : ℝ × ℝ → ℝ, AnalyticAt ℝ J 0 ∧ ∀ᶠ z in 𝓝 (0:ℝ × ℝ),
      G z = G (z.1,0) + z.2 * deriv (fun t => G (z.1,t)) 0 + z.2^2 * J z := by
  obtain ⟨H,hH,he,hd⟩ := Division.taylor h
  obtain ⟨J,hJ,he',_⟩ := Division.taylor hH
  refine ⟨J,hJ,?_⟩
  filter_upwards [he,he',(continuousAt_fst (p := (0:ℝ × ℝ))).tendsto.eventually hd] with z hz hj hd
  rw [hd.1,sub_eq_iff_eq_add.mp hz,sub_eq_iff_eq_add.mp hj]
  simp only [smul_eq_mul]
  ring

lemma probe_algebra {k : ℕ} {E R B S J d : ℝ} (hr : 0 < r)
    (he : E = R + r^(k+2)*d + (r^(k+2))^2*J)
    (hd : 2*d = r*(R*S+B))
    (hh : -(2*r)^(3*k+7) < r*r^(k+2)*E)
    (hj : 2*(J + 2^(3*k+7))*r ≤ 1) :
    0 < R*(2+r^(k+3)*S) + r^(k+3)*(B+r^k) := by
  have hp : 0 < E + 2^(3*k+7)*(r^(k+2))^2 := by
    apply pos_of_mul_pos_right _ (mul_pos hr (pow_pos hr (k+2))).le
    rw [mul_add,show r*r^(k+2)*(2^(3*k+7)*(r^(k+2))^2) = (2*r)^(3*k+7) by
      rw [mul_pow]
      ring]
    linarith only [hh]
  rw [he] at hp
  have hb := mul_le_mul_of_nonneg_left hj (pow_pos hr (2*k+3)).le
  have hc := congrArg (fun x => r^(k+2)*x) hd
  ring_nf at hb hc hp ⊢
  linarith only [hp,hb,hc]

variable {M : Move} {l : ℝ → ℝ}

namespace Probe
variable (D : Probe F a f V W g)

include D in
lemma bound (hm : Realizes M (T F a) 0 g) (ho : Ordered F a f l M)
    (k : ℕ) (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), f r - l r < r^(3*k+7)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < residue F a f V r * (2+r^(k+3)*sensitivity F a f V r) +
        r^(k+3)*(residue F a f W r+r^k) := by
  obtain ⟨J,hJ,he⟩ := expand D.effect_analytic
  let u := fun s => (s,D.rad s^(k+2))
  have ht : Tendsto D.rad (𝓝[>] 0) (𝓝 0) := by
    simpa using D.rad_analytic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu : Tendsto u (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).prodMk_nhds (by simpa using ht.pow (k+2))
  have hj : Tendsto (fun s => 2*(J (u s)+2^(3*k+7))*D.rad s) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((((hJ.continuousAt.tendsto.comp hu).add_const
      ((2:ℝ)^(3*k+7))).const_mul 2).mul ht)
  apply small_powers D.shape.pos
  filter_upwards [hu.eventually he,hu.eventually (D.compare hm ho hl),
    hj.eventually_le_const one_pos,D.effect_zero,D.effect_deriv,self_mem_nhdsWithin]
    with s he hh hj hz hd hs
  have hr : 0 < D.rad s := pow_pos hs _
  change D.effect (u s) = D.effect (s,0) + _ + _ at he
  rw [hz] at he
  exact probe_algebra (k := k) hr he hd (hh hs (pow_pos hr _)) hj

end Probe

end Cut
end System
end STLC3
