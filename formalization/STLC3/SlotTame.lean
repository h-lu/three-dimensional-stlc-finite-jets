/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

lemma area_func (F : Frame) {q : Domain → State} (h : OnStrip q) :
    OnStrip (fun z => area F (q z)) :=
  ((h.linear (coord F 0)).smul (OnStrip.const (coord F 1))).sub
    ((h.linear (coord F 1)).smul (OnStrip.const (coord F 0)))

lemma row_func (F : Frame) {p q : Domain → State} (hp : OnStrip p) (hq : OnStrip q) :
    OnStrip (fun z => row F (p z) (q z)) :=
  ((area_func F hp).clm hq).inv.smul (area_func F hp)

namespace Data
variable (h : B.Data)
include h

lemma π : OnStrip (fun z => (B.point z).π) := row_func B.F h.J h.E
lemma ψ : OnStrip (fun z => (B.point z).ψ) := row_func B.F h.E h.J

lemma coefficient (ht : one.known t) (hw : AnalyticAt ℝ W 0) :
    OnStrip (B.coefficient W t) := h.π.clm (h.value ht hw)

lemma speed : OnStrip B.speed := h.coefficient h.d h.vel

lemma ell : OnStrip (fun z => (B.point z).ell (B.played z)) :=
  ((h.p.clm_comp (h.jacobian h.d h.vel)).sub
    (h.speed.smul (h.p.clm_comp h.D))).add ((h.ψ.clm (h.value h.d h.vel)).smul h.dp)

lemma S : OnStrip B.S := (h.ell.clm h.U).div h.speed

lemma g : OnStrip B.g :=
  ((OnStrip.parameter h.σ).mul h.S.abs).add h.P.abs

lemma e : one.known B.e := one.div h.ξ h.σ

lemma Z (ht : one.known t) (hw : AnalyticAt ℝ W 0) (k : ℕ) :
    OnStrip (B.Z W t k) := by
  have hp : OnStrip (B.A.payment (ad B.E W (k+1))) := (OnStrip.analytic h.dual).clm
    (h.vector (ad_analytic h.ref hw _))
  have he : OnStrip (fun z : Domain => B.c z.1*(B.r z.1^(k+1)*t z.1)) :=
    (OnStrip.parameter h.c).mul (((OnStrip.parameter h.r).pow _).mul (OnStrip.parameter ht))
  apply ((OnStrip.parameter h.σ).pow k).mul
  apply (he.mul hp).congr
  apply OnStrip.near
  intro v hv
  have hh := (h.state v hv).continuousAt.tendsto
  rw [h.zero v hv] at hh
  filter_upwards [hh.eventually hw.eventually_analyticAt,
    hh.eventually h.ref.eventually_analyticAt] with y hy hz
  exact (linear_ad hz hy _ _ _ _ _ _).symm

lemma band (hd : ∀ i, one.known (d i)) (hy : ∀ i, AnalyticAt ℝ (Y i) 0) (n : ℕ) :
    (B.band Y d n).TameStrip := by
  have hf := OnStrip.parameter h.σ
  exact ⟨(h.speed.div (OnStrip.const 2)).div hf,
    ((OnStrip.const 2).mul h.speed).div hf,
    fun _ => h.derivative (h.Z (hd _) (hy _) _),fun _ => h.Z (hd _) (hy _) _,
    fun _ => (((h.Z (hd _) (hy _) _).abs).add ((h.speed.div hf).mul h.g)).add
      (OnStrip.parameter h.e)⟩

end Data
end Slot
end Transport
end STLC3
