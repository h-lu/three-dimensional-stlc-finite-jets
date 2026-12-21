/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotClock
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

open OnStrip

open IntervalChain
variable {a₀ τ₀ τ₁ t₀ v₀ C D L M : ℝ} {g : Domain → ℝ}

def Closed (B : Slot) (Y : κ → Field) (d : κ → ℝ → ℝ) (n : ℕ) (L s : ℝ) :=
  ∀ v ∈ Icc (0:ℝ) 1, ∀ i, ∃ c : Fin (n+1) → ℝ, (∀ j, |c j| ≤ L) ∧
    ad (B.ref s) (B.field (Y i) (d i) s) (n+3) ((B.body s).q (s,v)) =
      ∑ j, c j • ad (B.ref s) (B.field (Y i) (d i) s) (j.val+2) ((B.body s).q (s,v))

/-- Real estimates at a single parameter, before time translation. -/
structure Valid (B : Slot) (Y : κ → Field) (d : κ → ℝ → ℝ)
    (n : ℕ) (C L M : ℝ) (g : Domain → ℝ) (s : ℝ) : Prop where
  pos : 0 < B.span s
  unit : B.σ s ∈ Ioc (0:ℝ) 1
  fee : 0 < B.ξ s
  shift : 0 ≤ C
  cutoff : 0 ≤ L
  limit : 0 ≤ M
  tame : Func g
  all : ∀ v ∈ Icc (0:ℝ) 1, B.At (s,v)
  fields : ∀ v ∈ Icc (0:ℝ) 1, ∀ i, AnalyticAt ℝ (B.field (Y i) (d i) s) ((B.body s).q (s,v))
  moving : ∀ v ∈ Icc (0:ℝ) 1, 0 < B.speed (s,v)
  upper : ∀ v ∈ Icc (0:ℝ) 1, B.speed (s,v) ≤ M
  fits : ∀ v ∈ Icc (0:ℝ) 1, (B.band Y d (n+2)).Fits (s,v) C (g (s,v))
  closed : B.Closed Y d n L s

lemma Checked.valid [Finite κ] (h : B.Checked Y d (n+2)) (hl : 0 ≤ L)
    (hc : ∀ᶠ s in tiny, B.Closed Y d n L s) :
    ∃ C M g, ∀ᶠ s in tiny, B.Valid Y d n C L M g s := by
  obtain ⟨C,g,hC,hg,hf⟩ := h.uniform
  obtain ⟨M,hM,hm⟩ := h.ceiling
  have hp : ∀ᶠ s in tiny, B.σ s ∈ Ioc (0:ℝ) 1 :=
    (along_pos.mp (show 0 < along tiny B.σ from h.start.core.lower)).and
      (along_le.mp (show along tiny B.σ ≤ along tiny (fun _ => 1) from h.start.core.upper))
  have he : ∀ᶠ s in tiny, 0 < B.ξ s :=
    along_pos.mp (show 0 < along tiny B.ξ from h.start.core.pos)
  have hh := eventually_all.mpr fun i => h.fields (d i) (h.analytic i)
  refine ⟨C,M,g,?_⟩
  filter_upwards [h.time.filter_mono tiny_le,hp,he,h.all.filter_mono tiny_le,
    hh.filter_mono tiny_le,h.speed.filter_mono tiny_le,hm.filter_mono tiny_le,
    hf.filter_mono tiny_le,hc] with s ht hs hx ha hy hv hn hd hz
  exact ⟨ht,hs,hx,zero_le_one.trans hC,hl,zero_le_one.trans hM,hg,ha,
    fun v hv i => hy i v hv,hv,hn,hd,hz⟩

variable {i : κ} {x : ℝ}

namespace Valid
variable (h : B.Valid Y d n C L M g s)
include h

lemma width : a₀ ≤ a₀+B.span s := le_add_of_nonneg_right h.pos.le
lemma cost : 0 ≤ B.e s := div_nonneg h.fee.le h.unit.1.le

lemma bounds (hv : v ∈ Icc (0:ℝ) 1) :
    B.speed (s,v)/2/B.σ s ≤ g (s,v) ∧ g (s,v) ≤ 2*B.speed (s,v)/B.σ s :=
  (h.fits v hv).1

lemma nn (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ g (s,v) :=
  (div_nonneg (half_pos (h.moving v hv)).le h.unit.1.le).trans (h.bounds hv).1

lemma cap (hv : v ∈ Icc (0:ℝ) 1) : g (s,v) ≤ 2*M/B.σ s :=
  (h.bounds hv).2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.upper v hv) (by norm_num)) h.unit.1.le)

lemma integral (a₀ : ℝ) :
    IntervalIntegrable (B.pull s a₀ g) volume a₀ (a₀+B.span s) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.width]
  apply IntegrableOn.of_bound measure_Icc_lt_top
    (B.pull_measurable s a₀ h.tame).aestronglyMeasurable (2*M/B.σ s)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hu := B.fraction_mem s a₀ h.pos hx
  rw [Real.norm_eq_abs,pull,abs_of_nonneg (h.nn hu)]
  exact h.cap hu

lemma force (a₀ : ℝ) :
    BddAbove ((fun t => |B.pull s a₀ B.g t|) '' Icc a₀ (a₀+B.span s)) := by
  apply IsCompact.bddAbove_image isCompact_Icc
  intro x hx
  have hv := B.fraction_mem s a₀ h.pos hx
  have hh := h.all _ hv
  have hs : ContinuousAt (fun u => B.S (s,u)) (B.fraction s a₀ x) :=
    (hh.S (h.moving _ hv).ne').continuousAt
  have hp : ContinuousAt (fun u => B.P (s,u)) (B.fraction s a₀ x) := hh.P.continuousAt
  have hf := (B.fraction_analytic s a₀ x).continuousAt
  exact (((continuousAt_const (y := B.σ s)).mul ((hs.comp hf).abs)).add (hp.comp hf).abs).abs.continuousWithinAt

end Valid
end Slot
end Transport
end STLC3
