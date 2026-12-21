/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveSlot
public import STLC3.SlotTruncation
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

variable {D : ℝ → ℝ}

open OnStrip IntervalChain
variable {a₀ τ₀ τ₁ t₀ v₀ C L M : ℝ} {g : Domain → ℝ} {R : κ → ℝ}
    {i : κ} {x : ℝ}

/-- Real estimates at a single parameter, before time translation. -/
structure Effective (B : Slot) (Y : κ → Field) (d : κ → ℝ → ℝ) (D : ℝ → ℝ)
    (n : ℕ) (C L M : ℝ) (R : κ → ℝ) (g : Domain → ℝ) (s : ℝ) : Prop where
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
  fits : ∀ v ∈ Icc (0:ℝ) 1, (B.shifts Y d D (n+2)).Fits (s,v) C (g (s,v))
  max_unit : 0 < D s
  cost_nn : ∀ i, 0 ≤ R i
  flow : ∀ i, ∀ v ∈ Icc (0:ℝ) 1,
    |B.slope (B.pay (Y i) (d i)) (s,v)| ≤ R i * |B.allowance (Y i) (d i) D (s,v)|
  closed : B.Closed Y d n L s

lemma Positive.valid [Finite κ] (h : B.Positive Y d D (n+2)) (hl : 0 ≤ L)
    (hc : ∀ᶠ s in tiny, B.Closed Y d n L s) :
    ∃ C M R g, ∀ᶠ s in tiny, B.Effective Y d D n C L M R g s := by
  obtain ⟨C,g,hC,hg,hf⟩ := h.uniform
  obtain ⟨M,hM,hm⟩ := h.ceiling
  have hp : ∀ᶠ s in tiny, B.σ s ∈ Ioc (0:ℝ) 1 :=
    (along_pos.mp (show 0 < along tiny B.σ from h.start.core.lower)).and
      (along_le.mp (show along tiny B.σ ≤ along tiny (fun _ => 1) from h.start.core.upper))
  have he : ∀ᶠ s in tiny, 0 < B.ξ s :=
    along_pos.mp (show 0 < along tiny B.ξ from h.start.core.pos)
  have hh := eventually_all.mpr fun i => h.fields (d i) (h.analytic i)
  choose R hr hp' using h.pay_bound
  refine ⟨C,M,R,g,?_⟩
  filter_upwards [h.time.filter_mono tiny_le,hp,he,h.all.filter_mono tiny_le,
    hh.filter_mono tiny_le,h.speed.filter_mono tiny_le,hm.filter_mono tiny_le,
    hf.filter_mono tiny_le,hc,along_pos.mp h.start.positive,
    (eventually_all.mpr hp').filter_mono tiny_le] with s ht hs hx ha hy hv hn hd hz ht' hr'
  exact ⟨ht,hs,hx,zero_le_one.trans hC,hl,zero_le_one.trans hM,hg,ha,
    fun v hv i => hy i v hv,hv,hn,hd,ht',fun i => zero_le_one.trans (hr i),hr',hz⟩

namespace Effective
variable (h : B.Effective Y d D n C L M R g s)
include h

lemma width : a₀ ≤ a₀+B.span s := le_add_of_nonneg_right h.pos.le
lemma cost : 0 < B.ξ s*D s := mul_pos h.fee h.max_unit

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


lemma tail_bound (i : κ) (hv : v ∈ Icc (0:ℝ) 1) (A : ℝ)
    (hm : ∀ j : Fin (n+1), |B.Z (Y i) (d i) (j.val+1) (s,v)| ≤ A) :
    |g (s,v)*B.Z (Y i) (d i) (n+2) (s,v)| ≤
      (2*M*((n+1:ℕ):ℝ)*L)*A := by
  obtain ⟨c,hc,he⟩ := h.closed v hv i
  have hh := last_pairing ((B.body s).p (s,v)) (B.ref s) (B.field (Y i) (d i) s)
    c he ⟨h.unit.1.le,h.unit.2⟩ hc hm
  have ht : g (s,v)*B.σ s ≤ 2*M := (le_div_iff₀ h.unit.1).mp (h.cap hv)
  have hn := mul_nonneg (h.nn hv) h.unit.1.le
  have hk := mul_le_mul ht hh (abs_nonneg _) (hn.trans ht)
  simp only [Slot.Z,Sheet.payment]
  rw [pow_succ' (B.σ s) (n+1),mul_assoc (B.σ s),← mul_assoc,abs_mul,abs_of_nonneg hn]
  exact hk.trans_eq (by ring)


end Effective
end Slot
end Transport
end STLC3
