/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation Tame.OnStrip Transport
variable {f g : Domain → ℝ} {p q : ℝ → Value tiny} {M N : Value tiny} {u v : ℝ}

namespace ArcRate
variable (h : ArcRate f p)
include h


lemma speed_power {k : ℕ} (hb : ∀ w ∈ Icc (0:ℝ) 1, arc f w ≲ₐ grain^k)
    (hu : u ∈ Icc (0:ℝ) 1) : p u ≲ₐ grain^k := by
  have hs : StripOrder k f := ⟨h.an,hb⟩
  have he : p u = grain^k * arc (fractionDr (reduce f k)) u := by
    rw [← h.rate _ hu]
    apply along_eq.mpr
    filter_upwards [(Sheet.fixed_limit u).eventually (hs.division hu).eventually_nhds,
      (Sheet.fixed_limit u).eventually (hs.reduced hu).eventually_analyticAt,
      (Sheet.fixed_limit u).eventually (h.an _ hu).eventually_analyticAt] with s he hr hf
    have ht : Tendsto (fun v => (s,v)) (𝓝 u) (𝓝 (s,u)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (Sheet.fraction_at hf).unique (((Sheet.fraction_at hr).const_mul (s^k)).congr_of_eventuallyEq
      (EventuallyEq.symm (ht.eventually he)))
  have ht := mag_limit (Sheet.fraction_limit (hs.reduced hu))
  rw [mag_real,Dominated.abs_left] at ht
  rw [he]
  simpa only [mul_one] using! ht.mul_left (grain^k)

lemma speed_small (hb : ∀ w ∈ Icc (0:ℝ) 1, arc f w ≪ₐ M)
    (hu : u ∈ Icc (0:ℝ) 1) : p u ≪ₐ M := by
  by_contra hn
  have hn' : p u ≠ 0 := fun he => hn (he ▸ no_cost _)
  have hm : M ≲ₐ p u := Classical.byContradiction fun ha => hn (smaller ha)
  have ht : AnalyticAt ℝ (fractionDr f) (0,u) :=
    analytic_eval (h.an _ hu).fderiv analyticAt_const
  obtain ⟨k,hk,he⟩ := bounded_order (strip_slice ht)
    (by rw [mag_real,abs_ne_zero]; exact (h.rate _ hu).trans_ne hn')
  rw [mag_real,Dominated.abs_left] at hk
  rw [mag_real,Dominated.abs_right] at he
  change arc (fractionDr f) u ≲ₐ _ at hk
  change _ ≲ₐ arc (fractionDr f) u at he
  rw [h.rate _ hu] at hk he
  refine (grain_later (Nat.lt_succ_self k)).not_ge (pow_ne_zero _ grain_pos.ne')
    (he.trans (h.speed_power ?_ hu))
  intro w hw
  have hd := grain_next (strip_slice (h.an _ hw)) (k := k)
  rw [mag_real,Faint.abs_left,Dominated.abs_left] at hd
  exact hd.mp ((hb _ hw).trans (hm.trans hk))

lemma speed_bound (hb : ∀ w ∈ Icc (0:ℝ) 1, arc f w ≲ₐ M)
    (hu : u ∈ Icc (0:ℝ) 1) : p u ≲ₐ M := by
  by_contra hn
  exact unit_of_ne (by intro he; rw [he] at hn; exact hn (no_size _))
    (h.speed_small (fun _ hw => (hb _ hw).faint (smaller hn)) hu)

end ArcRate
end Taylor

end STLC3
