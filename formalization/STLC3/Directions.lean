/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Concatenation
public import STLC3.Vertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Leading displacements with a power bound on their cost

We allow all original controls when defining this auxiliary cone. It contains
the leading directions of fixed words. It is not identified with the paper's
analytic-word cone. A uniform order in this larger cone will suffice for the
ball construction, since countable concatenation is allowed in Definition 1.1.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace System

variable {m k l : ℕ} {X : System m} {v w : State}

/-- Approximate every small multiple d of v, to relative accuracy ε, with a
time budget εt whenever d ≤ t^k. The threshold may depend on ε. -/
def AtRate (X : System m) (k : ℕ) (v : State) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d : ℝ, 0 ≤ d → d ≤ t^k →
    ∃ q ∈ X.reachable (ε * t), ‖q - d • v‖ ≤ ε * d

def Direction (X : System m) (v : State) : Prop := ∃ k : ℕ, 0 < k ∧ X.AtRate k v

lemma AtRate.mono (h : X.AtRate k v) (hkl : k ≤ l) : X.AtRate l v := by
  intro ε hε
  filter_upwards [h ε hε, Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t h₁ ht
  exact fun d hd hdt => h₁ d hd (hdt.trans (pow_le_pow_of_le_one ht.1.le ht.2.le hkl))

lemma zero_reachable (X : System m) {T : ℝ} (hT : 0 ≤ T) : (0 : State) ∈ X.reachable T := by
  refine ⟨0, le_rfl, hT, 0, 0, admissible_zero _ _, ⟨rfl, .rfl, ?_⟩, rfl⟩
  simp

lemma atRate_zero (X : System m) (k : ℕ) : X.AtRate k 0 := by
  intro ε hε
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro d hd _
  exact ⟨0, X.zero_reachable (mul_nonneg hε.le (le_of_lt ht)), by simpa using mul_nonneg hε.le hd⟩

lemma direction_zero (X : System m) : X.Direction 0 :=
  ⟨1, by decide, X.atRate_zero _⟩

lemma AtRate.smul (h : X.AtRate k v) {r : ℝ} (hr : 0 ≤ r) : X.AtRate (k+1) (r • v) := by
  intro ε hε
  let η := ε / (1 + r)
  have hη : 0 < η := by unfold η; positivity
  have hm : η * (1 + r) = ε := div_mul_cancel₀ ε (by positivity)
  have hηε : η ≤ ε := by nlinarith
  filter_upwards [h η hη, Ioo_mem_nhdsGT (show 0 < 1 / (1 + r) by positivity)] with t hv ht
  intro d hd hd'
  have ht' : t * r ≤ 1 := by
    have := (lt_div_iff₀ (by positivity : 0 < 1 + r)).mp ht.2
    nlinarith [ht.1]
  have hmul : d * r ≤ t^k :=
    calc
    _ ≤ t^(k+1) * r := mul_le_mul_of_nonneg_right hd' hr
    _ = t^k * (t*r) := by rw [pow_succ, mul_assoc]
    _ ≤ t^k := mul_le_of_le_one_right (pow_nonneg ht.1.le _) ht'
  obtain ⟨q, hq, hq'⟩ := hv _ (mul_nonneg hd hr) hmul
  refine ⟨q, X.reachable_mono (mul_le_mul_of_nonneg_right hηε ht.1.le) hq, ?_⟩
  rw [smul_smul]
  refine hq'.trans ?_
  rw [mul_left_comm, mul_comm d]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hd

lemma AtRate.add (h : X.AtRate k v) (g : X.AtRate k w) : X.AtRate k (v + w) := by
  intro ε hε
  let B := X.region
  let η := ε / 3
  have hη : 0 < η := by unfold η; positivity
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), η * t + η * t < B.horizon :=
    ((show ContinuousAt (fun t : ℝ => η * t + η * t) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by simpa using B.horizon_pos)
  have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), B.K * (2 * (η + ‖v‖)) * (η * t) ≤ η :=
    ((show ContinuousAt (fun t : ℝ => B.K * (2 * (η + ‖v‖)) * (η * t)) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_le_const (by simpa using hη)
  filter_upwards [h η hη, g η hη, h₁, h₂, self_mem_nhdsWithin] with t hv hw hT hK ht
  change 0 < t at ht
  intro d hd hd'
  obtain ⟨a, ha, ha'⟩ := hv d hd hd'
  obtain ⟨b, hb, hb'⟩ := hw d hd hd'
  obtain ⟨z, hz, hz'⟩ := reachable_add B hT ha hb
  refine ⟨z, X.reachable_mono (show η*t + η*t ≤ ε*t by unfold η; nlinarith) hz, ?_⟩
  have hna : ‖a‖ ≤ (η + ‖v‖) * d := by
    have hnv := norm_le_norm_sub_add a (d • v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd] at hnv
    nlinarith
  have herr : ‖z - (a + b)‖ ≤ η*d :=
    calc
    _ ≤ B.K * (2 * ‖a‖) * (η * t) := hz'
    _ ≤ B.K * (2 * ((η + ‖v‖) * d)) * (η * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hna (by norm_num)) B.Kpos.le) (mul_nonneg hη.le ht.le)
    _ = B.K * (2 * (η + ‖v‖)) * (η * t) * d := by ring
    _ ≤ η*d := mul_le_mul_of_nonneg_right hK hd
  rw [smul_add]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (a+b) _).trans
  rw [add_sub_add_comm a b]
  exact (add_le_add herr ((norm_add_le _ _).trans (add_le_add ha' hb'))).trans
    (le_of_eq (by unfold η; ring))

lemma Direction.add (h : X.Direction v) (g : X.Direction w) : X.Direction (v + w) := by
  obtain ⟨k, hk, hv⟩ := h
  obtain ⟨l, _, hw⟩ := g
  exact ⟨max k l, hk.trans_le (le_max_left _ _), (hv.mono (le_max_left _ _)).add
    (hw.mono (le_max_right _ _))⟩

lemma Direction.smul (h : X.Direction v) {r : ℝ} (hr : 0 ≤ r) : X.Direction (r • v) := by
  obtain ⟨k, _, hv⟩ := h
  exact ⟨k+1, Nat.succ_pos k, hv.smul hr⟩


/-- A leading displacement of order k with linear time cost is a direction,
without any differentiability assumption on the controls realizing it. -/
theorem direction_of_leading (hk : 0 < k) {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ x ∈ X.reachable (C*s), ‖x - s^k • v‖ ≤ ε * s^k) : X.Direction v := by
  refine ⟨k+1, Nat.succ_pos k, ?_⟩
  intro ε hε
  obtain ⟨r, hr, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h ε hε)
  change 0 < r at hr
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), (ε/C)*t < r :=
    ((show ContinuousAt (fun t : ℝ => (ε/C)*t) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by simpa using hr)
  filter_upwards [hsmall, Ioo_mem_nhdsGT (pow_pos (div_pos hε hC) k)] with t ht ht'
  intro d hd hdt
  rcases hd.eq_or_lt with hzero|hpos
  · subst d
    exact ⟨0, X.zero_reachable (mul_nonneg hε.le ht'.1.le), by simp⟩
  let s := d ^ (k : ℝ)⁻¹
  have hsp : 0 < s := Real.rpow_pos_of_pos hpos _
  have hsk : s^k = d := Real.rpow_inv_natCast_pow hpos.le hk.ne'
  have hst : s ≤ (ε/C)*t := by
    rw [← pow_le_pow_iff_left₀ hsp.le (mul_nonneg (div_pos hε hC).le ht'.1.le) hk.ne',
      hsk, mul_pow]
    refine hdt.trans ?_
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right ht'.2.le (pow_nonneg ht'.1.le _)
  obtain ⟨x, hx, hx'⟩ := hs (show s ∈ Ioo 0 r from ⟨hsp, hst.trans_lt ht⟩)
  rw [hsk] at hx'
  refine ⟨x, X.reachable_mono ?_ hx, hx'⟩
  calc
    C*s ≤ C*((ε/C)*t) := mul_le_mul_of_nonneg_left hst hC.le
    _ = ε*t := by rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']

theorem direction_velocity (X : System m) {u : Input m} (hu : InCube u) :
    X.Direction (X.velocity u 0) := by
  let B := X.region
  apply direction_of_leading (k := 1) one_pos (C := 1) one_pos
  intro ε hε
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), B.K * B.M * t ≤ ε :=
    ((show ContinuousAt (fun t : ℝ => B.K * B.M * t) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_le_const (by simpa using hε)
  filter_upwards [hsmall, Ioo_mem_nhdsGT B.horizon_pos] with t hK ht
  obtain ⟨z, hz, he⟩ := constant_step B ht.1.le ht.2 hu
  rw [one_mul, pow_one]
  exact ⟨z, hz, he.trans (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hK ht.1.le)⟩

lemma Direction.signed_smul (h : X.Direction v) (g : X.Direction (-v)) (r : ℝ) :
    X.Direction (r • v) := by
  rcases le_total 0 r with hr|hr
  · exact h.smul hr
  · simpa using g.smul (neg_nonneg.mpr hr)

def initialSpace (X : System m) : Submodule ℝ State :=
  Submodule.span ℝ (range fun i => X.input i 0)

lemma control_direction (hX : X.drift 0 = 0) (j : Fin m) {r : ℝ} (hr : |r| ≤ 1) :
    X.Direction (r • X.input j 0) := by
  have hu : InCube (Pi.single j r : Input m) := by
    intro i
    rw [Pi.single_apply]
    split
    · exact hr
    · simp
  simpa [velocity, Pi.single_apply, ite_smul, hX] using X.direction_velocity hu

/-- All signed directions of the controlled subspace lie in the auxiliary cone. -/
theorem direction_of_mem_initialSpace (hX : X.drift 0 = 0) (hv : v ∈ X.initialSpace) :
    X.Direction v := by
  suffices X.Direction v ∧ X.Direction (-v) from this.1
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨by simpa using control_direction hX j (r := 1) (by simp),
      by simpa using control_direction hX j (r := -1) (by simp)⟩
  | zero => exact ⟨X.direction_zero, by simpa using X.direction_zero⟩
  | add x y _ _ hx hy =>
    exact ⟨hx.1.add hy.1, by rw [neg_add]; exact hx.2.add hy.2⟩
  | smul r x _ hx =>
    exact ⟨hx.1.signed_smul hx.2 r, by rw [← neg_smul]; exact hx.1.signed_smul hx.2 (-r)⟩

end System
end STLC3
