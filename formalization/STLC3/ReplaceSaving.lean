/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}


namespace Individual
variable (J : Individual C i)

def discount := (1/J.total)/2

structure Saving (J : Individual C i) (K r : ℝ) : Prop where
  positive : 0 < r
  size : J.ratio r ≤ J.discount
  fee : (1/r^V.height i) ≤ J.discount*K

lemma discount_pos (ha : 0 < J.a) : 0 < J.discount :=
  half_pos (one_div_pos.mpr (J.total_pos ha))

lemma saving : ∀ᶠ K in atTop, 0 < J.a → ∃ r : ℝ, J.Saving K r := by
  by_cases ha : 0 < J.a
  · have hn : J.a.toNat ≠ 0 := by omega
    have ht : Tendsto J.ratio (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous J.ratio :=
        (continuous_id.pow _).div_const _
      simpa only [ratio,zero_pow hn,zero_div] using! (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨r,hr,hp⟩ := ((ht.eventually_le_const (J.discount_pos ha)).and
      self_mem_nhdsWithin).exists
    filter_upwards [eventually_ge_atTop ((1/r^V.height i)/J.discount)] with K hk _
    exact ⟨r,hp,hr,by rw [mul_comm]; exact (div_le_iff₀ (J.discount_pos ha)).mp hk⟩
  exact Eventually.of_forall fun _ h => (ha h).elim

lemma strict (ha : 0 < J.a) (hp : 0 < M) (ht : 0 < T) (hm : R ≲ₐ M) :
    ¬Slack (scalar tiny (1/J.total)*(M+T)) (scalar tiny J.discount*(M+T)) R := by
  intro h
  have hh := (scalar_factor (J.discount_pos ha).ne' (M+T)).2
  obtain ⟨e,he,hu⟩ := h
  have hv : scalar tiny (1/J.total) = scalar tiny J.discount+scalar tiny J.discount :=
    congrArg (scalar tiny) (add_halves (1/J.total)).symm
  rw [hv,add_mul] at hu
  have hn := mul_pos (scalar_pos.mpr (J.discount_pos ha)) (add_pos hp ht)
  have hl := (below hn.le (show scalar tiny J.discount*(M+T) ≤ e by linarith only [hu])).faint he
  exact unit_of_ne hp.ne' (((first hp.le ht.le).trans hh).faint (hl.trans hm))

end Individual

def Fan.Economical (H : Fan F X) (K : ℝ) :=
  ∀ (V : View H) (C : Lens V) (i : Label m) (J : Individual C i), 0 < J.a →
    ∃ r, J.Saving K r

lemma Fan.economical (H : Fan F X) : ∀ᶠ K in atTop, H.Economical K :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
    eventually_all.mpr fun _ => eventually_all.mpr fun J => J.saving

end FastSector

end STLC3
