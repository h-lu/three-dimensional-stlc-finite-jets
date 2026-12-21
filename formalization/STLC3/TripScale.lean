/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Trip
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

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {B' : Pack H}
    {Z : Axis} {μ δ' : ℝ} {z₀ : ℕ → State}

open Study
variable {Z₀ : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}

structure Limited (A : Study) (c b r : ℝ) : Prop where
  mem : r ∈ Ioc 0 b
  cost : Corridor.avoidCost A.frame c*r < 1
  scale : ‖A.dir‖*r ≤ 1

lemma limited (A : Study) (c : ℝ) (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Limited A c b r := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hc := ht.const_mul (Corridor.avoidCost A.frame c)
  have hs := ht.const_mul ‖A.dir‖
  rw [mul_zero] at hc hs
  filter_upwards [Ioo_mem_nhdsGT hb,hc.eventually_lt_const one_pos,
    hs.eventually_le_const one_pos] with r hr hc hs
  exact ⟨⟨hr.1,hr.2.le⟩,hc,hs⟩

lemma Limited.infer_power (h : Limited A' c b r)
    (he : A'.frame.P p = y • A'.dir) (hy : 0 < y)
    (hh : r^(d₁+1) < ‖A'.frame.P p‖) : r^(d₁+2) ≤ y := by
  rw [he,norm_smul,Real.norm_of_nonneg hy.le] at hh
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_right hh.le h.mem.1.le).trans
    (by rw [mul_assoc]; exact mul_le_of_le_one_right hy.le h.scale)

lemma Confined.nearby (h : Confined N p₀) {Q : State → Prop} (he : ∀ᶠ x in 𝓝 (0:State), Q x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) N, Q (p₀ r s) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [h _ (half_pos hδ)] with r hr s hs
  exact hb (mem_ball.mpr (by rw [dist_zero_right]; exact (hr s hs).trans_lt (half_lt_self hδ)))

lemma Confined.limits (h : Confined N p₀) (A : Study) (c : ℝ) (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) N,
      0 < Y A.frame (p₀ r s) → Limited A c b (Y A.frame (p₀ r s)) := by
  apply h.nearby (Q := fun x => 0 < Y A.frame x → Limited A c b (Y A.frame x))
  have ht := (Y A.frame).continuous.tendsto 0
  rw [map_zero] at ht
  exact ht.eventually (eventually_nhdsWithin_iff.mp (limited A c hb))

namespace Trip
variable (h : Trip A' U V' f g t b r ε N p' u v)
  (hc : A'.Corridor U V' f g c d₁ t b δ) (hr : Limited A' c b r)
  (hs : ∀ w ∈ Icc (0:ℝ) N, ‖p' w‖ ≤ δ)
  (he : ε ≤ r^(d₁+1))
include h hc hr hs he

lemma lower (hw : s ∈ Icc (0:ℝ) N) (hh : A'.frame.P (p' s) = y • A'.dir)
    (hy : 0 < y) : r^(d₁+2) ≤ y :=
  hr.infer_power hh hy (h.away hc hr.mem hr.cost he hw (hs s hw))

lemma ends : r^(d₁+2) ≤ u ∧ r^(d₁+2) ≤ v := by
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg _
  exact ⟨h.lower hc hr hs he (left_mem_Icc.mpr hn) h.initial h.first.1,
    h.lower hc hr hs he (right_mem_Icc.mpr hn) h.terminal h.last.1⟩

lemma compare (he' : ε ≤ r^((d₁+2)*(d₁+1))) (hw : s ∈ Icc (0:ℝ) N)
    (hh : A'.frame.P (p' s) = y • A'.dir) (hy : Limited A' c b y) :
    r^(d₁+2) ≤ y ∧ y^(d₁+2) ≤ r := by
  have hl := h.lower hc hr hs he hw hh hy.mem.1
  obtain ⟨x,hx,hx'⟩ := h.outside
  have hn := (h.touch hx).1.nonneg
  rw [pow_mul] at he'
  have he'' := he'.trans (pow_le_pow_left₀ (pow_pos hr.mem.1 _).le hl (d₁+1))
  exact ⟨hl,hy.infer_power hx' hr.mem.1 (hc.away_zero hy.mem hy.cost (h.touch hx)
    (h.touch hw) (hs _ hx) (h.sub _ hx _ hw)
    (by rw [hh,sub_self,norm_zero]; exact hn) he'')⟩

end Trip

end Cut
end System
end STLC3
