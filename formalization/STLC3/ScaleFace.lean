/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.PlaneWeight
open Taylor Polynomial
variable {w : PlaneWeight} {δ L k l : ℕ} {f : ℝ × ℝ → ℝ} {p q : ℝ[X]} {a b : ℝ}

lemma trivial_expansion (hf : AnalyticAt ℝ f 0) (h : L < δ) (w : PlaneWeight) :
    ∃ G, w.Expansion δ L f 0 G := by
  refine ⟨fun z => z.1^(δ-L) * f (w.stretch z),fun v =>
    ((analytic_fst _).fun_pow _).fun_mul
      (hf.comp_of_eq (w.analytic_stretch _) (w.stretch_zero v)),?_,?_⟩
  · intro v _
    simp [initial,limitValue,zero_pow (Nat.sub_pos_of_lt h).ne']
  intro v
  exact Eventually.of_forall fun z => by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h.le]

lemma add_expansion {G H : Block → ℝ}
    (hp : w.Expansion δ L (fun v => f (0,v.2)) p G)
    (hq : w.Expansion (δ+w.x) L (tail f) q H) :
    w.Expansion δ L f (p+q) (fun z => G z + z.2.1 * H z) := by
  refine ⟨fun v => (hp.analytic v).fun_add (((analytic_fst _).comp (analytic_snd _)).fun_mul
    (hq.analytic v)),?_,?_⟩
  · intro v hv
    rw [hp.value v hv,hq.value v hv]
    exact (limit_add w δ L p q hv _).symm
  intro v
  filter_upwards [hp.local_eq v,hq.local_eq v] with z hz he
  rw [mul_add,hz,mul_left_comm _ z.2.1,he,pow_add,
    show z.2.1 * (z.1^δ * z.1^w.x * tail f (w.stretch z)) =
      z.1^δ * ((w.stretch z).1 * tail f ((w.stretch z).1,(w.stretch z).2)) by
      simp only [stretch]; ring,tail_mul]
  ring

theorem expand {f : Plane → ℝ} {δ : ℕ} (hf : AnalyticAt ℝ f 0) (h : w.Allows δ L f) :
    ∃ p G, w.Face δ L f p ∧ w.Expansion δ L f p G := by
  by_cases hlt : L < δ
  · obtain ⟨G,hG⟩ := trivial_expansion hf hlt w
    exact ⟨0,G,Face.none hlt w f,hG⟩
  obtain ⟨p,G,hp,hG⟩ := expand_row (row_analytic hf 0) (w := w) (δ := δ)
    (L := L) (h 0)
  obtain ⟨q,H,hq,hH⟩ := expand (tail_analytic hf) h.next
  exact ⟨_,_,hp.add hq,add_expansion hG hH⟩
termination_by L + 1 - δ
decreasing_by have := w.positive; omega

end FastSector.PlaneWeight

end STLC3
