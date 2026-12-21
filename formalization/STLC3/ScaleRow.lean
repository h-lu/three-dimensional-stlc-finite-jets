/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FaceRows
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
variable {g : ℝ → ℝ}
abbrev Plane := ℝ × ℝ
abbrev Block := ℝ × Plane

def stretch (w : PlaneWeight) (z : Block) : Plane := (z.1^w.x*z.2.1,z.1^w.y*z.2.2)
def initial (w : PlaneWeight) (δ L : ℕ) (p : ℝ[X]) (v : Plane) :=
  w.limitValue δ L p v.1 v.2

lemma analytic_stretch (w : PlaneWeight) (z : Block) : AnalyticAt ℝ w.stretch z :=
  (((analytic_fst _).fun_pow _).fun_mul ((analytic_fst _).comp (analytic_snd _))).prod
    (((analytic_fst _).fun_pow _).fun_mul ((analytic_snd _).comp (analytic_snd _)))

lemma stretch_zero (w : PlaneWeight) (v : Plane) : w.stretch (0,v) = 0 := by
  simp [stretch,zero_pow w.positive.ne',zero_pow w.ypos.ne']

structure Expansion (w : PlaneWeight) (δ L : ℕ) (f : Plane → ℝ) (p : ℝ[X])
    (G : Block → ℝ) : Prop where
  analytic : ∀ v, AnalyticAt ℝ G (0,v)
  value : ∀ v : Plane, 0 < v.1 → G (0,v) = w.initial δ L p v
  local_eq : ∀ v, ∀ᶠ z in 𝓝 ((0:ℝ),v), z.1^L * G z = z.1^δ * f (w.stretch z)

lemma row_minimal (w : PlaneWeight) (δ L : ℕ) :
    ∃ l, L ≤ w.level δ 0 l ∧ ∀ i < l, w.level δ 0 i < L := by
  have h : ∃ l, L ≤ w.level δ 0 l :=
    ⟨L,le_trans (Nat.le_mul_of_pos_left _ w.ypos) (Nat.le_add_left ..)⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun i hi => lt_of_not_ge (Nat.find_min h hi)⟩

theorem expand_row (hg : AnalyticAt ℝ g 0)
    (he : ∀ l, term g l ≠ 0 → L ≤ w.level δ 0 l) :
    ∃ p G, w.First δ L g p ∧ w.Expansion δ L (fun v => g v.2) p G := by
  obtain ⟨l,hl,hmin⟩ := w.row_minimal δ L
  obtain ⟨u,hu,hc,hs⟩ := leading_of_terms hg
    (k := l) (fun i hi => by_contra fun hh => (hmin i hi).not_ge (he i hh))
  let G := fun z : Block => z.1^(w.level δ 0 l-L) * (z.2.2^l * u (w.stretch z).2)
  have ha (v : Plane) : AnalyticAt ℝ G (0,v) :=
    ((analytic_fst _).fun_pow _).fun_mul
      ((((analytic_snd _).comp (analytic_snd _)).fun_pow _).fun_mul
        (hu.comp_of_eq ((analytic_snd _).comp (w.analytic_stretch _))
          (by simp [w.stretch_zero])))
  have hi (v : Plane) : ∀ᶠ z in 𝓝 ((0:ℝ),v),
      z.1^L * G z = z.1^δ * g (w.stretch z).2 := by
    have ht := (w.analytic_stretch (0,v)).continuousAt.snd.tendsto
    rw [stretch_zero] at ht
    filter_upwards [ht.eventually hs] with z hz
    change g (w.stretch z).2 = _ at hz
    unfold G
    rw [hz,← mul_assoc,← pow_add,Nat.add_sub_of_le hl,smul_eq_mul]
    simp only [level,mul_zero,add_zero,pow_add,pow_mul,stretch,mul_pow]
    ring
  rcases hl.eq_or_lt with heq|hlt
  · refine ⟨_,G,First.mono heq.symm,ha,?_,hi⟩
    intro v hv
    unfold initial G
    rw [limit_mono heq.symm hv,stretch_zero,Prod.snd_zero,hc,← heq,Nat.sub_self,pow_zero,one_mul]
  refine ⟨0,G,First.zero ?_,ha,?_,hi⟩
  · intro n hn
    rcases lt_or_ge n l with hlt'|hge
    · exact ((hmin n hlt').ne hn).elim
    have hm : w.level δ 0 l ≤ w.level δ 0 n :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hge) _
    omega
  intro v _
  simp [initial,G,limitValue,zero_pow (Nat.sub_pos_of_lt hlt).ne']

end FastSector.PlaneWeight

end STLC3
