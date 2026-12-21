/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModelEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}
open Taylor PlaneWeight
variable {m : ℕ} {X₀ : System m} {H₀ : Fan F X₀} {V : View H₀} {C : Lens V}
    {i : Label m} {s : ℝ}

lemma row3_add (F : Frame) (p q : Axis) : row3 F (p+q) = row3 F p + row3 F q := rfl

lemma dot3_smul (p v : Space) (c : ℝ) : dot3 p (c • v) = c * dot3 p v := by
  simp only [dot3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

lemma dot3_left (p v : Space) (c : ℝ) : dot3 (c • p) v = c * dot3 p v := by
  simp only [dot3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

lemma dot3_sub (p v u : Space) : dot3 p (v-u) = dot3 p v - dot3 p u := by
  simp only [dot3,Prod.fst_sub,Prod.snd_sub]; ring

lemma dot3_cont : Continuous (fun p : Space × Space => dot3 p.1 p.2) := by
  unfold dot3; fun_prop

lemma dot3_scale (hs : w.y ≤ L) (s : ℝ) (p v : Space) :
    dot3 (s^(L-w.x)*p.1,s^(L-w.y)*p.2.1,p.2.2) (w.D 0 L s v) = s^L * dot3 p v := by
  simp only [D_full,dot3]
  have hx : s^w.x*s^(L-w.x) = s^L := by rw [← pow_add,Nat.add_sub_of_le (w.sorted.trans hs)]
  have hy : s^w.y*s^(L-w.y) = s^L := by rw [← pow_add,Nat.add_sub_of_le hs]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (s^w.y) _ (s^(L-w.y)),hx,hy]
  ring

lemma loc_eq (A : Sheet) (F : Frame) (z : Domain) : Box.axes F (A.loc F z) = A.q z :=
  (Box.axes F).apply_symm_apply _

namespace Normalized
variable (h : A.Normalized F w t L) (D₀ : C.Model w t L i)
include h

lemma row (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),r), ∀ v : Space,
    A.p z (Box.axes F (w.D 0 L z.1 v)) = z.1^L * dot3 (A.cov F w L z) v := by
  filter_upwards [h.mom_eq hr] with z hz v
  rw [pay3,← show A.mom F z = row3 F (A.p z) from rfl,hz,dot3_scale h.size]

lemma chart (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),r), w.D t L z.1 (A.pos F w t L z) = A.loc F z := h.pos_eq hr

lemma payment (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),r), z.1^L *
    dot3 (A.cov F w L z) (D₀.field (z.1,A.pos F w t L z)) =
    z.1^(V.δ w i) * A.payment (C.field i) z := by
  have ht := continuousAt_fst.prodMk_nhds (h.pos_an hr).continuousAt
  filter_upwards [h.row hr,h.chart hr,ht.eventually (D₀.equation (h.hz _ hr))] with z hp hq he
  rw [← hp,he,hq,map_smul,map_smul,smul_eq_mul]
  rfl

end Normalized
end Transport.Sheet

end STLC3
