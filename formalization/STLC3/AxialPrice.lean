/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupPayment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

def Repeated (G : FlowWord κ n) : Prop :=
  ∃ i j, G.l i = G.l j ∧ G.charge ≲ₐ G.pay i 1 (G.Y (G.l i)) - G.pay j 1 (G.Y (G.l j))

namespace Fast
variable (h : G.Fast e o)
include h

lemma pay_constant (i : Fin n) (hu : Inside u) :
    G.pay i u (G.Y (G.l i)) = G.pay i 1 (G.Y (G.l i)) := by
  apply along_eq.mpr
  filter_upwards [(h.solves i).filter_mono tiny_le,hu] with s hs hv
  exact (Sheet.full_segment hs hv s).1

omit h in
lemma chain (P : Fin n → (ℝ → ℝ) → Value tiny) (M : Value tiny)
    (ht : ∀ i, P i 1 - P i 0 ≪ₐ M)
    (hp : ∀ i j : Fin n, i.val+1 = j.val → P i 1 = P j 0)
    (i j : Fin n) : P i 1 - P j 1 ≪ₐ M := by
  have hh (i j : Fin n) (hle : i ≤ j) : P j 1 - P i 1 ≪ₐ M := by
    have aux (k : ℕ) (x : Fin n) (hl : i ≤ x) (hr : x.val ≤ i.val+k) :
        P x 1 - P i 1 ≪ₐ M := by
      induction k generalizing x with
      | zero =>
        have he : x = i := by omega
        rw [he,sub_self]; exact no_cost _
      | succ k ih =>
        rcases hl.eq_or_lt with he|he
        · rw [he,sub_self]; exact no_cost _
        let y : Fin n := ⟨x.val-1,by omega⟩
        have hy : y.val+1 = x.val := by dsimp [y]; omega
        apply (ht x).step
        rw [← hp y x hy]
        exact ih y (by omega) (by omega)
    exact aux n j hle (by omega)
  rcases le_total i j with he|he
  · exact (hh i j he).reverse
  exact hh j i he

section
variable (p : G.Sizes o R S) (hs : S ≪ₐ G.charge)
    (ho : ∀ b, AxisChoice.size (o b) R ≪ₐ G.charge)
include p hs ho

lemma negligible (i : Fin n) (hu : Inside u) (ht : Vanishes G.F (G.Y b) L (o b)) :
    G.fieldAt i u L (G.Y b) ≪ₐ G.charge := by
  obtain ⟨δ,hδ,hz⟩ := h.height_bound p
  exact (h.velocity_bound p i hu ht).take_faint (Faint.abs_left.mpr (ho b))
    ((Faint.abs_left.mpr ((p.lateral.upper _ _ hu).faint hs)).add
      (Faint.abs_left.mpr ((hz i u hu).take_faint hs (Faint.abs_left.mpr hδ))))

lemma only_axial (i : Fin n) (hu : Inside u) (b : κ) :
    G.pay i u (G.Y b) - G.vx i u b * G.px i u ≪ₐ G.charge := by
  rw [G.pay_eq,add_assoc,add_sub_cancel_left]
  exact ((h.negligible p hs ho i hu (h.order b).components.1).mul_bound (h.p_bound _ hu _)).add
    ((h.negligible p hs ho i hu (h.order b).components.2).mul_bound (h.p_bound _ hu _))

variable (hf : ∀ b, G.Y b 0 ≠ 0)
include hf

lemma axial_approx (i : Fin n) (hu : Inside u) (b : κ) :
    G.pay i u (G.Y b) - scalar tiny (G.F.X₁ (G.Y b 0)) * G.px i u ≪ₐ G.charge := by
  have hv := h.only_axial p hs ho i hu (G.l i)
  have hp := add_diff hv.reverse.weak (h.cost i u hu)
  have hx := (h.fast_velocity i hu (hf (G.l i))).mul_right (G.px i u)
  rw [one_mul] at hx
  apply (h.only_axial p hs ho i hu b).step
  rw [← sub_mul]
  exact ((h.vx_limit i hu b).bounded _).trans (hx.trans hp)

lemma px_step (i : Fin n) : G.px i 1 - G.px i 0 ≪ₐ G.charge := by
  have ha := h.axial_approx p hs ho hf i left_in (G.l i)
  rw [h.pay_constant i left_in] at ha
  have he := (h.axial_approx p hs ho hf i right_in (G.l i)).reverse.step ha
  rw [← mul_sub] at he
  have ht := h.speed _ (hf (G.l i))
  have hu : 1 ≲ₐ scalar tiny (G.F.X₁ (G.Y (G.l i) 0)) :=
    Dominated.abs_right.mp (by rw [← along_const,← along_abs]; exact scalar_unit _ (abs_pos.mpr ht))
  have hh := hu.mul_right (G.px i 1 - G.px i 0)
  rw [one_mul] at hh
  exact hh.faint he

theorem price_gap (hr : G.Repeated) : False := by
  obtain ⟨i,j,he,hp⟩ := hr
  have hh : G.px i 1 - G.px j 1 ≪ₐ G.charge := by
    refine chain G.px G.charge (h.px_step p hs ho hf) ?_ i j
    intro i j ht
    exact along_eq.mpr (((h.linked _ _ ht).filter_mono tiny_le).mono fun s hs =>
      congrArg (fun L : Axis => L G.F.ex) hs.2)
  rw [he] at hp
  apply Faint.not_ge _ h.price.ne' hp
  apply (h.axial_approx p hs ho hf i right_in (G.l j)).step
  refine Faint.step ?_ (h.axial_approx p hs ho hf j right_in (G.l j)).reverse
  rw [← mul_sub]
  exact ((scalar_size _ _).bounded _).faint hh

end
end Fast
end Transport.FlowWord

end STLC3
