/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairDesign
public import STLC3.OriginGap
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times

variable {m n : ℕ} {i : Fin n → Label m} {X : System m} {F : Frame} {j : Label m}
    {t ρ : Times n} {a : State} {L : Plane →L[ℝ] ℝ} {l ε : ℝ}

def table (i : Fin n → Label m) (ρ : Times n) : Layout m :=
  List.ofFn (fun k => (i k,ρ k))

lemma table_letters (i : Fin n → Label m) (ρ : Times n) :
    (table i ρ).map Prod.fst = List.ofFn i := by rw [table,List.map_ofFn]; rfl

lemma table_plan {w : Plan m} (h : w.layout = table i ρ) : ∃ t, w = plan i ρ t := by
  induction n generalizing w with
  | zero =>
    simp [table,Plan.layout] at h
    exact ⟨0,by simp [h,plan]⟩
  | succ n ih =>
    rw [table,List.ofFn_succ] at h
    rcases w with _|⟨⟨⟨b,p⟩,r⟩,w⟩
    · contradiction
    simp only [Plan.layout,List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨rfl,rfl⟩,hh⟩ := h
    obtain ⟨t,he⟩ := ih (i := fun k => i k.succ) (ρ := fun k => ρ k.succ) hh
    refine ⟨Fin.cons r t,?_⟩
    rw [cons]
    simp only [Fin.cons_zero,Fin.cons_succ,he]

/-- A finite set of necessary conditions. The small ratio is imposed
on *each* actual price relative to the terminal violation. -/
structure Trial (F : Frame) (i : Fin n → Label m) (X : System m) (j : Label m)
    (l : ℝ) (ρ : Times n) (a : State) (L : Plane →L[ℝ] ℝ) (t : Times n) (ε : ℝ) : Prop where
  price : l ∈ Ioo 0 ε
  time : (∑ k, t k) < ε
  source : ‖a‖ < ε
  critical : Critical F i X l ρ a L t
  marginal : Marginal F i X l ρ a L t
  terminal : ∀ k, l * ρ k < ε * (-F.normal L (X.vertex j (endpoint i X a t)))

lemma Trial.duration (h : Trial F i X j l ρ a L t ε) (k) : t k < ε :=
  lt_of_le_of_lt (Finset.single_le_sum (fun b _ => h.critical.pos b) (Finset.mem_univ k)) h.time

lemma Trial.bound (h : Trial F i X j l ρ a L t ε) : ‖t‖ < ε := by
  rw [pi_norm_lt_iff (h.price.1.trans h.price.2)]
  exact fun k => by rw [Real.norm_eq_abs,abs_of_nonneg (h.critical.pos k)]; exact h.duration k

lemma Trial.beats (h : Trial F i X j l ρ a L t ε) (he : ε ≤ 1) (hr : ∀ k, 0 ≤ ρ k) :
    ∀ b ∈ (plan i ρ t).layout,
      F.normal L (X.vertex j ((plan i ρ t).finish X a)) < -(l*b.2) := by
  rw [layout,finish]
  intro b hb
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb
  have he' := h.price.1.trans h.price.2
  have hn := pos_of_mul_pos_right ((mul_nonneg h.price.1.le (hr k)).trans_lt (h.terminal k)) he'.le
  change _ < -(l * ρ k)
  linarith [(h.terminal k).trans_le (mul_le_of_le_one_left hn.le he)]

lemma Trial.inside {B : X.Region} {δ : ℝ} (h : Trial F i X j l ρ a L t ε)
    (hc : System.Chart B δ) (he : ε + B.M*ε ≤ δ) : (plan i ρ t).Inside B δ a := by
  have hp := h.price.1.trans h.price.2
  have ht : (plan i ρ t).time < ε := by rw [Times.time]; exact h.time
  have hm := (add_lt_add h.source (mul_lt_mul_of_pos_left ht B.Mpos)).trans_le he
  exact ⟨⟨hc,positive.mpr h.critical.pos,ht.le.trans
    ((le_add_of_nonneg_right (mul_nonneg B.Mpos.le hp.le)).trans he),hm.le⟩,hm⟩

end Times
end STLC3
