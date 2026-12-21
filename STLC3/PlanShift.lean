/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Nonnegative
public import STLC3.Design

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Plan

variable {m : ℕ}

/-- A statement only about a word, its source, actual charges and one
terminal covector. The values are taken through the true suffix flows. -/
def Paired (w : Plan m) (X : System m) (p : Axis) (a : State) (l : ℝ) :=
  ∀ ⦃u v : Plan m⦄ ⦃i : Label m × ℝ⦄ ⦃t : ℝ⦄, w = u ++ (i,t)::v →
    let q := X.evolve (corner_cube i.1) t (u.finish X a);
    -(l*i.2) ≤ v.pull X p q (X.vertex i.1 q) ∧
      (0 < t → v.pull X p q (X.vertex i.1 q) = -(l*i.2))

end Plan

namespace Times
open SecondOrder

variable {m n : ℕ} {i : Fin n → Label m} {X : System m} {F : Frame}
    {t ρ : Times n} {a : State} {L : Plane →L[ℝ] ℝ} {l : ℝ}

lemma plan_shift {w v : Plan m} {c : Label m × ℝ} {r : ℝ}
    (he : plan i ρ t = w ++ (c,r)::v) :
    ∃ j, i j = c.1 ∧ ρ j = c.2 ∧ t j = r ∧
      ∀ s : ℝ, plan i ρ (t+s • unit j) = w ++ (c,r+s)::v := by
  induction n generalizing w with
  | zero => simp [plan,List.ofFn_zero] at he
  | succ n ih =>
    rw [cons] at he
    cases w with
    | nil =>
      rw [List.nil_append] at he
      obtain ⟨h₁,h₂⟩ := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
      subst v
      refine ⟨0,rfl,rfl,rfl,fun s => ?_⟩
      rw [cons]
      simp [unit_apply]
    | cons d w =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj he
      subst d
      obtain ⟨j,hj,hρ,ht,hs⟩ := ih h₂
      refine ⟨j.succ,hj,hρ,ht,fun s => ?_⟩
      rw [cons,List.cons_append]
      have hh : (fun k : Fin n => (t + s • unit j.succ) k.succ) =
          (fun k : Fin n => t k.succ) + s • unit j := by
        funext k
        simp [unit_apply]
      rw [hh,hs]
      simp [unit_apply,Ne.symm (Fin.succ_ne_zero j)]

theorem paired {B : X.Region} {δ : ℝ}
    (h : Critical F i X l ρ a L t) (hm : Marginal F i X l ρ a L t)
    (hf : (plan i ρ t).Fits B δ a) :
    (plan i ρ t).Paired X (F.normal L) a l := by
  intro w v c r he
  obtain ⟨j,hj,hρ,ht,hs⟩ := plan_shift he
  rw [he] at hf
  have hh := hf.duration_deriv
  have hd : HasDerivAt (fun s : ℝ => (w ++ (c,r+s)::v : Plan m).finish X a)
      (fderiv ℝ (endpoint i X a) t (unit j)) 0 := by
    simp only [← hs,finish]
    exact along_deriv h.time _
  have hu := hm j
  rw [gradient_at h.time,hρ,hd.unique hh] at hu
  refine ⟨neg_le_iff_add_nonneg.mpr hu,?_⟩
  intro hr
  have hp := h.first _ (unit_active (j := j) (by rwa [ht]))
  rw [gradient_at h.time,unit_charge,hρ,hd.unique hh] at hp
  exact eq_neg_of_add_eq_zero_left hp

end Times
end STLC3
