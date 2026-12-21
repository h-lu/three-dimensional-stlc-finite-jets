/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TreeWidth

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Positions

variable {B d a b k x y : ℕ}

/-- At each depth, give successive groups increasing integers, allowing
gaps between different parents. Lower levels are counted separately. -/
def grid (B d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ => 0) (fun r prev k x =>
    if k < r then stride B r * (x / stride B r) + prev k (x % stride B r)
    else if k = r then x / band B r else 0) d

lemma grid_child (hk : k < d) (B x : ℕ) :
    grid B (d+1) k x =
      stride B d * (x / stride B d) + grid B d k (x % stride B d) :=
  ite_eq_left hk

lemma grid_here (B d x : ℕ) : grid B (d+1) d x = x / band B d := by
  simp [grid]

lemma grid_off (h : d ≤ k) (B x : ℕ) : grid B d k x = 0 := by
  cases d with
  | zero => rfl
  | succ r =>
    have h' : r < k := h
    simp [grid,not_lt_of_ge h'.le,h'.ne']

lemma grid_le (B d k x : ℕ) : grid B d k x ≤ x := by
  induction d generalizing x with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rcases lt_trichotomy k d with h|rfl|h
    · rw [grid_child h]
      exact (Nat.add_le_add_left (ih _) _).trans_eq (Nat.div_add_mod _ _)
    · rw [grid_here]; exact Nat.div_le_self _ _
    · rw [grid_off h]; exact Nat.zero_le _

lemma grid_mono (B d k : ℕ) : Monotone (grid B d k) := by
  induction d with
  | zero => exact fun _ _ _ => le_rfl
  | succ d ih =>
    intro x y he
    rcases lt_trichotomy k d with h|rfl|h
    · rw [grid_child h,grid_child h]
      let w := stride B d
      rcases (Nat.div_le_div_right (c := w) he).eq_or_lt with he'|hl
      · have hx := Nat.div_add_mod x w
        rw [he'] at hx
        have hy := Nat.div_add_mod y w
        rw [show x / stride B d = y / stride B d from he']
        exact Nat.add_le_add_left (ih (show x % w ≤ y % w by omega)) _
      · have h₁ := Nat.mul_le_mul_left w hl
        rw [Nat.mul_succ] at h₁
        have h₂ := (grid_le B d k (x % w)).trans (Nat.mod_lt x (stride_pos B d)).le
        exact (Nat.add_le_add_left h₂ _).trans (h₁.trans (Nat.le_add_right _ _))
    · rw [grid_here,grid_here]; exact Nat.div_le_div_right he
    · rw [grid_off h,grid_off h]

/-- Global numbering restricted to a subtree agrees with the local
numbering up to an additive constant at each depth. -/
def Aligned (B : ℕ) (e : ℕ → ℕ → ℕ) (a d : ℕ) :=
  ∀ k, ∃ c : ℕ, ∀ x < width B d, e k (a+x) = c + grid B d k x

variable {e : ℕ → ℕ → ℕ}

lemma aligned_root (B d : ℕ) : Aligned B (grid B d) 0 d :=
  fun _ => ⟨0,fun _ _ => by simp⟩

lemma Aligned.child (h : Aligned B e a (d+1)) (hb : b < B*B*(d+1)) :
    Aligned B e (a + b * stride B d) d := by
  intro k
  obtain ⟨c,hc⟩ := h k
  let w := stride B d
  have he (x : ℕ) (hx : x < width B d) :
      e k (a+b*w+x) = c + grid B (d+1) k (w*b+x) := by
    rw [add_assoc,mul_comm b w]
    apply hc
    rw [width_succ,mul_comm _ (stride B d)]
    have h' := Nat.mul_le_mul_left w hb
    rw [Nat.mul_succ] at h'
    exact lt_of_lt_of_le (Nat.add_lt_add_left (show x < w from Nat.lt_succ_of_lt hx) _) h'
  rcases lt_trichotomy k d with hk|rfl|hk
  · refine ⟨c + w*b,fun x hx => ?_⟩
    have hx' : x < w := Nat.lt_succ_of_lt hx
    rw [he x hx,grid_child hk,Nat.mul_add_div (stride_pos B d),Nat.div_eq_of_lt hx',
      add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hx',add_assoc]
  · refine ⟨c + b / (B*(k+1)),fun x hx => ?_⟩
    have hx' : x < w := Nat.lt_succ_of_lt hx
    rw [he x hx,grid_here,band,← Nat.div_div_eq_div_mul,Nat.mul_add_div (stride_pos B k),
      Nat.div_eq_of_lt hx',add_zero,grid_off le_rfl,add_zero]
  · refine ⟨c,fun x hx => ?_⟩
    rw [he x hx,grid_off hk,grid_off hk.le]

end Positions
end STLC3
