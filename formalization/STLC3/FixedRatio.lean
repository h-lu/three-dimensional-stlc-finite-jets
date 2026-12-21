/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ContactLinear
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n d : ℕ} {c : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : (E × ℝ) × ℝ → ℝ} {K : ℝ}

/-- Fixed-ratio separation. Each power in the normalized secant has
a multiplier at least one. Only this inequality is used, so the
statement applies simultaneously to all fixed ratios. -/
theorem Bounded.fixed_ratio (h : H.Bounded) (hb : Func B) (m : ℕ) :
    ∃ i : ℕ, m ≤ i ∧ ∀ x, smallLip B x → ∀ v : ℕ → ℝ, (∀ j, 1 ≤ v j) →
      ∀ n, i < n → ¬ Tendsto (fun r =>
        (B ((x,r),H.P n r) - (H.sum v n r - H.sum v m r))/r^(H.k i:ℝ))
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨l,hl,ha⟩ := h.approximate hb m
  obtain ⟨d,hd,he⟩ := H.on_grid hb l
  obtain ⟨e,h₀,hg⟩ := extend_grid H.k hd l
  have hd' := Nat.mul_pos hd h₀
  obtain ⟨i,hi,hn,hh⟩ := h.miss hd' 0
  have hli : l ≤ i := le_of_not_gt fun ht => hn (hg i ht)
  have hg' (j : ℕ) (hj : j ≤ i) (k : ℕ) (hk : k < j) : Lattice (d*e) (H.k k) :=
    hh k (Nat.zero_le _) (hk.trans_le hj)
  refine ⟨i,hl.trans hli,?_⟩
  intro x hx v hv n hni ht
  obtain ⟨c,hc,hc'⟩ := ha x hx
  have H₁ := (he x).reindex h₀
  have H₂ := ((prefix_grid hd' (hg' i le_rfl)).sub
    (prefix_grid hd' (hg' l hli))).mul_const c
  have H₃ := (H.sum_grid v hd' (hg' i le_rfl)).sub
    (H.sum_grid v hd' (hg' m (hl.trans hli)))
  have hc₀ : c < v i := by linarith only [(abs_le.mp hc).2,hv i]
  apply hn
  apply ((H₁.add H₂).sub H₃).lattice hd' (mul_ne_zero (sub_pos.mpr hc₀).ne' (H.nonzero i))
  have hm := (ht.sub (hc' n (hli.trans hni.le) i)).add
    ((H.sum_lead v hni).sub ((H.lead hni).const_mul c))
  rw [sub_zero,zero_add,← sub_mul] at hm
  apply hm.congr'
  exact Eventually.of_forall fun r => by dsimp only; ring

theorem Bounded.fixed_gap (h : H.Bounded) (hb : Func B) (m : ℕ) :
    ∃ i : ℕ, m ≤ i ∧ ∀ x, smallLip B x → ∀ v : ℕ → ℝ, (∀ j, 1 ≤ v j) →
      ∀ n, i < n → ∀ j : ℚ, H.k i < j → ∀ᶠ r in 𝓝[>] (0:ℝ),
        r^(j:ℝ) < |B ((x,r),H.P n r) - (H.sum v n r - H.sum v m r)| := by
  obtain ⟨i,hi,hh⟩ := h.fixed_ratio hb m
  refine ⟨i,hi,?_⟩
  intro x hx v hv n hn j hj
  have hB := (hb one (((one.tuple_const x).prod regular.point).prod
    (one.tuple_scalar (H.puiseux n).known))).scalar
  have hs (n : ℕ) : one.known (H.sum v n) := by
    induction n with
    | zero =>
      rw [show H.sum v 0 = fun _ => 0 by ext; simp [sum]]
      exact one.const 0
    | succ n ih =>
      rw [show H.sum v (n+1) = _ from funext (H.sum_succ v n)]
      exact one.add ih (one.mul (one.const _) (Puiseux.power (H.pos n)).known)
  rcases one.dichotomy (one.abs (one.sub hB (one.sub (hs n) (hs m))))
      (Puiseux.power ((H.pos i).trans hj)).known with he|he
  · apply False.elim
    apply hh x hx v hv n hn
    apply higher_contact (c := 1) hj
    simpa using he
  exact he

end ContactSequence

end Study
end System
end STLC3
