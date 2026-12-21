/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

open OnStrip

open IntervalChain
variable {a₀ τ₀ τ₁ t₀ v₀ C D L M : ℝ} {g : Domain → ℝ}

variable {i : κ} {x : ℝ}
namespace Valid
variable (h : B.Valid Y d n C L M g s)
include h

lemma gn (v : ℝ) : 0 ≤ B.g (s,v) :=
  add_nonneg (mul_nonneg h.unit.1.le (abs_nonneg _)) (abs_nonneg _)

lemma ratio (hv : v ∈ Icc (0:ℝ) 1) : B.speed (s,v)/B.σ s ≤ 2*g (s,v) :=
  calc
    _ = 2*(B.speed (s,v)/2/B.σ s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.bounds hv).1 (by norm_num)

lemma error (hv : v ∈ Icc (0:ℝ) 1) (a : ℝ) :
    C * |(|a| + B.speed (s,v)/B.σ s*B.g (s,v) + B.e s)| ≤
      2*C * (|a| + g (s,v)*|B.g (s,v)| + B.e s) := by
  have hz := h.gn v
  have hc := mul_nonneg (div_nonneg (h.moving v hv).le h.unit.1.le) hz
  rw [abs_of_nonneg (add_nonneg (add_nonneg (abs_nonneg _) hc) h.cost),
    abs_of_nonneg hz,mul_comm (2:ℝ) C,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ h.shift
  linarith [mul_le_mul_of_nonneg_right (h.ratio hv) hz,abs_nonneg a,h.cost]

lemma shift_bound (i : κ) (hj : k < n+2) (hx : x ∈ Icc a₀ (a₀+B.span s)) :
    |deriv (B.column s a₀ (Y i) (d i) k) x -
      B.pull s a₀ g x * B.column s a₀ (Y i) (d i) (k+1) x| ≤
      2*C*(|B.column s a₀ (Y i) (d i) k x| +
        B.pull s a₀ g x * |B.pull s a₀ B.g x| + B.e s) := by
  have hu := B.fraction_mem s a₀ h.pos hx
  have hd := ((h.all _ hu).Z k (h.fields _ hu i)).differentiableAt
  unfold column
  rw [B.pull_deriv (t₀ := x) s a₀ hd]
  exact ((h.fits _ hu).2 (i,⟨k,hj⟩)).trans (h.error hu _)

lemma tail_bound (i : κ) (hv : v ∈ Icc (0:ℝ) 1) (A : ℝ)
    (hm : ∀ j : Fin (n+1), |B.Z (Y i) (d i) (j.val+1) (s,v)| ≤ A) :
    |g (s,v)*B.Z (Y i) (d i) (n+2) (s,v)| ≤
      (2*M*((n+1:ℕ):ℝ)*L)*A := by
  obtain ⟨c,hc,he⟩ := h.closed v hv i
  have hh := last_pairing ((B.body s).p (s,v)) (B.ref s) (B.field (Y i) (d i) s)
    c he ⟨h.unit.1.le,h.unit.2⟩ hc hm
  have ht : g (s,v)*B.σ s ≤ 2*M := (le_div_iff₀ h.unit.1).mp (h.cap hv)
  have hn := mul_nonneg (h.nn hv) h.unit.1.le
  have hk := mul_le_mul ht hh (abs_nonneg _) (hn.trans ht)
  simp only [Slot.Z,Sheet.payment]
  rw [pow_succ' (B.σ s) (n+1),mul_assoc (B.σ s),← mul_assoc,abs_mul,abs_of_nonneg hn]
  exact hk.trans_eq (by ring)

lemma column (a₀ : ℝ) (i : κ) :
    Column (B.column s a₀ (Y i) (d i)) n (B.pull s a₀ g) (B.pull s a₀ B.g)
      (2*C) (2*M*((n+1:ℕ):ℝ)*L) (B.e s) a₀ (a₀+B.span s) := by
  have hc := h.shift
  have hm := h.limit
  have hl := h.cutoff
  refine ⟨h.width,by positivity,by positivity,h.cost,h.integral a₀,
    fun _ hx => h.nn (B.fraction_mem _ _ h.pos hx),h.force a₀,?_,
    fun _ hj _ hx => h.shift_bound i hj hx,?_⟩
  · intro j _ x hx
    have hu := B.fraction_mem s a₀ h.pos hx
    exact B.column_analytic s a₀ j _ rfl (h.all _ hu) (h.fields _ hu i)
  exact fun _ hx => h.tail_bound i (B.fraction_mem _ _ h.pos hx)

end Valid
end Slot
end Transport
end STLC3
