/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcDrift
public import STLC3.VisitNegative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace ArcFlow
open Division
variable {m e : ℕ} {X : System m} {v : Input m} {a : ℝ → ℝ}
    {Q : ℝ → State} {V : Field} {u : State}

variable {M : System.Move} {F : Frame} {α : ℝ} {p : ℝ → ℝ}

def Protected (F : Frame) (α : ℝ) (Q : ℝ → State) (p : ℝ → ℝ) (M : System.Move) :=
  ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d →
    ∀ᶠ z in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)), ∀ τ ∈ Icc 0 r, ∀ y,
      M (τ,Q z.1,y) →
      F.gain α y (Q z.2) < d * (p z.1 + p z.2 + ‖y-Q z.2‖)

lemma gain_factor {x y v : State} {r : ℝ} (h : x-y = r • v) (hr : 0 ≤ r) :
    F.gain α x y = r * F.gain α v 0 := by
  have hz := congrArg F.Z h
  have hp := congrArg F.P h
  rw [map_sub,map_smul,smul_eq_mul] at hz
  rw [map_sub,map_smul] at hp
  rw [Frame.gain,Frame.gain,map_zero,map_zero,sub_zero,hp,norm_smul,Real.norm_of_nonneg hr]
  linarith only [hz]

lemma gain_cont (F : Frame) (α : ℝ) : Continuous (fun x => F.gain α x 0) := by
  unfold Frame.gain
  fun_prop

/-- An insertion whose mismatch and two prices share a positive scale
has nonpositive gain at its limiting scaled mismatch. -/
theorem Protected.scaled (h : Protected F α Q p M) :
    ∃ r : ℝ, 0 < r ∧ ∀ {ι : Type} {l : Filter ι} [l.NeBot]
      {s t τ k : ι → ℝ} {y U : ι → State} {A B : ι → ℝ} {u : State} {a b : ℝ},
      Tendsto s l (𝓝[>] 0) → Tendsto t l (𝓝[>] 0) →
      Tendsto U l (𝓝 u) → Tendsto A l (𝓝 a) → Tendsto B l (𝓝 b) →
      (∀ᶠ i in l, τ i ∈ Icc 0 r ∧ M (τ i,Q (s i),y i) ∧ 0 < k i ∧
        y i - Q (t i) = k i • U i ∧ p (s i) = k i * A i ∧ p (t i) = k i * B i) →
      F.gain α u 0 ≤ 0 := by
  obtain ⟨r,hr,hb⟩ := h
  refine ⟨r,hr,?_⟩
  intro ι l hl s t τ k y U A B u a b hs ht hu ha hc he
  have hd : Tendsto (fun d => d*(a+b+‖u‖)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const (a+b+‖u‖))
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with d hp
  apply le_of_tendsto_of_tendsto (((gain_cont F α).tendsto _).comp hu)
    (((ha.add hc).add hu.norm).const_mul d)
  filter_upwards [he,(hs.prodMk ht).eventually (hb d hp)] with i hh hi
  obtain ⟨hτ,hm,hk,h₁,h₂,h₃⟩ := hh
  have he' := hi _ hτ _ hm
  rw [gain_factor h₁ hk.le,h₁,h₂,h₃,norm_smul,Real.norm_of_nonneg hk.le,
    ← mul_add,← mul_add,mul_left_comm] at he'
  exact (lt_of_mul_lt_mul_left he' hk.le).le

end ArcFlow


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f} {M N R : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

namespace Visit
variable (w : f.Visit) {d μ : ℝ} {k : ℕ}
open System.Cut

theorem protected_arc (h : f.Realizes G.left G.right b c) (hb : α ≤ b)
    (hr : Pieces X F.Z μ R) (hg : G.Reserved (R.many k)) :
    ArcFlow.Protected F α w.raised w.price (R.many k) :=
  w.uniform_barrier h hb hr hg

end Visit
end Hierarchy.Family
end STLC3
