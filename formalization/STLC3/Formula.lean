/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DeviceReplay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Tame STLC3.System

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {v : ι → Input m} {X : System m} {p : E}
  {a b : Coeff ι} {x y : State} {l C A r : ℝ} {Z : Axis}

namespace Profile
open STLC3.System.Cut

variable {f g : ι → E × ℝ → ℝ} {s u : UnitTime} {b' t : ℝ}

/-- Vary the two retained endpoints independently. -/
def zoom (f : ι → E × ℝ → ℝ) : ι → (E × ℝ × ℝ) × ℝ → ℝ :=
  fun i z => f i (z.1.1,z.1.2.1 + (z.1.2.2-z.1.2.1)*z.2)

omit [Fintype ι] in
lemma Regular.zoom (h : Regular f p) (s u : UnitTime) :
    Regular (Profile.zoom f) (p,s.val,u.val) := by
  intro i t
  let z := ((p,s.val,u.val),t.val)
  have ha := (analytic_fst _).comp (analytic_fst z)
  have hb := (analytic_snd _).comp (analytic_fst z)
  have hc := (analytic_fst _).comp hb
  have hd := (analytic_snd _).comp hb
  exact (h i (slice s u t)).comp_of_eq
    (ha.prod (hc.fun_add ((hd.fun_sub hc).fun_mul (analytic_snd z)))) rfl

omit [Fintype ι] in
lemma zoom_eq (hf : Regular f p) (hg : Regular g p) (b l : ℝ) (s u : UnitTime) :
    cut (free f g p b l) s u =
      free (zoom f) (zoom g) (p,s.val,u.val) b (l*(u.val-s.val)) := by
  ext i t
  simp only [cut,free,Pi.smul_apply,Pi.add_apply,ContinuousMap.smul_apply,ContinuousMap.comp_apply,
    ContinuousMap.add_apply, smul_eq_mul,square_value hf,square_value hg,
    square_value (hf.zoom s u),square_value (hg.zoom s u)]
  simp only [slice,zoom,ContinuousMap.coe_mk]
  ring

lemma tame_interval (a b : ℝ) : Rel (fun x : ℝ => x ∈ Icc a b) :=
  ((Func.const a).le Func.id).and (Func.id.le (Func.const b))

/-- Data for one formula in the finite menu. The unscaled coefficients
are required to vanish on fast fields by the separate condition Slow. -/
structure Formula (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  box : Set E
  compact : IsCompact box
  tame : Rel (· ∈ box)
  nonempty : box.Nonempty
  left : ι → E × ℝ → ℝ
  right : ι → E × ℝ → ℝ
  regular : ∀ p ∈ box, Regular left p ∧ Regular right p

namespace Formula

variable {D : Formula E ι} {hv : ∀ i, InCube (v i)} {w : E × ℝ × ℝ}
    {L : Axis} {μ : ℝ} {K : Kit X Z}

def Slow (D : Formula E ι) (X : System m) (v : ι → Input m) :=
  ∀ i, X.velocity (v i) 0 = 0 ∨ ∀ p ∈ D.box, ∀ s : UnitTime, D.left i (p,s.val) = 0

def capped (D : Formula E ι) : Device (E × ℝ × ℝ) ι where
  box := D.box ×ˢ UnitTime ×ˢ Icc (-1:ℝ) 1
  compact := D.compact.prod (isCompact_Icc.prod isCompact_Icc)
  tame := (D.tame.comp Func.fst).and (((tame_interval 0 1).comp (Func.fst.comp Func.snd)).and
    ((tame_interval (-1) 1).comp (Func.snd.comp Func.snd)))
  fixed := fun w => w.2.1 • square D.left w.1
  scaled := fun w => w.2.1 • (w.2.2^2 • square D.right w.1)
  regular := by
    intro w hw
    have h := (analytic_fst _).comp (analytic_snd w)
    have h' := (analytic_snd _).comp (analytic_snd w)
    obtain ⟨h₁,h₂⟩ := D.regular _ hw.1
    exact ⟨h.fun_smul (h₁.analytic.comp (analytic_fst _)),h.fun_smul
      ((h'.fun_pow 2).fun_smul (h₂.analytic.comp (analytic_fst _)))⟩
  positive := by
    intro w hw
    exact ⟨fun i s => mul_nonneg hw.2.1.1 (nonnegative _ _ i s),
      fun i s => mul_nonneg hw.2.1.1 (mul_nonneg (sq_nonneg _) (nonnegative _ _ i s))⟩
  zero := by
    obtain ⟨p,hp⟩ := D.nonempty
    exact ⟨(p,0,0),⟨hp,⟨le_rfl,zero_le_one⟩,by constructor <;> norm_num⟩,zero_smul _ _,zero_smul _ _⟩

lemma cap_eq (D : Formula E ι) (w : E × ℝ × ℝ) (l : ℝ) (x : State) :
    D.capped.weight w l x =
      free D.left D.right w.1 (w.2.2^2*‖x‖) (l*w.2.1) := by
  simp only [Device.weight,weights,capped,free,smul_add,smul_smul]
  congr 1
  rw [show l*(‖x‖*(w.2.1*w.2.2^2)) = l*w.2.1*(w.2.2^2*‖x‖) by ring]

lemma cap_trace (D : Formula E ι) (w : E × ℝ × ℝ) (l : ℝ) (x : State) :
    D.capped.weight w l x =
      weights (square D.left w.1) (w.2.2^2 • square D.right w.1) (l*w.2.1) x := by
  rw [D.cap_eq,free,weights,smul_smul,mul_comm ‖x‖]

lemma parts (h : D.Slow X v) :
    ∃ A : ℝ, 0 < A ∧ ∀ w ∈ D.capped.box, Parts X v A (square D.left w.1)
      (w.2.2^2 • square D.right w.1) := by
  obtain ⟨A,hA,he⟩ := uniform_parts D.compact (fun p hp => (D.regular p hp).1)
    (fun p hp => (D.regular p hp).2) h
  exact ⟨A,hA,fun w hw => he _ hw.1 _ (abs_le.mpr hw.2.2)⟩

end Formula
end Profile
end Motion
end STLC3
