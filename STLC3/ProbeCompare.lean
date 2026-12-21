/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProbeHeight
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

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


variable {M : Move} {l : ℝ → ℝ} {n : ℕ}

def Ordered (F : Frame) (a : ℝ) (f l : ℝ → ℝ) (M : Move) :=
  ∃ b R : ℝ, 0 < b ∧ 0 < R ∧ ∀ p ∈ Ioo 0 R, ∀ q ∈ Ioo 0 R, ∀ x,
    M (b,graph F a f p,x) → T F a x = 0 → Y F x = q → l q ≤ F.Z x

theorem ordered {A : Study} (ha : A.Valid X) (hd : A.dir = direction a)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hf : Puiseux f) (hl : Puiseux l) (hu : A.Upper f) (hv : A.Lower l)
    (hm : M.Valid X A.frame.Z) : Ordered A.frame a f l M := by
  obtain ⟨b,⟨R,hR,he⟩,hb⟩ := ((hu.compare hv ha hf hl ho hX hfail hm one_pos).and
    self_mem_nhdsWithin).exists
  refine ⟨b,R,hb,hR,?_⟩
  intro p hp q hq x hx ht hy
  have heq : A.atRay p (f p) = graph A.frame a f p := by
    rw [Study.atRay,hd]
    rfl
  have h := he p hp q hq x (Move.mem_upto (right_mem_Icc.mpr (le_of_lt hb)) (heq.symm ▸ hx))
  simpa [hd,horizontal_iff.mp ht,hy] using h

namespace Probe
variable (D : Probe F a f V W g)

lemma compare (hm : Realizes M (T F a) 0 g) (ho : Ordered F a f l M)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), f r - l r < r^n) :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), 0 < z.1 → 0 < z.2 →
      -(2*D.rad z.1)^n < D.rad z.1*z.2*D.effect z := by
  obtain ⟨b,R,hb,hR,he⟩ := ho
  obtain ⟨δ,hδ,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.and (Ioo_mem_nhdsGT hR))
  have ht := D.input_analytic.continuousAt.tendsto
  rw [input_origin] at ht
  have hr : Tendsto (fun z : ℝ × ℝ => 2*D.rad z.1) (𝓝 0) (𝓝 0) := by
    have hh := (D.rad_analytic.continuousAt.tendsto.comp
      (continuousAt_fst (p := (0:ℝ × ℝ))).tendsto).const_mul 2
    rw [rad_zero,mul_zero] at hh
    exact hh
  filter_upwards [D.radii,D.src_eq,D.finish_z,ht.eventually (hm b hb),
    hr.eventually_lt_const hδ] with z hh hz hh' hq hu hs hv
  obtain ⟨h₁,h₂⟩ := hh hs
  obtain ⟨h₃,h₄⟩ := hq (mul_pos (pow_pos hs _) hv)
  have h₅ := hz hs
  change M (b,D.start z,D.finish z) at h₃
  change T F a (D.finish z) = T F a (D.start z) + 0*_ at h₄
  rw [h₅] at h₃ h₄
  rw [graph,point_T,zero_mul,add_zero] at h₄
  have hv₁ := hg ⟨h₁.1,h₁.2.trans hu⟩
  have hv₂ := hg ⟨h₂.1,h₂.2.trans hu⟩
  have hy := he _ hv₁.2 _ hv₂.2 _ h₃ h₄ (D.finish_y z)
  rw [← hh' hs]
  linarith only [hy,hv₂.1,pow_le_pow_left₀ h₂.1.le h₂.2.le n]

end Probe

end Cut
end System
end STLC3
