/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlayStudy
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

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {B' : Pack H}
    {Z : Axis} {μ δ' : ℝ} {z₀ : ℕ → State}

open Study
variable {Z₀ : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}

variable {e₀ : ℕ}

variable {M₁ M₂ : Move} {O : Outlet}

variable {H₀ : ContactSequence A'} {i₀ : ℕ} {A₀ : Study} {β₀ : ℚ}

def TestBounds (H : ContactSequence A') (i k : ℕ) :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ ε ∈ Icc 0 η, ∀ Δ ∈ Ioc (0:ℝ) 1,
    StrictStep H i r ε Δ → r^k < Δ ∧ 0 < (1-Δ)*r

lemma test_bounds (H : ContactSequence A')
    (ha : A'.Valid X) (hc : A'.Divided) (hd : A'.dir = direction a)
    (ho : A'.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hg : Generic A'.frame X a) (hn : Distinct X (T A'.frame a)) :
    ∃ k : ℕ, ∀ᶠ i in atTop, TestBounds H i k := by
  obtain ⟨k,η,_,hη,he⟩ := step H ha hc hd ho hX hfail hg hn
  refine ⟨k,?_⟩
  filter_upwards [he,H.positive_inner ha hc ho hX hfail] with i hi hh
  obtain ⟨t,ht,hu⟩ := (hh.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 η from Ioo_mem_nhdsGT hη)).exists
  refine ⟨t,hu.1,?_⟩
  filter_upwards [hi,ht] with r hi ht ε hε Δ hΔ he
  exact ⟨hi ε (Icc_subset_Icc_right hu.2.le hε) Δ hΔ he,ht ε hε Δ hΔ he⟩

lemma TestBounds.law (h : TestBounds H₀ i₀ k)
    (J : TestArc A₀ f) (hj : ∀ᶠ r in 𝓝[>] (0:ℝ), StrictStep H₀ i₀ r (J.scale r) (J.step r)) :
    Zoom J.inner ∧ TimeLaw J.time (fun r => J.step r*r) (k+1) := by
  obtain ⟨η,hη,he⟩ := h
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), r^k < J.step r ∧ 0 < J.inner r := by
    filter_upwards [he,hj,J.ok,J.zoom.tends.eventually (Ioo_mem_nhdsGT hη)] with r he hj hh ht
    exact he _ ⟨ht.1.le,ht.2.le⟩ _ hh.1 hj
  refine ⟨zoom_iff J.known_inner J.small (hh.mono fun _ h => h.2),
    one.mul J.known identity,J.fast.pos.mono fun _ h => h.le,J.fast.small,?_,?_⟩
  · apply J.zoom.small.congr'
    filter_upwards [J.ok,self_mem_nhdsWithin] with r hr hp
    rw [TestArc.time,mul_assoc,mul_div_cancel_right₀ _ (mul_pos hr.1.1 hp).ne']
  filter_upwards [hh,self_mem_nhdsWithin] with r hh hr
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right hh.1.le (le_of_lt hr)

namespace PlayStudy
variable (h : PlayStudy A' X a U V' B μ N M)
include h

lemma outward (ha : A'.Valid X) (hb : TestBounds H₀ i₀ k) :
    HasTest A' X a U V' B μ (N+1+M) (H₀.U i₀) (H₀.D i₀) false (k+1) := by
  have hf := H₀.puiseuxU i₀
  obtain ⟨J⟩ := (H₀.upper i₀).arc ha hf
  obtain ⟨hu,ht⟩ := hb.law J (J.ok.mono fun _ h => .inl h.2)
  obtain ⟨w,hw,he⟩ := J.strike ha hf
  obtain ⟨p,hp,hh⟩ := h.realize ha hf hu (show Zoom id from ⟨identity,tendsto_id⟩)
    J.fast.small hw he
  refine ⟨p,_,_,hp,ht,?_⟩
  filter_upwards [hh,hu.pos,J.mem,self_mem_nhdsWithin] with r hh hu hm hr
  refine ⟨J.inner r,⟨hu,hm.2.le⟩,r,⟨hr,le_rfl⟩,.inr rfl,?_,_,_,.inl ⟨rfl,rfl⟩,hh⟩
  simp only [turn,Bool.false_eq_true,ite_false,TestArc.inner]
  exact le_of_eq (by ring)

lemma inward (ha : A'.Valid X) (hb : TestBounds H₀ i₀ k) :
    HasTest A' X a U V' B μ (N+1+M) (H₀.U i₀) (H₀.D i₀) true (k+1) := by
  have hf := H₀.puiseuxD i₀
  obtain ⟨J⟩ := (Upper.arc (H₀.lower i₀) ha.flip hf.neg)
  obtain ⟨hu,ht⟩ := hb.law J (J.ok.mono fun _ h => .inr h.2)
  obtain ⟨w,hw,he⟩ := J.strike ha.flip hf.neg
  have hw' := hw.left.prod (hw.right.right.prod hw.right.left)
  obtain ⟨p,hp,hh⟩ := h.realize ha hf (show Zoom id from ⟨identity,tendsto_id⟩) hu
    J.fast.small hw' (he.mono fun _ h => unflip_strike h)
  refine ⟨p,_,_,hp,ht,?_⟩
  filter_upwards [hh,hu.pos,J.mem,self_mem_nhdsWithin] with r hh hu hm hr
  refine ⟨r,⟨hr,le_rfl⟩,J.inner r,⟨hu,hm.2.le⟩,.inl rfl,?_,_,_,.inr ⟨rfl,rfl⟩,hh⟩
  simp only [turn,ite_true,TestArc.inner]
  exact le_of_eq (by ring)


theorem neutral [FiniteDimensional ℝ E] (ha : A'.Valid X)
    (hd : A'.dir = direction a) (ho : A'.frame.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬X.PowerBall) (hg : Generic A'.frame X a)
    (hn : Distinct X (T A'.frame a)) (hb : A'.Bracket β₀) :
    ∃ f, Puiseux f ∧ A'.Neutral f := by
  by_contra he
  have hc := divided ha ho hX hfail he
  obtain ⟨H,_⟩ := hc.sequence ha hb
  obtain ⟨k,hh⟩ := test_bounds H ha hc hd ho hX hfail hg hn
  have hf := no_raw_test H ha hc ho hX hfail hd hn h.forward h.backward h.replay h.pos
    (N+1+M) (k+1)
  obtain ⟨i,hi,he⟩ := (hh.and hf).exists
  exact he (h.outward ha hi) (h.inward ha hi)

theorem ray [FiniteDimensional ℝ E] (ha : A'.Valid X)
    (hd : A'.dir = direction a) (ho : A'.frame.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬X.PowerBall) (hg : Generic A'.frame X a)
    (hn : Distinct X (T A'.frame a)) (hb : A'.Bracket β₀) : A'.RayBound := by
  obtain ⟨f,hf,hh⟩ := h.neutral ha hd ho hX hfail hg hn hb
  exact hh.ray ha hf ho hX hfail hb

end PlayStudy

end Cut
end System
end STLC3
