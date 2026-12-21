/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandCost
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
variable {H : ContactSequence A} {i l n : ℕ} {c : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {J : BandPoint × E → ℝ}

lemma ratio_U (H : ContactSequence A) (i : ℕ) :
    Tendsto (fun r => H.U i r / r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h (i : ℕ) (c : ℝ) :
      Tendsto (fun r : ℝ => c*r^(H.k i:ℝ)/r) (𝓝[>] 0) (𝓝 0) := by
    have hq := (power_zero (sub_pos.mpr (show (1:ℝ) < H.k i by exact_mod_cast H.gt i))).const_mul c
    rw [mul_zero] at hq
    apply hq.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Real.rpow_sub hr,Real.rpow_one,mul_div_assoc]
  have hp : Tendsto (fun r => H.P i r / r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    induction i with
    | zero => simp [H.start]
    | succ i ih => simpa only [H.step,shift,add_div,add_zero] using ih.add (h i (H.c i))
  simpa only [U,shift,add_div,add_zero] using hp.add (h i (H.c i+1))

variable [FiniteDimensional ℝ E]

structure Solution (f : ℝ → ℝ) (K : Set E) (J : BandPoint × E → ℝ) where
  n : ℕ
  d : ℕ
  time : 0 < n
  rad : 0 < d
  param : ℝ → E
  height : ℝ → ℝ
  analytic : AnalyticAt ℝ param 0
  analytic_h : AnalyticAt ℝ height 0
  mem : param 0 ∈ K
  zero : height 0 = 0
  ok : ∀ᶠ s in 𝓝[>] (0:ℝ), param s ∈ K ∧ f (s^d) = s^d*height s ∧
    J (((s^n,s^d),f (s^d)),param s) ≤ 0

lemma solution_of_tame (hk : IsCompact K) (hp : Rel (· ∈ K)) (hj : Func J)
    (hf : Func f) (hl : Tendsto (fun r => f r/r) (𝓝[>] (0:ℝ)) (𝓝 0))
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ p ∈ K, J (((t,r),f r),p) ≤ 0) : Nonempty (Solution f K J) := by
  have hr : Rel (fun x : (ℝ × ℝ) × E => x.2 ∈ K ∧ J ((x.1,f x.1.2),x.2) ≤ 0) := by
    have a := Func.fst (E := ℝ × ℝ) (F := E)
    exact (hp.comp Func.snd).and ((hj.comp
      ((a.prod (hf.comp (Func.snd.comp a))).prod Func.snd)).le (Func.const 0))
  obtain ⟨k,hk',hh⟩ := hr.ex.power_corner he
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ p ∈ K, J (((t,t^k),f (t^k)),p) ≤ 0 := by
    filter_upwards [hh,self_mem_nhdsWithin] with t hh ht
    exact hh _ (right_mem_Ioc.mpr (pow_pos ht k))
  have h₂ := (Func.id (E := ℝ)).pow k
  obtain ⟨p,hp,he⟩ := hr.select ((Func.id.prod h₂) one regular.point) h₁.frequently
  obtain ⟨p₀,hp₀,ht⟩ := hp.compact hk (he.mono fun _ h => h.1)
  have h₃ := ((hf.comp h₂).div h₂) one regular.point
  obtain ⟨n,hn,g,hg,hg₀,hg'⟩ := tuple_reparam (hp.prod h₃)
    (ht.prodMk_nhds (hl.comp (powers hk')))
  refine ⟨n,n*k,hn,Nat.mul_pos hn hk',Prod.fst ∘ g,Prod.snd ∘ g,
    (analytic_fst _).comp hg,(analytic_snd _).comp hg,by simpa [hg₀] using hp₀,by simp [hg₀],?_⟩
  filter_upwards [(powers hn).eventually he,hg',self_mem_nhdsWithin] with s he hg hs
  rw [pow_mul]
  simp only [Function.comp_apply,← hg]
  exact ⟨he.1,(mul_div_cancel₀ _ (pow_pos (pow_pos hs n) k).ne').symm,he.2⟩



theorem Close.select (h : H.Close K J) (ha : A.Valid X) (hc : A.Divided)
    (hk : IsCompact K) (hp : Rel (· ∈ K))
    (hj : ∃ G, Func G ∧ ∀ᶠ z in 𝓝 (0:BandPoint), ContinuousOn (fun p => G (z,p)) K ∧
      ∀ p ∈ K, J (z,p) = G (z,p)) :
    ∀ᶠ i in atTop, Nonempty (Solution (H.U i) K J) := by
  obtain ⟨G,hG,he⟩ := hj
  have h₁ := h.replace (he.mono fun _ hh => hh.2)
  filter_upwards [on_U (h₁.exact ha hc hk hp hG (he.mono fun _ hh => hh.1))] with i hi
  obtain ⟨f,hf,_,hh⟩ := (H.puiseuxU i).tame
  have hh' : ∀ᶠ r in 𝓝[>] (0:ℝ), H.U i r = f r := by
    filter_upwards [hh,self_mem_nhdsWithin] with r hh hp
    exact hh r (right_mem_Icc.mpr (le_of_lt hp))
  have ht : Tendsto (fun r => f r/r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (H.ratio_U i).congr' (hh'.mono fun _ h => by rw [h])
  have hs : Nonempty (Solution f K G) := by
    apply solution_of_tame hk hp hG hf ht
    filter_upwards [hi] with t ht
    filter_upwards [ht,hh'] with r hr hh
    rwa [← hh]
  obtain ⟨S⟩ := hs
  have hv := (powers S.time).mono_right nhdsWithin_le_nhds
  have hr := (powers S.rad).mono_right nhdsWithin_le_nhds
  have hz := (hv.prodMk_nhds hr).prodMk_nhds ((H.puiseuxU i).limit.comp (powers S.rad))
  refine ⟨S.n,S.d,S.time,S.rad,S.param,S.height,S.analytic,S.analytic_h,S.mem,S.zero,?_⟩
  filter_upwards [S.ok,(powers S.rad).eventually hh',hz.eventually he] with s hs hh he
  refine ⟨hs.1,hh.trans hs.2.1,(he.2 _ hs.1).trans_le ?_⟩
  change G (((s^S.n,s^S.d),H.U i (s^S.d)),S.param s) ≤ 0
  rw [hh]
  exact hs.2.2

end ContactSequence

end Study
end System
end STLC3
