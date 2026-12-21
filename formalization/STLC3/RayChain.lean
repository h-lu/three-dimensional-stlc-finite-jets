/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RouteFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
namespace Route

variable {m : ℕ} {X : System m} {L : State →L[ℝ] ℝ} {R s t d ε : ℝ}
    {a b : State}

lemma time_nonneg (h : X.Route L R a b t d ε) : 0 ≤ t := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.duration

lemma mass_nonneg (h : X.Route L R a b t d ε) : 0 ≤ d := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.mass

end Route

namespace Ray
variable {m k : ℕ} {X : System m} {L : State →L[ℝ] ℝ} {R C t s ε : ℝ}
    {q : ℝ → State}

/-- The total cost of a step is controlled by the drop of the
ramified parameter, not by that of the radius. -/
def Step (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) (q : ℝ → State)
    (C : ℝ) (k : ℕ) (s : ℝ) :=
  ∃ v ∈ Ico 0 s, ∃ T d, X.Route L R (q v) (q s) T d 0 ∧
    s^k ≤ d ∧ T + d ≤ C * (s-v)

def Chain (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) (q : ℝ → State)
    (C s : ℝ) : Set ℝ :=
  {v | v ∈ Icc 0 s ∧ ∃ T d, X.Route L R (q v) (q s) T d 0 ∧ T + d ≤ C * (s-v)}

lemma Chain.start (hs : 0 ≤ s) : s ∈ Chain X L R q C s :=
  ⟨⟨hs,le_rfl⟩,0,0,Route.refl _,by simp⟩

lemma Chain.extend (ht : t ∈ Chain X L R q C s) (h : Step X L R q C k t) :
    ∃ v ∈ Chain X L R q C s, t^k ≤ C * (t-v) := by
  obtain ⟨⟨_,ht⟩,T,d,hr,hc⟩ := ht
  obtain ⟨v,hv,U,e,hr',he,hu⟩ := h
  refine ⟨v,⟨⟨hv.1,hv.2.le.trans ht⟩,U+T,e+d,by simpa using hr'.join hr,?_⟩,?_⟩
  · linarith only [hc,hu]
  linarith only [he,hu,hr'.time_nonneg]

/-- Finite chains get arbitrarily close to zero. A positive infimum
would give a uniform positive lower bound on the last step. -/
theorem chain_zero (hs : 0 ≤ s) (hC : 0 < C)
    (h : ∀ t ∈ Ioc 0 s, Step X L R q C k t) :
    sInf (Chain X L R q C s) = 0 := by
  let S := Chain X L R q C s
  have hn : S.Nonempty := ⟨s,Chain.start hs⟩
  have hb : 0 ∈ lowerBounds S := fun _ ht => ht.1.1
  let b := sInf S
  have h₀ : 0 ≤ b := le_csInf hn hb
  refine le_antisymm ?_ h₀
  by_contra! hh
  change 0 < b at hh
  have hp : b < b + b^k/C := lt_add_of_pos_right _ (by positivity)
  obtain ⟨t,ht,ht'⟩ := exists_lt_of_csInf_lt hn hp
  have hbt : b ≤ t := csInf_le ⟨0,hb⟩ ht
  obtain ⟨v,hv,hv'⟩ := Chain.extend ht (h t ⟨hh.trans_le hbt,ht.1.2⟩)
  have hvb : b ≤ v := csInf_le ⟨0,hb⟩ hv
  have h₁ := pow_le_pow_left₀ h₀ hbt k
  have h₂ := (lt_div_iff₀ hC).mp (show t-b < b^k/C by linarith only [ht'])
  linarith only [h₁,h₂,hv',mul_le_mul_of_nonneg_left hvb hC.le]

theorem chain_near (hs : 0 ≤ s) (hC : 0 < C) (he : 0 < ε)
    (hq : ContinuousAt q 0) (hq₀ : q 0 = 0)
    (h : ∀ t ∈ Ioc 0 s, Step X L R q C k t) :
    ∃ T d, X.Route L R 0 (q s) T d ε ∧ T + d ≤ C * s := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (hq.norm.eventually (gt_mem_nhds (show ‖q 0‖ < ε by simpa [hq₀])))
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_csInf_lt
    (show (Chain X L R q C s).Nonempty from ⟨s,Chain.start hs⟩)
    ((chain_zero hs hC h).trans_lt hδ)
  obtain ⟨⟨hv₀,_⟩,T,d,hr,ht⟩ := hv
  have ha : ‖q v - 0‖ ≤ ε := by
    rw [sub_zero]
    exact (hb v (by rwa [mem_ball,dist_zero_right,Real.norm_of_nonneg hv₀])).le
  refine ⟨T,d,by simpa using (Route.error ha).join hr,?_⟩
  exact ht.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hv₀) hC.le)


def Marked (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) (q : ℝ → State) :=
  ∃ n k : ℕ, 0 < n ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ T d, X.Route L R 0 (q (s^n)) T d ε ∧ s^k ≤ d ∧ T + d ≤ C*s

theorem marked {n : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hq : ContinuousAt q 0) (hq₀ : q 0 = 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Step X L R (fun u => q (u^n)) C k t) :
    Marked X L R q := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have ha : ContinuousAt (fun u => q (u^n)) 0 :=
    (show ContinuousAt q ((0:ℝ)^n) by rwa [zero_pow hn.ne']).comp
      (f := fun u : ℝ => u^n) (by fun_prop)
  have he : q ((0:ℝ)^n) = 0 := by simp [hn.ne',hq₀]
  refine ⟨n,k,hn,C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs ε hε
  obtain ⟨v,hv,T,d,hr,hlo,ht⟩ := hd hs
  obtain ⟨U,e,hp,hu⟩ := chain_near (X := X) (L := L) (R := R) (k := k)
    hv.1 hC hε ha he (fun _ hx => hd ⟨hx.1,(hx.2.trans_lt hv.2).trans hs.2⟩)
  exact ⟨U+T,e+d,by simpa using hp.join hr,hlo.trans (le_add_of_nonneg_left hp.mass_nonneg),
    by linarith only [ht,hu]⟩

end Ray
end System
end STLC3
