/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TestEnvelope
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

variable {T : RayArgs → ℝ}

def Level (H : ContactSequence A) (T : RayArgs → ℝ) (l : ℕ) (j : ℚ)
    (x : (ℝ × ℝ) × ℝ) :=
  x.2 ∈ Ioc (0:ℝ) 1 ∧ |H.residual T l x.1.1 x.1.2 x.2| ≤ x.1.2^(j:ℝ)

lemma level_rel (H : ContactSequence A) (ht : Func T) (l : ℕ) (j : ℚ) : Rel (H.Level T l j) :=
  (((Func.const 0).lt Func.snd).and (Func.snd.le (Func.const 1))).and
    ((H.residual_func ht l).abs.le ((power_func j).comp (Func.snd.comp Func.fst)))

lemma level_mono (H : ContactSequence A) (hl : l ≤ n) (hk : k < H.k l)
    (hj : H.k l ≤ j) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ ε, RegularThreshold T ε q → ∀ d, H.Level T n j ((ε,q),d) →
      H.Level T l k ((ε,q),d) := by
  obtain ⟨B,_,hp⟩ := H.P_tail hl
  obtain ⟨C,_,hq⟩ := H.Q_tail hl
  filter_upwards [power_lt (by exact_mod_cast hk : (k:ℝ) < H.k l) (1+1/4*B+C),
    Ioo_mem_nhdsGT one_pos] with q he hu ε ht d hh
  obtain ⟨hd,hh⟩ := hh
  have hu' : q ∈ Ioc (0:ℝ) 1 := ⟨hu.1,hu.2.le⟩
  have hh' := hh.trans (Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le (Rat.cast_mono hj))
  have hb := (ht.1 d hd (H.P n q) (H.P l q)).trans
    (mul_le_mul_of_nonneg_left (hp _ hu') (by norm_num))
  have hv := hq q hu' d hd
  refine ⟨hd,?_⟩
  unfold residual at hh' ⊢
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh'
  obtain ⟨h₃,h₄⟩ := abs_le.mp hb
  obtain ⟨h₅,h₆⟩ := abs_le.mp hv
  apply abs_le.mpr
  constructor <;> linarith only [he,h₁,h₂,h₃,h₄,h₅,h₆]

lemma Bounded.absent (h : H.Bounded) (ht : H.Envelope T) :
    ∃ i : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ d, ∀ᶠ q in 𝓝[>] (0:ℝ),
      ¬ H.Level T (i+1) (H.mid i) ((ε,q),d) := by
  obtain ⟨i,_,he⟩ := h.fixed_gap ht.func 0
  refine ⟨i,?_⟩
  filter_upwards [ht.regular] with ε hr d
  by_cases hd : d ∈ Ioc (0:ℝ) 1
  · have hl : smallLip T (ε,d) := by
      refine ⟨1,one_pos,?_⟩
      filter_upwards [hr] with q hq z _ w _
      exact hq.1 d hd z w
    have hh := he _ hl _ (H.mult_one (show d ∈ Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2⟩))
      _ (Nat.lt_succ_self i) _ (H.lt_mid i)
    filter_upwards [hh] with q hq hg
    rw [show H.sum (H.mult d) 0 q = 0 from H.Q_zero ..,sub_zero] at hq
    exact hq.not_ge hg.2
  exact Eventually.of_forall (fun _ h => hd h.1)


theorem Bounded.locate (h : H.Bounded) (ht : H.Envelope T) :
    ∃ l : ℕ, ∃ δ : ℚ, 0 < δ ∧ ∀ n j, H.k l ≤ j → j < H.k n →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ a ∈ Icc (0:ℝ) 1, ∀ᶠ q in 𝓝[>] (0:ℝ),
        ∃ d ∈ Ioc (0:ℝ) 1, |d-a| ≤ q^(δ:ℝ) ∧ H.residual T n ε q d ≤ q^(j:ℝ) := by
  obtain ⟨i,hi⟩ := h.absent ht
  obtain ⟨δ,hδ,he⟩ := (H.level_rel ht.func (i+1) (H.mid i)).moving
  refine ⟨i+1,δ,hδ,?_⟩
  intro n j hj hj'
  have hn := (H.strict.lt_iff_lt.mp (hj.trans_lt hj')).le
  have hm := H.level_mono (T := T) hn (H.mid_lt i) hj
  filter_upwards [hi,ht.regular,ht.approx n j hj'] with ε hi hr hh
  have hx := (one.tuple_const ε).prod regular.point
  obtain ⟨d,hd,hv⟩ := (H.level_rel ht.func n j).select hx (by
    apply Eventually.frequently
    filter_upwards [hh] with q hq
    obtain ⟨d,hd,hg⟩ := hq.2
    exact ⟨d,hd,abs_le.mpr ⟨hq.1 d hd,hg⟩⟩)
  have hd' : ∀ᶠ q in 𝓝[>] (0:ℝ), d q ∈ Ioc (0:ℝ) 1 := hv.mono fun _ h => h.1
  obtain ⟨a,ha⟩ := one.limit hd.scalar (hd'.mono fun _ h => (abs_of_pos h.1).trans_le h.2)
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ge_of_tendsto ha (hd'.mono fun _ h => h.1.le),
    le_of_tendsto ha (hd'.mono fun _ h => h.2)⟩
  have hl := he ε hi d a ha (by
    filter_upwards [hv,hm,hr] with q hv hm hr
    exact hm ε hr _ hv)
  refine ⟨a,ha',?_⟩
  filter_upwards [hv,hl] with q hv hl
  exact ⟨d q,hv.1,hl,(abs_le.mp hv.2).2⟩

end ContactSequence

end Study
end System
end STLC3
