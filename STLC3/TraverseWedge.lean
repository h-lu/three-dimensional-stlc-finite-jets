/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TraverseLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Traverse
variable {x y z f g k u : ℝ → ℝ} {a b t d r s v w l D C M : ℝ}

variable {p : ℝ → State} {H ρ : ℝ → ℝ} {L : ℝ × ℝ → State}

def wedge (a b C : ℝ) (H : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc a b ∧ |q.2| ≤ C*q.1 ∧ q.2 ≤ H q.1}

lemma closed_wedge (C : ℝ) (h : ContinuousOn H (Icc a b)) : IsClosed (wedge a b C H) := by
  have he : IsClosed {q : ℝ × ℝ | q.1 ∈ Icc a b} := isClosed_Icc.preimage continuous_fst
  have ht := he.isClosed_le continuous_snd.continuousOn
    (h.comp' continuous_fst.continuousOn (fun _ h => h))
  have hg : IsClosed {q : ℝ × ℝ | |q.2| ≤ C*q.1} :=
    isClosed_le continuous_snd.abs (continuous_const.mul continuous_fst)
  convert ht.inter hg using 1
  ext q
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

def Moves (x z H ρ : ℝ → ℝ) (C s : ℝ) :=
  ∃ v w d h : ℝ, 0 < v ∧ |w| < C*v ∧ 1 ≤ d ∧ HasDerivAt x v s ∧ HasDerivAt z w s ∧
    HasDerivAt H h (x s) ∧ HasDerivAt (ρ ∘ x) d s ∧
    (z s = H (x s) → w < h*v)

lemma Moves.right (h : Moves x z H ρ C s) (hp : (x s,z s) ∈ wedge a b C H)
    (hb : x s < b) : ∀ᶠ r in 𝓝[>] s, (x r,z r) ∈ wedge a b C H := by
  obtain ⟨v,w,d,k,hv,hw,_,hx,hz,hh,_,h₀⟩ := h
  change x s ∈ Icc a b ∧ |z s| ≤ C*x s ∧ z s ≤ H (x s) at hp
  have hu := guard_right ((hx.const_mul C).sub hz) (sub_nonneg.mpr (abs_le.mp hp.2.1).2)
    (fun _ => sub_pos.mpr ((le_abs_self w).trans_lt hw))
  have hl := guard_right ((hx.const_mul C).add hz) (by change 0 ≤ C*x s + z s; linarith [(abs_le.mp hp.2.1).1])
    (fun _ => by linarith [neg_le_abs w])
  have hg := guard_right ((hh.comp s hx).sub hz) (sub_nonneg.mpr hp.2.2)
    (fun he => sub_pos.mpr (h₀ (sub_eq_zero.mp he).symm))
  filter_upwards [right_pos hx hv,hu,hl,hg,
    (hx.continuousAt.eventually_lt_const hb).filter_mono nhdsWithin_le_nhds]
      with r hr hu hl hg h
  change 0 < C*x r+z r at hl
  exact ⟨⟨hp.1.1.trans hr.le,h.le⟩,abs_le.mpr ⟨by linarith,(sub_pos.mp hu).le⟩,(sub_pos.mp hg).le⟩

lemma Moves.strict (h : Moves x z H ρ C s) (hs : 0 < s)
    (hp : ∀ r ∈ Icc 0 s, (x r,z r) ∈ wedge a b C H) : z s < H (x s) := by
  obtain ⟨v,w,_,k,_,_,_,hx,hz,hh,_,h₀⟩ := h
  exact sub_pos.mp (strict_end (x := H ∘ x - z) (t := s) ((hh.comp s hx).sub hz)
    (fun he => sub_pos.mpr (h₀ (sub_eq_zero.mp he).symm)) hs
    (fun r hr => sub_nonneg.mpr (hp r hr).2.2))


theorem across (hD : 0 < D) (hab : a < b)
    (he : ContinuousOn L (wedge a b C H)) (hh : ContinuousOn H (Icc a b))
    (hp : ContinuousOn p (Icc 0 D)) (hx : ContinuousOn x (Icc 0 D))
    (hz : ContinuousOn z (Icc 0 D))
    (hp₀ : p 0 = L (a,z 0)) (hx₀ : x 0 = a)
    (hz₀ : |z 0| ≤ C*a) (hh₀ : z 0 ≤ H a)
    (hb : ∀ r ∈ Icc a b, ρ r ∈ Ico 0 D)
    (hv : ∀ s ∈ Icc 0 D, (x s,z s) ∈ wedge a b C H → p s = L (x s,z s) →
      (∀ᶠ r in 𝓝 s, p r = L (x r,z r)) ∧ Moves x z H ρ C s) :
    ∃ s ∈ Ioc 0 D, ∃ w : ℝ, |w| ≤ C*b ∧ w < H b ∧ p s = L (b,w) := by
  let P := fun s => (x s,z s) ∈ wedge a b C H ∧ p s = L (x s,z s)
  have h₀ : P 0 := by
    unfold P
    rw [hx₀]
    exact ⟨⟨⟨le_rfl,hab.le⟩,hz₀,hh₀⟩,hp₀⟩
  have hw (s) (hs : s ∈ Ico 0 D) (h : P s) (hlt : x s < b) :
      ∀ᶠ r in 𝓝[>] s, P r := by
    obtain ⟨hi,hd⟩ := hv _ (Ico_subset_Icc_self hs) h.1 h.2
    exact (hd.right h.1 hlt).and (hi.filter_mono nhdsWithin_le_nhds)
  have hclock (s) (hs : s ∈ Icc 0 D) (h : P s) (_ : x s < b) :
      (ρ ∘ x) s ∈ Ico 0 D ∧ ∃ d, 1 ≤ d ∧ HasDerivAt (ρ ∘ x) d s := by
    obtain ⟨_,_,d,_,_,_,hd,_,_,_,hh,_⟩ := (hv s hs h.1 h.2).2
    exact ⟨hb _ h.1.1,d,hd,hh⟩
  have hc := closed_track (closed_wedge C hh) he hp (hx.prodMk hz)
  obtain ⟨s,hs,ht,hm⟩ := stop (P := P) hD hc h₀ (hx₀.trans_lt hab)
    (fun _ _ h => h.1.1.2) hw hclock
  have h := hm s ⟨hs.1.le,le_rfl⟩
  have hu := (hv s (Ioc_subset_Icc_self hs) h.1 h.2).2.strict (a := a) (b := b)
    hs.1 (fun r hr => (hm r hr).1)
  refine ⟨s,hs,z s,?_⟩
  rw [← ht]
  exact ⟨h.1.2.1,hu,h.2⟩

end Traverse
end STLC3
