/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OnBand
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

variable {G : (ℝ × ℝ) × ℝ → ℝ} {M : ℝ × ℝ → ℝ}


def centre (A : Study) (p : BandPoint) := A.atRay p.1.2 p.2

lemma centre_func (A : Study) : Func (centre A) :=
  A.ray_func.comp ((Func.snd.comp Func.fst).prod Func.snd)

variable {M : Move}

lemma gain_rel (A : Study) (a : ℝ) (hm : Rel M) :
    Rel (fun z : BandPoint × ℝ => ∃ x : State, M (z.1.1.1,centre A z.1,x) ∧
      z.2 = A.frame.gain a x (centre A z.1)) := by
  have p := Func.fst (E := BandPoint × ℝ) (F := State)
  have b := Func.fst.comp p
  have x := Func.snd (E := BandPoint × ℝ) (F := State)
  have v := (centre_func A).comp b
  exact ((hm.comp ((Func.fst.comp (Func.fst.comp b)).prod (v.prod x))).and
    ((Func.snd.comp p).eq ((A.frame.gain_func a).comp (x.prod v)))).ex

/-- Equation (zeroloops), the inequality for the larger class of
paths. The penalty can be chosen independently of the study. -/
theorem band_no_gain (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) (hp : 0 < a) :
    ∀ᶠ z in H.band, ∀ x, M.upto (z.1.1,centre A z,x) →
      A.frame.gain a x (centre A z) ≤ 0 := by
  by_contra hn
  have he : ∃ᶠ z in H.band, ∃ y : ℝ, 0 < y ∧
      ∃ x, M.upto (z.1.1,centre A z,x) ∧ y = A.frame.gain a x (centre A z) := by
    intro h
    apply hn
    filter_upwards [h] with z hz x hx
    exact le_of_not_gt fun h => hz ⟨_,h,x,hx,rfl⟩
  obtain ⟨k,hk⟩ := H.band_witness ha hc (gain_rel A a hm.upto.tame) he
  obtain ⟨i,hi,hi'⟩ := ((on_U hk).and (H.gap_small ha hc k)).exists
  have hu := (H.upper i).compare (H.lower i) ha (H.puiseuxU i) (H.puiseuxD i)
    ho hX hfail hm hp
  obtain ⟨t,ht,δ,hδ,ht'⟩ := (hi.and hu).exists
  obtain ⟨r,⟨y,hy,x,hx,hx'⟩,h₁,hr⟩ := (ht.and (hi'.and (Ioo_mem_nhdsGT hδ))).exists
  have h₂ := ht' _ hr _ hr x hx
  change r^k < y at hy
  change y = A.frame.gain a x (A.atRay r (H.U i r)) at hx'
  rw [Frame.gain,A.height,A.plane] at hx'
  linarith only [hy,hx',h₁,h₂]

/-- Approximate endpoints at arbitrarily high precision and at
arbitrarily small fixed budgets. The path relation can include
side conditions, for instance a crossing or a bound on slow terms. -/
def NearLoop (H : ContactSequence A) (W : BandPoint × State → Prop) :=
  ∀ k : ℕ, ∃ᶠ i in atTop, ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ᶠ r in 𝓝[>] (0:ℝ),
    ∃ x, W (((t,r),H.U i r),x) ∧ ‖x-A.atRay r (H.U i r)‖ ≤ r^k

variable {W : BandPoint × State → Prop}

lemma miss_rel (A : Study) (h : Rel W) :
    Rel (fun z : BandPoint × ℝ => ∀ x, W (z.1,x) → z.2 ≤ ‖x-centre A z.1‖) := by
  have p := Func.fst (E := BandPoint × ℝ) (F := State)
  have b := Func.fst.comp p
  have x := Func.snd (E := BandPoint × ℝ) (F := State)
  exact ((h.comp (b.prod x)).imp ((Func.snd.comp p).le
    (x.sub ((centre_func A).comp b)).norm)).univ

theorem NearLoop.closure (h : H.NearLoop W) (ha : A.Valid X) (hc : A.Divided)
    (hw : Rel W) :
    ∀ᶠ z in H.band, centre A z ∈ closure {x | W (z,x)} := by
  by_contra hn
  have he : ∃ᶠ z in H.band, ∃ y : ℝ, 0 < y ∧
      ∀ x, W (z,x) → y ≤ ‖x-centre A z‖ := by
    intro hh
    apply hn
    filter_upwards [hh] with z hz
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    by_contra h'
    apply hz
    refine ⟨ε,hε,fun x hx => le_of_not_gt fun hl => h' ⟨x,hx,?_⟩⟩
    rwa [dist_comm,dist_eq_norm]
  obtain ⟨k,hk⟩ := H.band_witness ha hc (miss_rel A hw) he
  obtain ⟨i,hi,hi'⟩ := ((h k).and_eventually (on_U hk)).exists
  obtain ⟨t,ht,ht'⟩ := (hi.and_eventually hi').exists
  obtain ⟨r,⟨x,hx,hx'⟩,y,hy,hy'⟩ := (ht.and_eventually ht').exists
  exact hy.not_ge ((hy' x hx).trans hx')

theorem NearLoop.exact (h : H.NearLoop W) (ha : A.Valid X) (hc : A.Divided)
    (hw : Rel W) (hcl : ∀ᶠ z in H.band, IsClosed {x | W (z,x)}) :
    ∀ᶠ z in H.band, W (z,centre A z) := by
  filter_upwards [h.closure ha hc hw,hcl] with z hz hh
  rw [hh.closure_eq] at hz
  exact hz


end ContactSequence

end Study
end System
end STLC3
