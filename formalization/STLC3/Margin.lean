/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NeutralRay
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
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

/-- Gain per unit relative radial displacement, with zero adjoined.
The supremum need not be attained. -/
def margins (A : Study) (f : ℝ → ℝ) (ε q : ℝ) : Set ℝ :=
  {w | w = 0 ∨ ∃ d ∈ Ioc (0:ℝ) 1, w*d = A.outward f ε q d}

def margin (A : Study) (f : ℝ → ℝ) (ε q : ℝ) := sSup (A.margins f ε q)

lemma margins_zero (A : Study) (f : ℝ → ℝ) (ε q : ℝ) : 0 ∈ A.margins f ε q := Or.inl rfl

lemma margin_apply (hd : d ∈ Ioc (0:ℝ) 1) (hb : BddAbove (A.margins f ε q)) :
    A.outward f ε q d ≤ A.margin f ε q * d :=
  (div_le_iff₀ hd.1).mp (le_csSup hb (.inr ⟨d,hd,div_mul_cancel₀ _ hd.1.ne'⟩))

lemma margin_test (ht : t < A.margin f ε q) (ht₀ : 0 ≤ t) :
    ∃ d ∈ Ioc (0:ℝ) 1, t*d < A.outward f ε q d := by
  obtain ⟨w,hw,ht'⟩ := exists_lt_of_lt_csSup ⟨_,A.margins_zero f ε q⟩ ht
  rcases hw with rfl|⟨d,hd,he⟩
  · exact (ht'.not_ge ht₀).elim
  exact ⟨d,hd,(mul_lt_mul_of_pos_right ht' hd.1).trans_eq he⟩

lemma Valid.margin_func (h : A.Valid X) (hf : Func f) :
    Func (fun z : ℝ × ℝ => A.margin f z.1 z.2) := by
  have v := Func.fst (E := (ℝ × ℝ) × ℝ) (F := ℝ)
  have e := Func.fst.comp (Func.fst.comp v)
  have q := Func.snd.comp (Func.fst.comp v)
  have j := Func.snd.comp v
  have d := Func.snd (E := (ℝ × ℝ) × ℝ) (F := ℝ)
  have ht := ((Func.const 0).lt d).and (d.le (Func.const 1))
  have hv := (h.outward_func hf).comp (e.prod (q.prod d))
  have hm : Rel (fun z : (ℝ × ℝ) × ℝ => z.2 ∈ A.margins f z.1.1 z.1.2) :=
    (Func.snd.eq (Func.const 0)).or (ht.and ((j.mul d).eq hv)).ex
  exact hm.sup

lemma Valid.margin_known (h : A.Valid X) (hf : Puiseux f) :
    (field one).known (fun z : ℝ × ℝ => A.margin f z.1 z.2) := by
  obtain ⟨g,hg,_,he⟩ := hf.tame
  have hr := (field one).tuple_scalar (radius one)
  apply (field one).congr ((h.margin_func hg) (field one) ((param regular.point).prod hr)).scalar
  rw [Filter.EventuallyEq,near,eventually_curry_iff]
  apply Eventually.of_forall
  intro ε
  filter_upwards [he,self_mem_nhdsWithin] with q hh hq
  change 0 < q at hq
  apply congrArg sSup
  ext w
  simp only [margins,mem_ofPred_eq]
  apply or_congr_right
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  have hp := inner_mem hq (show d ∈ Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2⟩)
  simp only [id,outward,hh _ hp,hh q (right_mem_Icc.mpr hq.le)]

lemma Valid.margin_bounded (ha : A.Valid X) (hf : Puiseux f) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝[>] (0:ℝ), BddAbove (A.margins f ε q) := by
  obtain ⟨R,C,b,r,h⟩ := ha.range
  filter_upwards [Ioo_mem_nhdsGT h.radius] with ε hε
  filter_upwards [small_height hf h.radius,hf.secants_small one_pos,
    Ioo_mem_nhdsGT h.radius] with q hh hs hq
  have hc := h.coeff
  have he := hε.1
  refine ⟨1+2*‖A.frame.Z‖*C*ε,?_⟩
  rintro w (rfl|⟨d,hd,heq⟩)
  · positivity
  have hd' : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2⟩
  have hp := inner_mem hq.1 hd'
  have ht := (mul_le_of_le_one_right he.le hd.2).trans hε.2.le
  have hu := (h.value_bound ⟨mul_nonneg he.le hd.1.le,ht⟩ ⟨hp.1,hp.2.trans hq.2.le⟩
    ⟨hq.1.le,hq.2.le⟩ (hh _ hp) (hh _ (right_mem_Icc.mpr hq.1.le))).2
  apply le_of_mul_le_mul_right _ hd.1
  unfold outward at heq
  linarith only [hu,heq,(abs_le.mp (hs d hd')).2]

end Study
end System
end STLC3
