/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ContactStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {S : Set ℝ} {f : ℝ → ℝ} {a b c : ℝ} {g : E × ℝ → ℝ}

def slopes (f : ℝ → ℝ) (S : Set ℝ) :=
  {v : ℝ | ∃ z : ℝ × ℝ, z.1 ∈ S ∧ z.2 ∈ S ∧ z.1 < z.2 ∧
    v*(z.2-z.1) = f z.2 - f z.1}

/-- Local right comparison with a fixed slope. -/
def Rises (f : ℝ → ℝ) (c a : ℝ) :=
  ∃ b, a < b ∧ ∀ x ∈ Ioo a b, c*(x-a) < f x-f a

lemma slopes_rel {I : E → Set ℝ} (h : Func g) (hi : Rel (fun z : E × ℝ => z.2 ∈ I z.1)) :
    Rel (fun z : E × ℝ => z.2 ∈ slopes (fun a => g (z.1,a)) (I z.1)) := by
  have u := Func.fst (E := E × ℝ) (F := ℝ × ℝ)
  have x := Func.fst.comp u
  have v := Func.snd.comp u
  have p := Func.snd (E := E × ℝ) (F := ℝ × ℝ)
  have a := Func.fst.comp p
  have b := Func.snd.comp p
  exact ((hi.comp (x.prod a)).and ((hi.comp (x.prod b)).and ((a.lt b).and
    ((v.mul (b.sub a)).eq ((h.comp (x.prod b)).sub (h.comp (x.prod a))))))).ex

lemma rises_rel (h : Func g) :
    Rel (fun z : (E × ℝ) × ℝ => Rises (fun a => g (z.1.1,a)) z.1.2 z.2) := by
  have u := Func.fst (E := (E × ℝ) × ℝ) (F := ℝ)
  have a := Func.snd.comp u
  have b := Func.snd (E := (E × ℝ) × ℝ) (F := ℝ)
  have w := Func.fst (E := ((E × ℝ) × ℝ) × ℝ) (F := ℝ)
  have x := Func.snd (E := ((E × ℝ) × ℝ) × ℝ) (F := ℝ)
  have v := Func.fst.comp (u.comp w)
  have p := Func.fst.comp v
  have c := Func.snd.comp v
  have m := a.comp w
  have d := b.comp w
  exact ((a.lt b).and (((m.lt x).and (x.lt d)).imp ((c.mul (x.sub m)).lt
    ((h.comp (p.prod x)).sub (h.comp (p.prod m))))).univ).ex

lemma slope_low (hs : S.OrdConnected) (hf : ContinuousOn f S)
    (ha : a ∈ slopes f S) (hac : a < c) : ∃ z ∈ S, ¬ Rises f c z := by
  obtain ⟨⟨x,y⟩,hx,hy,hxy,he⟩ := ha
  dsimp only at hx hy hxy he
  have h₀ := hs.out hx hy
  have ht : ContinuousOn (fun z => f z - c*z) (Icc x y) :=
    (hf.mono h₀).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le) ht
  have hz' := hm (left_mem_Icc.mpr hxy.le)
  have hzy : z < y := hz.2.lt_of_ne (by
    intro h
    simp only [mem_ofPred_eq] at hz'
    rw [h] at hz'
    linarith only [hz',he,mul_lt_mul_of_pos_right hac (sub_pos.mpr hxy)])
  refine ⟨z,h₀ hz,?_⟩
  rintro ⟨b,hb,hh⟩
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hb hzy)
  have hv := hm (show w ∈ Icc x y from ⟨hz.1.trans hw.le,hw'.le.trans (min_le_right ..)⟩)
  simp only [mem_ofPred_eq] at hv
  linarith only [hv,hh w ⟨hw,hw'.trans_le (min_le_left ..)⟩]

lemma slope_high (hs : S.OrdConnected) (hf : ContinuousOn f S)
    (ha : a ∈ slopes f S) (hac : c < a) : ∃ z ∈ S, Rises f c z := by
  obtain ⟨⟨x,y⟩,hx,hy,hxy,he⟩ := ha
  dsimp only at hx hy hxy he
  obtain ⟨d,hd,hd'⟩ := exists_between hac
  have h₀ := hs.out hx hy
  have ht : ContinuousOn (fun z => f z - d*z) (Icc x y) :=
    (hf.mono h₀).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le) ht
  have hz' := hm (left_mem_Icc.mpr hxy.le)
  have hzy : z < y := hz.2.lt_of_ne (by
    intro h
    simp only [mem_ofPred_eq] at hz'
    rw [h] at hz'
    linarith only [hz',he,mul_lt_mul_of_pos_right hd' (sub_pos.mpr hxy)])
  refine ⟨z,h₀ hz,y,hzy,?_⟩
  intro w hw
  have hv := hm (show w ∈ Icc x y from ⟨hz.1.trans hw.1.le,hw.2.le⟩)
  simp only [mem_ofPred_eq] at hv
  linarith only [hv,mul_lt_mul_of_pos_right hd (sub_pos.mpr hw.1)]

end Tame
end STLC3
