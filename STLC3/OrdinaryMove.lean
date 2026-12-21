/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JumpMove
public import STLC3.Restart
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {L : Axis} {R H C D r s t : ℝ} {x y z : State}

namespace Move
variable {M N : Move}


def ordinary (X : System m) : Move := fun z =>
  ∃ i : Label m, ∃ d ∈ Icc 0 z.1, X.evolve (corner_cube i) d z.2.1 = z.2.2

def letter (j : Label m) (d : ℝ) : Plan m := [((j,1),d)]

lemma letter_fits {δ d : ℝ} {B : X.Region} (h : Chart B δ) (j : Label m)
    (hd : d ∈ Icc 0 δ) (hx : ‖x‖ + B.M*d ≤ δ) : (letter j d).Fits B δ x :=
  ⟨h,by simp [letter,hd.1],by simpa [letter] using hd.2,by simpa [letter] using hx⟩

lemma ordinary_bound (X : System m) (L : Axis) :
    ∃ C r, (ordinary X).Bound X L 0 C r := by
  let B := X.region
  obtain ⟨δ,h⟩ := chart_exists B
  let r := min δ (δ/(1+B.M))
  have hm := B.Mpos
  have hk := B.Kpos
  have hr : 0 < r := lt_min h.pos (div_pos h.pos (by positivity))
  have hr' : r ≤ δ := min_le_left _ _
  have hs : r*(1+B.M) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he (j : Label m) {d t : ℝ} (ht : t ∈ Icc 0 r) (hd : d ∈ Icc 0 t)
      {x : State} (hx : ‖x‖ ≤ r) : (letter j d).Fits B δ x := by
    apply letter_fits h j ⟨hd.1,hd.2.trans (ht.2.trans hr')⟩
    linarith only [hs,hx,mul_le_mul_of_nonneg_left (hd.2.trans ht.2) hm.le]
  let C := 1+B.M+2*B.K
  have hc : 1 ≤ C := by unfold C; linarith
  refine ⟨C,r,hc,hr,?_,?_,?_⟩
  · rintro t x y ht hx ⟨j,d,hd,hy⟩
    dsimp only at hy hd
    subst y
    have hw := he j ht hd hx
    obtain ⟨q,hq,hq',hb⟩ := h.valid hw.pos hw.time hw.size
    refine ⟨_,0,Route.motion B hw.pos.time_nonneg
      (((letter j d).schedule.play ()).admissible _) hq hq' hb,?_⟩
    simpa [letter] using hd.2.trans (le_mul_of_one_le_left ht.1 hc)
  · rintro t x y ht hx ⟨j,d,hd,hy⟩
    dsimp only at hy hd
    subst y
    have hw := he j ht hd hx
    obtain ⟨q,hq,hq',_⟩ := h.valid hw.pos hw.time hw.size
    have hh := hq.displacement B (((letter j d).schedule.play ()).admissible _)
      (hw.size.trans_lt h.rad) (right_mem_Icc.mpr hw.pos.time_nonneg)
    rw [hq'] at hh
    have h₁ : (letter j d).time ≤ t := by simpa [letter] using hd.2
    exact hh.trans (mul_le_mul (by unfold C; linarith) h₁ hw.pos.time_nonneg
      (zero_le_one.trans hc))
  rintro t x y ht hx ⟨j,d,hd,hy⟩
  dsimp only at hy hd
  subst y
  intro x' hx'
  refine ⟨X.evolve (corner_cube j) d x',⟨j,d,hd,rfl⟩,?_⟩
  have hw := he j ht hd hx
  have hh := (he j ht hd hx').transport hw
  have h₁ : (letter j d).time ≤ t := by simpa [letter] using hd.2
  refine hh.trans ?_
  have h₂ := mul_le_mul (show 2*B.K ≤ C by unfold C; linarith) h₁ hw.pos.time_nonneg
    (zero_le_one.trans hc)
  linarith only [mul_le_mul_of_nonneg_right h₂ (norm_nonneg (x'-x))]

/-- A globally tame representative, with exact equality on a fixed ball. -/
theorem ordinary_valid (X : System m) (L : Axis) :
    ∃ (M : Move) (r : ℝ), 0 < r ∧ M.Valid X L ∧ (ordinary X).LocalEq M r := by
  choose f hf he using fun j : Label m => analytic_germ (X.evolve_analytic (corner_cube j))
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_all.mpr he)
  obtain ⟨C,r,hm⟩ := ordinary_bound X L
  obtain ⟨d,h⟩ := chart_exists X.region
  let s := min (min (δ/2) r) d
  have hs' : 0 < s := lt_min (lt_min (half_pos hδ) hm.rad) h.pos
  have hsδ : s < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  let M : Move := fun p => p.2.1 = p.2.2 ∨
    ∃ j, ∃ t ∈ Icc 0 p.1, f j (t,p.2.1) = p.2.2
  have hM : Rel M := by
    refine ((Func.fst.comp Func.snd).eq (Func.snd.comp Func.snd)).or ?_
    have z := Func.fst (E := ℝ × State × State) (F := ℝ)
    have v := Func.snd (E := ℝ × State × State) (F := ℝ)
    exact Rel.some fun j => ((((Func.const 0).le v).and (v.le (Func.fst.comp z))).and
      (((hf j).comp (v.prod (Func.fst.comp (Func.snd.comp z)))).eq
        (Func.snd.comp (Func.snd.comp z)))).ex
  have heq : (ordinary X).LocalEq M s := by
    intro t x y ht hx
    have hev (j : Label m) (u : ℝ) (hu : u ∈ Icc 0 t) :
        X.evolve (corner_cube j) u x = f j (u,x) :=
      hs (u,x) (by
        rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_of_nonneg hu.1]
        exact ⟨hu.2.trans_lt (ht.2.trans_lt hsδ),hx.trans_lt hsδ⟩) j
    constructor
    · rintro ⟨j,u,hu,hy⟩
      exact .inr ⟨j,u,hu,(hev j u hu).symm.trans hy⟩
    rintro (hh|⟨j,u,hu,hv⟩)
    · exact ⟨default,0,left_mem_Icc.mpr ht.1,
        (h.zero _ (hx.trans (min_le_right _ _))).trans hh⟩
    exact ⟨j,u,hu,(hev j u hu).trans hv⟩
  refine ⟨M,s,hs',⟨hM,fun _ _ _ => .inl rfl,0,C,s,?_⟩,heq⟩
  exact (hm.mono le_rfl le_rfl hs' ((min_le_left _ _).trans (min_le_right _ _))).congr heq

end Move
end System
end STLC3
