/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StrokePair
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


variable {g h : Displacement} {M N : Move} {r c d : ℝ}

/-- For every fixed budget, small positive parameter values are
realized by true paths, and the transverse displacement is exact. -/
def Realizes (M : Move) (L : Axis) (c : ℝ) (g : Displacement) :=
  ∀ b : ℝ, 0 < b → ∀ᶠ z in 𝓝 (0 : State × ℝ), 0 < z.2 →
    M (b,z.1,evolve g z) ∧ L (evolve g z) = L z.1 + c*z.2

lemma Realizes.seq (h₁ : Realizes M L c g) (h₂ : Realizes N L d h) (hg : Stroke V g) :
    Realizes (M.seq N) L (c+d) (combine g h) := by
  intro b hb
  filter_upwards [h₁ b hb,hg.comp_tends.eventually (h₂ b hb)] with z hq hp ht
  rw [evolve_combine]
  obtain ⟨hm,h₁'⟩ := hq ht
  obtain ⟨hn,h₂'⟩ := hp ht
  refine ⟨⟨_,hm,hn⟩,?_⟩
  rw [h₂',h₁',add_mul,add_assoc]

lemma east (hi : 0 < X.speed L i) (he : (Move.ordinary X).LocalEq M r) (hr : 0 < r) :
    ∃ g, Stroke (unit L (X.vertex i)) g ∧ Realizes M.upto L 1 g := by
  obtain ⟨D⟩ := transit_exists hi.ne'
  obtain ⟨g,hg,h⟩ := D.stroke
  refine ⟨g,hg,?_⟩
  intro b hb
  filter_upwards [h,D.shift,D.positive,
    Pack.letter_arc he hr hb D.time_limit continuousAt_fst.tendsto i]
    with z hz hs hp hm ht
  rw [← hz,hs,one_mul]
  exact ⟨hm (hp (mul_pos ht hi)).le,rfl⟩

lemma west (hj : X.speed L j < 0) (he : (Move.ordinary X).LocalEq M r) (hr : 0 < r) :
    ∃ g, Stroke (-unit L (X.vertex j)) g ∧ Realizes M.upto L (-1) g := by
  obtain ⟨D⟩ := transit_exists hj.ne
  obtain ⟨g,hg,h⟩ := D.stroke
  refine ⟨_,hg.negate,?_⟩
  intro b hb
  have hl : Tendsto (fun z : State × ℝ => (z.1,-z.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds
      (by simpa using (continuousAt_snd (p := (0:State × ℝ))).tendsto.neg)
  filter_upwards [hl.eventually h,hl.eventually D.shift,hl.eventually D.positive,
    hl.eventually (Pack.letter_arc he hr hb D.time_limit continuousAt_fst.tendsto j)]
    with z hz hs hp hm ht
  have hd : evolve (fun a => -g (a.1,-a.2)) z = D.flow (z.1,-z.2) := by
    rw [hz]
    simp [evolve]
  rw [hd,hs,neg_one_mul]
  exact ⟨hm (hp (mul_pos_of_neg_of_neg (neg_neg_of_pos ht) hj)).le,rfl⟩

def eastField (X : System m) (L : Axis) (i : Label m) := unit L (X.vertex i)
def westField (X : System m) (L : Axis) (j : Label m) := -unit L (X.vertex j)
def joined (X : System m) (L : Axis) (i j : Label m) := eastField X L i + westField X L j
def bracket (X : System m) (L : Axis) (i j : Label m) := lie (eastField X L i) (westField X L j)

theorem pair (hi : 0 < X.speed L i) (hj : X.speed L j < 0) (Z : Axis) :
    ∃ M g h, M.Valid X Z ∧ PairJet (joined X L i j) (bracket X L i j) g ∧
      PairJet (joined X L i j) (-bracket X L i j) h ∧
      Realizes M L 0 g ∧ Realizes M L 0 h := by
  obtain ⟨M,r,hr,hm,he⟩ := Move.ordinary_valid X Z
  obtain ⟨g,hg,hg'⟩ := east hi he hr
  obtain ⟨h,hh,hh'⟩ := west hj he hr
  exact ⟨_,_,_,hm.upto.seq hm.upto,hg.pair hh,hg.reverse_pair hh,
    by simpa using hg'.seq hh' hg,by simpa using hh'.seq hg' hh⟩


end Cut
end System
end STLC3
