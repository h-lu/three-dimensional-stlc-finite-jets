/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Paid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame Times
variable {m n : ℕ} {X Y : System m} {F : Frame} {b : ℝ≥0} {i : Fin n → Label m}
    {j : Label m} {l η ε k : ℝ} {t ρ σ : Times n} {s : State × ℝ}
    {x : Plane} {L : Plane →L[ℝ] ℝ} {P : Depot X} {Q : Depot Y}
namespace Depot

variable {v : Values n} {p : Times n} {u : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Keep both optimal choices and their common plane argument.
The second direction is quantified independently of the prices on the
selected side. All charges are for the same base price v.1. -/
def Receipt (P : Depot X) (Q : Depot Y) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m)
    (j : Label m) (k : ℝ) (ρ : Times n) (v : Values n) (ε : ℝ) :=
  0 < v.1 ∧ ∃ (x : Plane) (w : ℝ) (σ : Times n) (o : Choice n), ‖x‖ < ε ∧
    P.Paid F b i k ε (ρ,v.1,x) ((v.2.1,w),v.2.2.2) ∧
    Q.Paid F.flip b i k ε (σ,v.1,x) o ∧
    P.Gradient F b i (ρ,v.1,x) v.2.2.1 ∧
    P.bid F b i (ρ,v.1,x) + Q.bid F.flip b i (σ,v.1,x) < ε*v.1 ∧
    Deficit F X j ρ v.1 ε (F.point x (P.bid F b i (ρ,v.1,x))) v.2.2.1

lemma Receipt.raise (h : Receipt P Q F b i j k ρ v η)
    (ha : 0 < η) (he : η ≤ ε) : Receipt P Q F b i j k ρ v ε := by
  obtain ⟨hl,x,w,σ,o,hx,hp,hq,hg,hd,hv⟩ := h
  exact ⟨hl,x,w,σ,o,hx.trans_le he,hp.raise hl he,hq.raise hl he,hg,
    hd.trans_le (mul_le_mul_of_nonneg_right he hl.le),hv.raise hl ha he⟩

lemma receipt_rel (P : Depot X) (Q : Depot Y) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m)
    (j : Label m) (k : ℝ) {r : E → Times n} {v : E → Values n} {e : E → ℝ}
    (hr : Func r) (hv : Func v) (he : Func e) :
    Rel (fun z => Receipt P Q F b i j k (r z) (v z) (e z)) := by
  have h₀ := Func.fst (E := ((E × Plane) × ℝ) × Times n) (F := Choice n)
  have h₁ := Func.fst.comp h₀
  have h₂ := Func.fst.comp h₁
  have h₃ := Func.fst.comp h₂
  have hV := hv.comp h₃
  have hl := Func.fst.comp hV
  have hq := Func.snd.comp hV
  have hL := Func.fst.comp (Func.snd.comp hq)
  have ht := Func.snd.comp (Func.snd.comp hq)
  have hx := Func.snd.comp h₂
  have hy := hl.prod hx
  have hρ := hr.comp h₃
  have hu := hρ.prod hy
  have hw := (Func.snd.comp h₀).prod hy
  have hs := (Func.fst.comp hq).prod (Func.snd.comp h₁)
  have hε := he.comp h₃
  have hA := P.paid_rel F b i k hε hu (hs.prod ht)
  have hB := Q.paid_rel F.flip b i k hε hw Func.snd
  have hg := (P.gradient_rel F b i).comp (hu.prod hL)
  have hd := (P.bid_func F b i).comp hu
  have hgap := (hd.add ((Q.bid_func F.flip b i).comp hw)).lt (hε.mul hl)
  have hz := (Func.linear F.symm.toContinuousLinearMap).comp (hx.prod hd)
  have hbad := deficit_rel F X j hρ hl hε hz hL
  exact ((Func.const 0).lt (Func.fst.comp hv)).and
    ((hx.norm.lt hε).and (hA.and (hB.and (hg.and (hgap.and hbad))))).ex.ex.ex.ex

/-- A uniform direction and a fixed violating field. -/
def Offers (P : Depot X) (Q : Depot Y) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m)
    (j : Label m) (k : ℝ) (ρ : Times n) :=
  ∀ ε : ℝ, 0 < ε → ∃ (v : Values n), ‖v.2.2.1‖ ≤ b ∧
    Trial F i X j v.1 ρ v.2.1 v.2.2.1 v.2.2.2 ε ∧ P.Receipt Q F b i j k ρ v ε

def AllOffers (P : Depot X) (Q : Depot Y) (F : Frame) (b : ℝ≥0)
    (i : Fin n → Label m) (k : ℝ) :=
  ∀ ρ : Times n, (∀ r, 1 ≤ ρ r) → ∃ j, P.Offers Q F b i j k ρ

end Depot
end STLC3
