/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Offers
public import STLC3.MixedSelection
public import STLC3.LayerNode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


lemma Tame.Func.product {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (h : ∀ r, Tame.Func (f r)) :
    Tame.Func (fun z => ∏ r ∈ s, f r z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tame.Func.const (1:ℝ) (E := E)
  | @insert i t hi ih =>
    simpa only [Finset.prod_insert hi] using (h i).mul ih


namespace Hierarchy
open Times Positions Param Tame
variable {B D n m : ℕ} {θ p : Times n} {h : Times D} {K c s ε : ℝ}
    {d : Fin D} {y : Fin D → ℕ} {X Y : System m} {F : Frame} {b : ℝ≥0}
    {i : Fin n → Label m} {j : Label m} {P : Depot X} {Q : Depot Y} {v : Values n}

/-- The common product cancels between multiplier and base price,
so the charge for every duration is unchanged. -/
def multiplier (B : ℕ) (θ : Times n) (h : Times D) : Times n :=
  fun r => prices B θ h r / floorPrice n h

def recorded (B : ℕ) (P : Depot X) (Q : Depot Y) (F : Frame) (b : ℝ≥0)
    (i : Fin n → Label m) (j : Label m) (c : ℝ) (θ : Times n) (h : Times D)
    (v : Values n) (s : ℝ) :=
  P.Receipt Q F b i j c (multiplier B θ h) (v.1*floorPrice n h,v.2) s

lemma recorded_rel (B D : ℕ) (P : Depot X) (Q : Depot Y) (F : Frame) (b : ℝ≥0)
    (i : Fin n → Label m) (j : Label m) (c : ℝ) :
    Rel (fun z : InputData D n => recorded B P Q F b i j c z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have hx := Func.fst (E := Times n × Unknown D n) (F := ℝ)
  have hθ := Func.fst.comp hx
  have hh := Func.fst.comp (Func.snd.comp hx)
  have hv := Func.snd.comp (Func.snd.comp hx)
  have hδ := Func.product Finset.univ (fun k => (hh.coord k).pow n)
  have hρ : Func (fun z : InputData D n => multiplier B z.1.1 z.1.2.1) :=
    Func.pi (fun r => ((hθ.coord r).mul (Func.product (Finset.univ : Finset (Fin D))
      (fun k => (hh.coord k).pow (power B r k)))).div hδ)
  exact P.receipt_rel Q F b i j c hρ (((Func.fst.comp hv).mul hδ).prod (Func.snd.comp hv))
    Func.snd

lemma recorded.raise (hw : recorded B P Q F b i j c θ h v ε)
    (hε : 0 < ε) (hs : ε ≤ s) : recorded B P Q F b i j c θ h v s :=
  Depot.Receipt.raise hw hε hs

lemma rescaled (hθ : θ ∈ Box K n) (hh : Valid h) (B : ℕ)
    (ha : P.AllOffers Q F b i c) :
    ∃ j, ∀ ε : ℝ, 0 < ε → ∃ v : Values n, ‖v.2.2.1‖ ≤ b ∧
      Trial F i X j v.1 (prices B θ h) v.2.1 v.2.2.1 v.2.2.2 ε ∧
      recorded B P Q F b i j c θ h v ε := by
  have hc := hh.floor_pos n
  obtain ⟨j,hj⟩ := ha (multiplier B θ h) fun r => (one_le_div hc).mpr
    (floor_le_price hθ hh B r)
  refine ⟨j,fun ε hε => ?_⟩
  have ht := lt_min hε (mul_pos hε hc)
  obtain ⟨v,hv,hu,hw⟩ := hj _ ht
  have hl := lt_min_iff.mp hu.price.2
  refine ⟨(v.1/floorPrice n h,v.2),hv,hu.change
    ⟨div_pos hu.price.1 hc,(div_lt_iff₀ hc).mpr hl.2⟩ ?_ (factors hθ hh B).1
      (min_le_left _ _),?_⟩
  · intro k
    dsimp only [multiplier]
    field_simp
  unfold recorded
  dsimp only
  rw [div_mul_cancel₀ _ hc.ne']
  exact hw.raise ht (min_le_left _ _)

end Hierarchy
end STLC3
