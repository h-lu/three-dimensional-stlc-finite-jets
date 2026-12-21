/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandFilter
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


lemma band_tuple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : (ℝ × ℝ) × ℝ → E} {b : E} (hp : H.over.Tuple p) (ht : Tendsto p H.band (𝓝 b)) :
    ∃ q, (field one).Tuple q ∧ Tendsto q Radius.corner (𝓝 b) ∧
      ∀ᶠ z in H.band, p z = q z.1 := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨a,ha,ht',he⟩ := Base.Along.pi (K := field one) H.proj
    (b := L ∘ p) (fun i => hp ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap))
    ((L.continuous.tendsto _).comp ht)
  refine ⟨_,((field one).pi ha).linear L.symm.toContinuousLinearMap,?_,?_⟩
  · simpa [Function.comp_def] using (L.symm.continuous.tendsto _).comp ht'
  filter_upwards [he] with z hz
  change a z.1 = L (p z) at hz
  simp [hz]

lemma band_pos (H : ContactSequence A) (hm : (field one).known M)
    (hp : ∀ᶠ z in H.band, 0 < M z.1) : ∀ᶠ x in Radius.corner, 0 < M x :=
  (field one).transfer_lt (L := map Prod.fst H.band) H.proj ((field one).const 0) hm hp

lemma band_factor (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hg : Func G) :
    ∃ h : Immediate H.over Prod.snd, (Base.scale h.atlas).Factor G := by
  have h := H.band_immediate ha hc
  let L := Scale.Normal.extension h.normal
  have hk : L.Contains H.over := fun _ h => Base.factor _ h
  have ht : L.known Prod.snd := by
    obtain ⟨z,hz⟩ := h.start
    have hz' : L.known z := h.normal (h.atlas.coord ⟨z,hz⟩)
    obtain ⟨_,c,s,hc,hs,_,he⟩ := hz
    exact L.congr (L.add (hk hc) (L.mul (hk hs) hz')) (he.mono fun _ hx => hx.symm)
  have hp : L.Tuple Prod.fst := fun e => hk ((field one).pull_known H.proj
    (((param regular.point).prod ((field one).tuple_scalar (radius one))) e))
  exact ⟨h,(hg L (hp.prod (L.tuple_scalar ht))).scalar⟩

/-- One prepared expression on a whole strip. The parameters are taken
from the two successive positive germs in budget and radius. -/
def PreparedBand (H : ContactSequence A) (G : (ℝ × ℝ) × ℝ → ℝ) :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (p : ℝ × ℝ → E) (b : E) (U : E × ℝ → ℝ)
    (M C S : ℝ × ℝ → ℝ),
    (field one).Tuple p ∧ Tendsto p Radius.corner (𝓝 b) ∧
    AnalyticAt ℝ U (b,0) ∧ U (b,0) ≠ 0 ∧
    (field one).known M ∧ (field one).known C ∧ (field one).known S ∧
    (∀ᶠ x in Radius.corner, 0 < M x ∧ 0 < S x) ∧
    Tendsto (fun z => (z.2-C z.1)/S z.1) H.band (𝓝 0) ∧
    ∀ᶠ z in H.band, G z = M z.1 * U (p z.1,(z.2-C z.1)/S z.1)

theorem prepare_band (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hg : Func G) : (∀ᶠ z in H.band, G z = 0) ∨ H.PreparedBand G := by
  obtain ⟨h,hg⟩ := H.band_factor ha hc hg
  rcases hg with he|⟨m,u,⟨⟨M,hM,hM'⟩,hm⟩,⟨i,hi⟩,⟨r,hr,hu⟩,he⟩
  · exact Or.inl he
  right
  obtain ⟨_,E,_,_,_,p,b,U,hp,ht,hU,hue⟩ := hi
  obtain ⟨q,hq,hq',hq''⟩ := band_tuple hp ht
  obtain ⟨hw,c,s,⟨C,hC,hC'⟩,⟨S,hS,hS'⟩,hs,hz⟩ := i.property
  have hU' : U (b,0) = r := tendsto_nhds_unique
    ((hU.continuousAt.tendsto.comp (ht.prodMk_nhds hw)).congr' (EventuallyEq.symm hue)) hu
  have hv : ∀ᶠ z in H.band, i.val z = (z.2-C z.1)/S z.1 := by
    filter_upwards [hz,hs,hC',hS'] with z hz hs hc ht
    change z.2 = c z + s z * i.val z at hz
    rw [hz,show C z.1 = _ from hc,show S z.1 = _ from ht]
    field_simp
    ring
  refine ⟨E,inferInstance,inferInstance,inferInstance,q,b,U,M,C,S,hq,hq',hU,
    hU'.trans_ne hr,hM,hC,hS,?_,hw.congr' hv,?_⟩
  · exact (H.band_pos hM ((hm.and hM').mono fun _ hx => hx.1.trans_eq hx.2.symm)).and
      (H.band_pos hS ((hs.and hS').mono fun _ hx => hx.1.trans_eq hx.2.symm))
  filter_upwards [he,hM',hue,hq'',hv] with z he hm hu hq hv
  change u z = U (p z,i.val z) at hu
  rw [he,← hm,hu,hq,hv]
  rfl

end ContactSequence

end Study
end System
end STLC3
