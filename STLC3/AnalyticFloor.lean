/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairEither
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


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

open Study.ContactSequence

lemma band_identity (H : ContactSequence A) {G : ℝ × ℝ → ℝ} (hg : AnalyticAt ℝ G 0)
    (he : ∀ᶠ z in H.band, G (z.1.2,z.2) = 0) : ∀ᶠ q in 𝓝 0, G q = 0 := by
  obtain ⟨n,hn⟩ := he
  obtain ⟨_,ht⟩ := (eventually_curry_iff.mp hn).exists
  obtain ⟨δ,hδ,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  let U := interior {q | G q = 0}
  have hu : (0:ℝ × ℝ) ∈ closure U := by
    have ht : Tendsto (fun r => (r,H.U (n+1) r)) (𝓝[>] 0) (𝓝 0) :=
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).prodMk_nhds (H.puiseuxU _).limit
    apply mem_closure_of_tendsto ht
    filter_upwards [H.open_band (Nat.lt_succ_self n),Ioo_mem_nhdsGT hδ] with r hh hp
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hh,continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)]
      with p h₁ h₂
    exact hr h₂ _ h₁
  exact analytic_identity hg (analyticAt_const (v := 0)) isOpen_interior hu
    (Eventually.of_forall fun _ h => interior_subset h)

theorem analytic_floor (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    {G : ℝ × ℝ → ℝ} (hg : AnalyticAt ℝ G 0) (hne : ¬∀ᶠ q in 𝓝 0, G q = 0) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), r^k < |G (r,H.U n r)| := by
  obtain ⟨J,hj,he⟩ := analytic_germ hg
  have ht : Tendsto (fun z => (z.1.2,z.2)) H.band (𝓝 0) :=
    (H.band_rad.mono_right nhdsWithin_le_nhds).prodMk_nhds H.band_height
  have he' := ht.eventually he
  have hp : ∃ᶠ z in H.band, ∃ y, 0 < y ∧ y = |J (z.1.2,z.2)| := by
    by_contra hh
    apply hne
    apply band_identity H hg
    filter_upwards [not_frequently.mp hh,he'] with z hz he
    rw [he]
    exact by_contra fun h => hz ⟨_,abs_pos.mpr h,rfl⟩
  have h : Rel (fun z : BandPoint × ℝ => z.2 = |J (z.1.1.2,z.1.2)|) := by
    have p := Func.fst (E := BandPoint) (F := ℝ)
    exact Func.snd.eq (hj.comp ((Func.snd.comp (Func.fst.comp p)).prod
      (Func.snd.comp p))).abs
  obtain ⟨k,hk⟩ := H.band_witness ha hc h hp
  refine ⟨k,?_⟩
  filter_upwards [on_U (hk.and he')] with n hn
  obtain ⟨_,ht⟩ := hn.exists
  exact ht.mono fun r hr => hr.1.choose_spec.1.trans_eq
    (hr.1.choose_spec.2.trans (congrArg abs hr.2.symm))

lemma floor (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    {G : State → ℝ} (hg : AnalyticAt ℝ G 0) (hp : Preserves F a G)
    (hne : ¬∀ᶠ q in 𝓝 0, G q = 0) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), r^k < |G (graph F a (H.U n) r)| := by
  have ht : AnalyticAt ℝ G (point F a 0) := by rw [point_zero]; exact hg
  exact analytic_floor H ha hc (ht.comp (point_analytic F a)) (fun he => hne (hp he))


end Cut
end System
end STLC3
