/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RootTests
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial

variable {ι : Type*} {a b y : ℝ} {p : ℝ[X]}

/-- In a gap of the real root set, Rolle's theorem supplies one sample
where every polynomial dividing p has the same sign as at y. -/
lemma gap_sample (hp : p ≠ 0) (ha : p.eval a = 0) (hb : p.eval b = 0)
    (hy : y ∈ Ioo a b) (hn : p.eval y ≠ 0) :
    ∃ t ∈ Ioo a b, (derivative p).eval t = 0 ∧
      ∀ q : ℝ[X], q ∣ p → SignType.sign (q.eval t) = SignType.sign (q.eval y) := by
  let s := p.roots.toFinset
  have hs (u : ℝ) : u ∈ s ↔ p.eval u = 0 := Multiset.mem_toFinset.trans (mem_roots hp)
  have ha' : a ∈ s.filter (· < y) := Finset.mem_filter.mpr ⟨(hs a).mpr ha,hy.1⟩
  have hb' : b ∈ s.filter (y < ·) := Finset.mem_filter.mpr ⟨(hs b).mpr hb,hy.2⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image _ id ⟨a,ha'⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image _ id ⟨b,hb'⟩
  obtain ⟨hur,huy⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvr,hyv⟩ := Finset.mem_filter.mp hv
  have hzero : ∀ x ∈ Ioo u v, p.eval x ≠ 0 := by
    intro x hx he
    rcases lt_trichotomy x y with h|h|h
    · exact hx.1.not_ge (hmax x (Finset.mem_filter.mpr ⟨(hs x).mpr he,h⟩))
    · exact hn (h ▸ he)
    · exact hx.2.not_ge (hmin x (Finset.mem_filter.mpr ⟨(hs x).mpr he,h⟩))
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_zero (huy.trans hyv) p.continuousOn
    (((hs u).mp hur).trans ((hs v).mp hvr).symm)
  rw [p.deriv] at he
  refine ⟨t,⟨lt_of_le_of_lt (hmax a ha') ht.1,lt_of_lt_of_le ht.2 (hmin b hb')⟩,he,?_⟩
  rintro q ⟨r,hr⟩
  apply isPreconnected_Ioo.sign_eq_of_continuousOn q.continuousOn _ ht ⟨huy,hyv⟩
  intro x hx h
  exact hzero x hx (by rw [hr,eval_mul,h,zero_mul])

def envelope (a b : ℝ) (g : ι → ℝ[X]) (s : Finset ι) :=
  (X-C a) * (X-C b) * ∏ i ∈ s, g i

lemma envelope_spec {g : ι → ℝ[X]} {s : Finset ι} (hs : ∀ i, i ∈ s ↔ g i ≠ 0) :
    let q := envelope a b g s
    q * derivative q ≠ 0 ∧ ∀ y ∈ Ioo a b, ∃ t ∈ Ioo a b,
      (q * derivative q).eval t = 0 ∧ ∀ i, SignType.sign ((g i).eval t) =
        SignType.sign ((g i).eval y) := by
  intro q
  have hq : q ≠ 0 := mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b))
    (Finset.prod_ne_zero_iff.mpr (fun i hi => (hs i).mp hi))
  have ha : q.eval a = 0 := by simp [q,envelope]
  have hb : q.eval b = 0 := by simp [q,envelope]
  have hd : derivative q ≠ 0 := by
    intro h
    have hc := eq_C_of_derivative_eq_zero h
    rw [hc,eval_C] at ha
    exact hq (hc.trans (by rw [ha,map_zero]))
  refine ⟨mul_ne_zero hq hd,?_⟩
  intro y hy
  by_cases h : q.eval y = 0
  · exact ⟨y,hy,by simp only [eval_mul,h,zero_mul],fun _ => rfl⟩
  obtain ⟨t,ht,he,hg⟩ := gap_sample hq ha hb hy h
  refine ⟨t,ht,by simp only [eval_mul,he,mul_zero],?_⟩
  intro i
  by_cases hi : g i = 0
  · simp [hi]
  exact hg _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem g ((hs i).mpr hi)) _)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter E} [Finite ι] {g : ι → E → ℝ[X]}

lemma Stable.active (h : Stable l) (hg : ∀ i, Family (g i)) :
    ∃ s : Finset ι, ∀ᶠ x in l, ∀ i, i ∈ s ↔ g i x ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  have aux (i : ι) : ∃ b : Prop, ∀ᶠ x in l, b ↔ g i x ≠ 0 := by
    rcases h.degree (hg i) with hz|⟨d,hd⟩
    · exact ⟨False,hz.mono (fun x hx => by simp [hx])⟩
    exact ⟨True,hd.mono (fun x hx => iff_of_true trivial hx.1)⟩
  choose b hb using aux
  refine ⟨Finset.univ.filter b,?_⟩
  simpa using eventually_all.mpr hb

/-- Uniform sample polynomial for existential sign tests. -/
theorem Stable.samples (h : Stable l) (a b : ℝ) (hg : ∀ i, Family (g i)) :
    ∃ p : E → ℝ[X], Family p ∧ ∀ᶠ x in l, p x ≠ 0 ∧
      ∀ y ∈ Ioo a b, ∃ t ∈ Ioo a b, (p x).eval t = 0 ∧
        ∀ i, SignType.sign ((g i x).eval t) = SignType.sign ((g i x).eval y) := by
  obtain ⟨s,hs⟩ := h.active hg
  let q := fun x => envelope a b (fun i => g i x) s
  have hq : Family q := (Family.const _).mul (Family.prod s g (fun i _ => hg i))
  exact ⟨_,hq.mul hq.deriv,hs.mono (fun x hx => envelope_spec hx)⟩

theorem Stable.pattern (h : Stable l) (hab : a < b) (hg : ∀ i, Family (g i))
    (σ : ι → SignType) :
    Fixed l (fun x => ∃ y ∈ Ioo a b, ∀ i, SignType.sign ((g i x).eval y) = σ i) := by
  obtain ⟨p,hp,hs⟩ := h.samples a b hg
  refine (h.root_pattern hab hp (hs.mono (fun _ hx => hx.1)) hg σ).congr ?_
  filter_upwards [hs] with x hx
  apply propext
  constructor
  · rintro ⟨y,hy,_,he⟩
    exact ⟨y,hy,he⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨t,ht,hz,hs⟩ := hx.2 y hy
    exact ⟨t,ht,hz,fun i => (hs i).trans (he i)⟩

end Sturm
end STLC3
