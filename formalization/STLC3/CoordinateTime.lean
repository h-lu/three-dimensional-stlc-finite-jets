/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

lemma Chart.moves {s : ℝ} {p : ℝ → State} {x z : ℝ → ℝ} (ht : 0 < x s)
    (ha : a ∈ Icc 0 (2*x s)) (hz : |z s| ≤ G.C*x s)
    (hr : Rates X i j G.Y G.I G.k G.ρ (x s) a (z s))
    (hv : Position.Range G.k (x s) 0 (2*x s) G.C G.M)
    (he : p s = G.I (x s,a,z s))
    (hd : HasDerivAt x (rate X j G.Y.T (p s)) s)
    (hf : HasDerivAt z (rate X j G.Y.Z (p s)) s)
    (hh : HasDerivAt (height H) (speed H (x s)) (x s))
    (hl : Position.row G.k (x s) (H (x s)) a < speed H (x s)) :
    Traverse.Moves x z (height H) G.ρ G.C s := by
  rw [he] at hd hf
  obtain ⟨d,hρ,h₁⟩ := hr.clock
  refine ⟨_,_,_,_,hr.time,?_,h₁,hd,hf,hh,hρ.comp s hd,?_⟩
  · rw [hr.slope,abs_mul,abs_of_pos hr.time]
    apply mul_lt_mul_of_pos_right _ hr.time
    refine (hv.bound _ ?_ _ ha).trans_lt hv.strip
    apply abs_le.mp
    rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  · intro h
    have hw : z s / x s = H (x s) := (div_eq_iff ht.ne').mpr (h.trans (mul_comm _ _))
    rw [hr.slope,hw]
    exact mul_lt_mul_of_pos_right hl hr.time

lemma Chart.time_step : ∀ᶠ D in 𝓝[>] (0:ℝ), ∀ H : ℝ → ℝ, FiniteGerm H →
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ t ∈ Ioo 0 T, ∀ a : ℝ, 0 ≤ a →
    (∀ r ∈ Icc t T, a ≤ 2*r ∧ Position.row G.k r (H r) a < speed H r) →
    ∀ z : ℝ, |z| ≤ G.C*t → z ≤ height H t →
    ∃ s ∈ Ioc 0 D, ∃ w : ℝ, |w| ≤ G.C*T ∧ w < height H T ∧
      flow X j (G.I (t,a,z)) s = G.I (T,a,w) := by
  filter_upwards [G.segment,self_mem_nhdsWithin] with D hD hd H hH
  change 0 < D at hd
  filter_upwards [Motion.short_ioc hD,Motion.short_ioc G.rates,
      Motion.short_ioc G.strip.valid,Motion.short_ioc hH.velocity,Motion.short_ioc
        (G.positive.and (G.vanish.eventually (gt_mem_nhds hd)))]
    with T hs hr hv hh hρ t ht a ha hgate z hz hlow
  have hsub : Icc t T ⊆ Ioc 0 T := fun _ h => ⟨ht.1.trans_le h.1,h.2⟩
  have hind (u) (hu : u ∈ Icc t T) : a ∈ Icc 0 (2*u) := ⟨ha,(hgate u hu).1⟩
  let p := flow X j (G.I (t,a,z))
  let x := G.Y.T ∘ p
  let y := G.Y.Z ∘ p
  let e := fun w : ℝ × ℝ => G.I (w.1,a,w.2)
  have ht₀ : t ∈ Icc t T := ⟨le_rfl,ht.2.le⟩
  have hseg := hs t (hsub ht₀) a (hind t ht₀) z hz
  have hsec (w) (hw : w ∈ Traverse.wedge t T G.C (height H)) :=
    hr w.1 (hsub hw.1) a (hind w.1 hw.1) w.2 hw.2.1
  obtain ⟨htx,ha₀,hz₀⟩ := (hr t (hsub ht₀) a (hind t ht₀) z hz).sectionAt.coords
  have hp₀ : p 0 = G.I (t,a,z) := hseg.start _
  have hy : y 0 = z := (congrArg G.Y.Z hp₀).trans hz₀
  refine Traverse.across (L := e) (p := p) (x := x) (z := y) (ρ := G.ρ)
    (H := height H) hd ht.2 ?_
    (fun u hu => (hh u (hsub hu)).continuousAt.continuousWithinAt)
    (fun s hs => (hseg.right s hs).motion.continuousAt.continuousWithinAt)
    (fun s hs => (hseg.right s hs).time.continuousAt.continuousWithinAt)
    (fun s hs => (hseg.right s hs).height.continuousAt.continuousWithinAt)
    (by rw [hy]; exact hp₀) ((congrArg G.Y.T hp₀).trans htx)
    (by rwa [hy]) (by rwa [hy]) (fun u hu =>
      ⟨(hρ u (hsub hu)).1.le,(hρ u (hsub hu)).2⟩) ?_
  · intro w hw
    exact ((hsec w hw).sectionAt.analytic.continuousAt.comp
      (f := fun r : ℝ × ℝ => (r.1,a,r.2))
      (continuousAt_fst.prodMk_nhds (continuousAt_const.prodMk_nhds continuousAt_snd))).continuousWithinAt
  intro s hs hw he
  have Hs := hsec _ hw
  have hl := hseg.right s hs
  have hu := hsub hw.1
  refine ⟨?_,G.moves hu.1 (hind _ hw.1) hw.2.1 Hs (hv _ hu) (p := p) he hl.time hl.height
    (hh _ hu) (hgate _ hw.1).2⟩
  have hp : Tendsto p (𝓝 s) (𝓝 (e (x s,y s))) := by rw [← he]; exact hl.motion.continuousAt
  filter_upwards [hp.eventually Hs.sectionAt.inverse,hseg.fixed s hs] with r hi hf
  change G.I (x r,G.Y.A (p r),y r) = p r at hi
  rw [hf.2.2.trans ha₀] at hi
  exact hi.symm

end MonotoneChart
end STLC3
