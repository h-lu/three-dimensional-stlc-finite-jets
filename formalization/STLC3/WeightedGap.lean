/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LiftLaunch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open STLC3.System
variable {m : ℕ} {X : System m} {F : Frame} {a c t δ : ℝ} {B : X.Region}
    {b : ℝ≥0} {M N : System.Move} {n k : ℕ} {S U : Set (State × ℝ)}
    {x y : State} {p : Plane} {s r : State × ℝ} {w u v : Plan m}
    {D : PriceData X} {J : PriceData X.opposite}

namespace System.Move

/-- All plans of bounded length, with pauses if fewer slots are used. -/
def Lists (M : Move) (X : System m) (n : ℕ) :=
  ∀ ⦃B : X.Region⦄ ⦃δ : ℝ⦄ ⦃w : Plan m⦄ ⦃x : State⦄, w.Fits B δ x → w.length ≤ n →
    ∀ t ∈ Icc w.time δ, M (t,x,w.finish X x)

lemma lists (h : ∀ z, ordinary X z → M z) (n : ℕ) : (M.many n).Lists X n := by
  intro B δ w x hw hn t ht
  have hi : M.Includes X δ := fun _ _ hh => h _ hh
  have hp := hi.plan hw ht.1 ht.2 hw.size
  have hh : M (t,x,x) := h _ ⟨default,0,left_mem_Icc.mpr
    (hw.pos.time_nonneg.trans ht.1),hw.chart.zero _ hw.start⟩
  induction n,hn using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => exact ⟨x,hh,ih⟩

lemma Lists.apply (h : M.Lists X n) (hs : s ∈ D.S) (hw : w.Positive)
    (hn : w.length ≤ n) (ht : w.time ≤ t) (ht' : t ≤ D.T) :
    M (t,s.1,w.finish X s.1) :=
  h (D.fits hs hw (ht.trans ht')) hn _ ⟨ht,ht'.trans D.small⟩

lemma Lists.hold (h : M.Lists X n) (hs : s ∈ D.S) : M (D.T,s.1,s.1) :=
  h.apply hs Plan.pos_nil (Nat.zero_le _) D.pos.le le_rfl

end System.Move

namespace Frame

def Comparison (F : Frame) (a c t : ℝ) (S U : Set (State × ℝ)) (M N : Move) :=
  ∀ s ∈ S, ∀ r ∈ U, ∀ x y, M (t,s.1,x) → N (t,r.1,y) →
    F.gain a x y ≤ -(c*(s.2+r.2))

namespace Comparison
variable (h : F.Comparison a c t S U M N)
include h

lemma flip : F.flip.Comparison a c t U S N M := by
  intro r hr s hs y x hy hx
  rw [gain,flip_Z,flip_Z,flip_P,flip_P,neg_sub_neg,norm_sub_rev,add_comm]
  exact h _ hs _ hr _ _ hx hy

lemma protect (hm : M.Lists X n) (hn : N.Lists X.opposite k)
    (hd : D.S ⊆ S) (hj : J.S ⊆ U) (ht : D.T = t) (ht' : J.T = t)
    (hl : D.L.length ≤ n) (hc : 0 ≤ c) :
    D.Protected F a (Prod.fst '' J.S) := by
  rintro s hs w hw hp hw' _ ⟨r,hr,rfl⟩
  have hx := hm.apply hs hp (hw.trans hl) hw' le_rfl
  have hy := hn.hold hr
  rw [ht] at hx
  rw [ht'] at hy
  exact (h _ (hd hs) _ (hj hr) _ _ hx hy).trans
    (neg_nonpos.mpr (mul_nonneg hc (add_nonneg (D.weights _ hs) (J.weights _ hr))))

lemma separated (hm : M.Lists X n) (hn : N.Lists X.opposite k)
    (hd : D.S ⊆ S) (hj : J.S ⊆ U) (ht : D.T = t) (ht' : J.T = t)
    (hl : D.L.length ≤ n) (hl' : J.L.length ≤ k)
    (ha : 0 ≤ a) (hb : a ≤ (b:ℝ)/2) : F.Separated D J b (min (b/2:ℝ) c) := by
  rintro p _ ⟨s,hs,w,hw,hp,hw',rfl⟩ _ ⟨r,hr,v,hv,hq,hv',rfl⟩
  rw [← hw] at hl
  rw [← hv] at hl'
  simp only [Plan.layout,List.length_map] at hl hl'
  have hx := hm.apply hs hp hl hw' le_rfl
  have hy := hn.apply hr hq hl' hv' le_rfl
  rw [ht] at hx
  rw [ht'] at hy
  have hh := h _ (hd hs) _ (hj hr) _ _ hx hy
  have hu := F.projected_dist (w.finish X s.1) (v.finish X.opposite r.1) p
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right ((b:ℝ)/2) c)
    (add_nonneg (D.weights _ hs) (J.weights _ hr))
  simp only [planeDist,Plan.record,mul_add]
  unfold gain at hh
  have h₃ := mul_le_mul_of_nonneg_right (min_le_left ((b:ℝ)/2) c)
    (add_nonneg (norm_nonneg (p-F.P (w.finish X s.1))) (norm_nonneg (p-F.P (v.finish X.opposite r.1))))
  linarith only [hh,h₂,h₃,mul_le_mul hb hu (norm_nonneg _) (ha.trans hb)]

end Comparison
end Frame

end STLC3
