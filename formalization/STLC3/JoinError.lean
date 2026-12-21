/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
variable {m : ℕ} {X : System m} {B : Region X} {u : Control m} {T : ℝ} {a b p q : State}

/-- Endpoints of an actual motion for the specified control inside a
common working ball. -/
def Motion (B : X.Region) (u : Control m) (T : ℝ) (a p : State) : Prop :=
  ∃ f, X.Solves u a T f ∧ f T = p ∧ ∀ t ∈ Icc 0 T, ‖f t‖ ≤ B.r

namespace Motion

lemma perturb (h : Motion B u T a p) (h' : Motion B u T b q)
    (hu : Admissible u T) (hT : 0 ≤ T) (ht : T < B.horizon) :
    ‖(p-q)-(a-b)‖ ≤ B.K * (2*‖a-b‖) * T ∧ ‖p-q‖ ≤ 2*‖a-b‖ ∧
      ‖(a-b)-(p-q)‖ ≤ B.K * (2*‖p-q‖) * T := by
  obtain ⟨f,hf,rfl,hfb⟩ := h
  obtain ⟨g,hg,rfl,hgb⟩ := h'
  have h₀ := left_mem_Icc.mpr hT
  have h₁ := right_mem_Icc.mpr hT
  have he {s t : ℝ} (hs : s ∈ Icc 0 T) (ht' : t ∈ Icc 0 T) :=
    hf.flow_increment hg B hu (B.short_lip ht) hfb hgb hs ht'
  have h₃ := hf.compare hg B hu (B.short_lip ht) hfb hgb (D := 0) le_rfl (by simp) h₀ h₁
  simpa only [hf.initial,hg.initial,sub_zero,zero_sub,abs_neg,abs_of_nonneg hT,zero_mul,
    add_zero] using And.intro (he h₀ h₁) (And.intro h₃ (he h₁ h₀))

theorem move_initial (h : Motion B u T a p) (hu : Admissible u T)
    (hT : 0 ≤ T) (ht : T < B.horizon) (hb : ‖b‖ + B.M*T ≤ B.r) :
    ∃ q, Motion B u T b q ∧ ‖(q-p)-(b-a)‖ ≤ B.K * (2*‖b-a‖) * T ∧
      ‖q-p‖ ≤ 2*‖b-a‖ ∧ ‖q‖ ≤ ‖b‖ + B.M*T := by
  obtain ⟨g,hg,hgb⟩ := B.solve hT hu hb (B.short_lip ht)
  have hm : Motion B u T b (g T) := ⟨g,hg,rfl,hgb⟩
  have h₁ := hm.perturb h hu hT ht
  have h₂ := hg.step B hu hgb (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
  rw [hg.initial,sub_zero,abs_of_nonneg hT] at h₂
  exact ⟨_,hm,h₁.1,h₁.2.1,(norm_le_norm_sub_add _ b).trans (by linarith)⟩

theorem move_final (h : Motion B u T a p) (hu : Admissible u T)
    (hT : 0 ≤ T) (ht : T < B.horizon) (hq : ‖q‖ + B.M*T ≤ B.r) :
    ∃ b, Motion B u T b q ∧ ‖(b-a)-(q-p)‖ ≤ B.K * (2*‖q-p‖) * T := by
  obtain ⟨g,hg,hge,hgb⟩ := B.solve_at hu (right_mem_Icc.mpr hT) hq (B.short_lip ht)
  have hm : Motion B u T (g 0) q := ⟨g,hg,hge,hgb⟩
  exact ⟨_,hm,(hm.perturb h hu hT ht).2.2⟩

end Motion

/-- The original two words travel from opposite ends of a proposed test.
Move the first initial point and compute the second leg backwards from the
new join. No extension of a germ outside the working balls occurs. -/
theorem join_shift {C : Region X.opposite} {v : Control m} {S : ℝ} {z : State}
    (h : Motion B u T a p) (h' : Motion C v S b q) (hu : Admissible u T)
    (hv : Admissible v S) (hT : 0 ≤ T) (hS : 0 ≤ S) (ht : T < B.horizon)
    (hs : S < C.horizon) (hz : ‖z‖ + B.M*T ≤ B.r)
    (hjoin : ‖z‖ + B.M*T + C.M*S ≤ C.r) :
    ∃ r y, Motion B u T z r ∧ Motion C v S y r ∧
      ‖(y-b) - ((p-q) + (z-a))‖ ≤
        B.K * (2*‖z-a‖) * T + C.K * (2*(2*‖z-a‖ + ‖p-q‖)) * S := by
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := h.move_initial hu hT ht hz
  obtain ⟨y,hy,h₄⟩ := h'.move_final hv hS hs ((add_le_add h₃ le_rfl).trans hjoin)
  refine ⟨r,y,hr,hy,?_⟩
  have h₅ : ‖r-q‖ ≤ 2*‖z-a‖ + ‖p-q‖ := by
    rw [show r-q = (r-p)+(p-q) by abel]
    exact (norm_add_le _ _).trans (add_le_add h₂ le_rfl)
  rw [show (y-b)-((p-q)+(z-a)) = ((r-p)-(z-a)) + ((y-b)-(r-q)) by abel]
  refine (norm_add_le _ _).trans (add_le_add h₁ (h₄.trans ?_))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₅ (by norm_num)) C.Kpos.le) hS

end System

namespace PriceData
variable {m : ℕ} {X : System m} {D : PriceData X} {s : State × ℝ} {w : Plan m}

lemma motion (D : PriceData X) (hs : s ∈ D.S) (hp : w.Positive) (ht : w.time ≤ D.T) :
    X.Motion D.B (w.schedule.play ()).val w.time s.1 (w.finish X s.1) :=
  D.chart.valid hp (ht.trans D.small)
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ht D.B.Mpos.le)).trans (D.size s hs))

end PriceData
end STLC3
