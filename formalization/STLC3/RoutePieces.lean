/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Route
public import STLC3.Reverse
public import STLC3.WordTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System

variable {m : ℕ} {X : System m} {L : State →L[ℝ] ℝ} {T d R ε : ℝ}
    {a b w : State} {p : ℝ → State}

namespace Route

lemma instant (h : ‖w‖ ≤ R*L w) (hd : 0 ≤ L w) (he : ‖b-a-w‖ ≤ ε) :
    X.Route L R a b 0 (L w) ε := by
  have he' := (norm_nonneg _).trans he
  refine ⟨Signal.still m,fun _ => a,w,le_rfl,hd,he',IntervalIntegrable.refl,rfl,h,?_,?_,?_⟩
  · simpa [defect] using he
  · intro t ht
    have ht' := le_antisymm ht.2 ht.1
    simp only [ht',defect,intervalIntegral.integral_same,sub_self,norm_zero]
    exact add_nonneg ((norm_nonneg _).trans h) he'
  · intro t ht
    have ht' := le_antisymm ht.2 ht.1
    simp only [ht',defect,intervalIntegral.integral_same,sub_self,sub_zero]
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (b-a) w 0
    rw [sub_zero,sub_zero] at h₁
    exact h₁.trans ((add_le_add he h).trans_eq (add_comm _ _))

lemma jump (h : ‖b-a‖ ≤ R*L (b-a)) (hd : 0 ≤ L (b-a)) :
    X.Route L R a b 0 (L (b-a)) 0 := instant h hd (by simp)

lemma error (h : ‖b-a‖ ≤ ε) : X.Route L R a b 0 0 ε := by
  simpa using instant (X := X) (L := L) (R := R) (w := 0) (a := a) (b := b)
    (ε := ε) (by simp) (by simp) (by simpa using h)

lemma refl (a : State) : X.Route L R a a 0 0 0 := error (by simp)

theorem motion {u : Control m} (B : X.Region) (ht : 0 ≤ T)
    (hu : Admissible u T) (hp : X.Solves u a T p) (he : p T = b)
    (hb : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ B.r) : X.Route L R a b T 0 0 := by
  obtain ⟨v,hv⟩ := hu.signal
  have h := hp.change_control hv
  have hv' := v.admissible T
  have heq (t) (ht' : t ∈ Icc 0 T) : X.defect v p a (p t) t = 0 := by
    rw [defect,← h.integral B hv' hb (left_mem_Icc.mpr ht) ht',h.initial,sub_self]
  subst b
  have ht' := heq T (right_mem_Icc.mpr ht)
  refine ⟨v,p,0,ht,le_rfl,le_rfl,B.integrable ht hv' h.continuousOn hb,map_zero _,?_,?_,?_,?_⟩
  · simp
  · simp [ht']
  · intro t hh
    simp [heq t hh]
  · intro t hh
    simp [ht',heq t hh]

theorem reachable (ht : T < X.region.horizon) (h : b ∈ X.reachable T) :
    ∃ t ≤ T, X.Route L R 0 b t 0 0 := by
  obtain ⟨t,ht₀,ht',u,q,hu,hq,he⟩ := h
  exact ⟨t,ht',motion X.region ht₀ hu hq he (fun z hz =>
    (hq.stays X.region hu (X.region.zero_small (ht'.trans_lt ht)) z hz).le)⟩

theorem word {E : Type*} (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {w : Word m E} {x : E} {a : State},
      w.Positive x → w.time x ≤ δ → ‖a‖ + X.region.M*w.time x ≤ δ →
        X.Route L R a (X.run w x a) (w.time x) 0 0 := by
  obtain ⟨δ,hδ,h⟩ := run_solves (E := E) X.region
  refine ⟨δ,hδ,?_⟩
  intro w x a hp ht ha
  obtain ⟨q,hq,he,hb⟩ := h hp ht ha
  exact motion X.region hp.time_nonneg ((w.play x).admissible _) hq he hb

end Route

open intervalIntegral

theorem Route.reflect (h : X.Route L R a b T d ε) :
    X.opposite.Route (-L) R b a T d ε := by
  obtain ⟨u,p,w,h⟩ := h
  let v : Signal m := ⟨fun t => u (T-t),u.measurable.comp (measurable_id.const_sub T),
    fun _ => u.cube _⟩
  let q := fun t => p (T-t)
  let f := fun t => X.velocity (u t) (p t)
  have he (t) : X.opposite.velocity (v t) (q t) = -f (T-t) := opposite_velocity _ _ _
  have hd (z : State) (t : ℝ) (ht : t ∈ Icc 0 T) :
      X.opposite.defect v q b z t = X.defect u p a z (T-t) - X.defect u p a b T := by
    have hr := reflected_interval T ht
    have he' := integral_add_adjacent_intervals
      (subinterval h.int (left_mem_Icc.mpr h.duration) hr)
      (subinterval h.int hr (right_mem_Icc.mpr h.duration))
    unfold defect
    simp only [he,intervalIntegral.integral_neg]
    rw [integral_comp_sub_left f,sub_zero,← he']
    unfold f
    abel
  have hf : X.opposite.defect v q b a T = -X.defect u p a b T := by
    rw [hd a _ (right_mem_Icc.mpr h.duration),sub_self]
    simp [defect]
  refine ⟨v,q,-w,h.duration,h.mass,h.error,?_,by simp [h.height],by rw [norm_neg]; exact h.cone,?_,?_,?_⟩
  · simp only [he]
    have h₁ := (h.int.comp_sub_left T).symm.neg
    rw [sub_zero,sub_self] at h₁
    exact h₁
  · rw [hf,neg_sub_neg,norm_sub_rev]
    exact h.finish
  · intro t ht
    rw [hd _ _ ht,norm_sub_rev]
    exact h.after _ (reflected_interval T ht)
  · intro t ht
    rw [hf,hd _ _ ht,show ∀ x y : State, -x - (y-x) = -y from fun x y => by abel,norm_neg]
    exact h.before _ (reflected_interval T ht)

end System
end STLC3
