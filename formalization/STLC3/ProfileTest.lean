/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileSegment
public import STLC3.RouteFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


lemma FiniteTest.norm_eq {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x : G → H} {y : G → ℝ}
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0) :
    FiniteTest (fun z => ‖x z‖ = y z) := by
  apply ((le (analyticAt_const (v := 0)) hy).and
    (eq (analytic_sqnorm hx) (hy.fun_pow 2))).congr
  exact Eventually.of_forall (fun z => ⟨fun h => (sq_eq_sq₀ (norm_nonneg _) h.1).mp h.2,
    fun h => ⟨(norm_nonneg _).trans_eq h,by rw [h]⟩⟩)

namespace Motion
namespace Profile

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {v : ι → Input m} {X : System m} {p : E} {K : Set E}
    {f g : ι → E × ℝ → ℝ}

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : G → E} {b l ρ d : G → ℝ} {x : G → State} {z : G}

def move (hv : ∀ i, InCube (v i)) (X : System m) (f g : ι → E × ℝ → ℝ)
    (p : E) (b l : ℝ) (x : State) : State :=
  endpoint hv X (free f g p b l,x)

lemma move_analytic (hv : ∀ i, InCube (v i)) (X : System m)
    (hf : Regular f (u z)) (hg : Regular g (u z)) (hu : AnalyticAt ℝ u z)
    (hb : AnalyticAt ℝ b z) (hl : AnalyticAt ℝ l z) (hx : AnalyticAt ℝ x z)
    (hl₀ : l z = 0) (hx₀ : x z = 0) :
    AnalyticAt ℝ (fun y => move hv X f g (u y) (b y) (l y) (x y)) z :=
  (endpoint_analytic hv X).comp_of_eq ((free_analytic hf hg hu hb hl).prod hx)
    (by simp [free,hl₀,hx₀,Prod.zero_eq_mk])

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma move_zero (hv : ∀ i, InCube (v i)) (X : System m) (f g : ι → E × ℝ → ℝ) (p : E)
    (b : ℝ) : move hv X f g p b 0 0 = 0 := by
  simpa only [move,free,zero_smul,Prod.zero_eq_mk] using endpoint_zero hv X

theorem family (hv : ∀ i, InCube (v i)) (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ)
    (hf : Regular f (u 0)) (hg : Regular g (u 0)) (hu : AnalyticAt ℝ u 0)
    (hb : AnalyticAt ℝ b 0) (hl : AnalyticAt ℝ l 0) (hx : AnalyticAt ℝ x 0)
    (hl₀ : l 0 = 0) (hx₀ : x 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ X.RouteFamily L R (fun z => 0 ≤ b z ∧ 0 ≤ l z)
      x (fun z => move hv X f g (u z) (b z) (l z) (x z)) (fun z => C*l z) (fun _ => 0) := by
  let B := fun z => square f (u z) + b z • square g (u z)
  have ha : AnalyticAt ℝ B 0 :=
    (hf.analytic.comp hu).fun_add (hb.fun_smul (hg.analytic.comp hu))
  let C := (Fintype.card ι:ℝ)*(‖B 0‖+1)+1
  refine ⟨C,by unfold C; positivity,(FiniteTest.le analyticAt_const hb).and
    (FiniteTest.le analyticAt_const hl),analyticAt_const.fun_mul hl,by simp [hl₀],
    analyticAt_const,rfl,?_⟩
  have ht := ((free_analytic hf hg hu hb hl).prod hx).continuousAt.tendsto
  have ht' : Tendsto (fun z => (free f g (u z) (b z) (l z),x z)) (𝓝 0) (𝓝 0) := by
    simpa only [hl₀,hx₀,show free f g (u 0) (b 0) 0 = 0 by simp [free],Prod.zero_eq_mk] using ht
  filter_upwards [ht'.eventually (route hv X L R),ha.continuousAt.norm.tendsto.eventually_le_const
    (show ‖B 0‖ < ‖B 0‖+1 by linarith)] with z hz hB hp
  obtain ⟨t,ht,hr⟩ := hz (free_nonnegative hp.1 hp.2)
  refine ⟨t,ht.trans ?_,hr⟩
  change (Fintype.card ι:ℝ)*‖l z • B z‖ ≤ C * l z
  rw [norm_smul,Real.norm_of_nonneg hp.2,mul_comm (l z),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.2
  exact (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)


/-- The original cap can be restored by adjoining one real variable for
the norm. It is imposed by a finite sign test, also at a zero source. -/
theorem capped_family (hv : ∀ i, InCube (v i)) (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ)
    (hf : Regular f (u 0)) (hg : Regular g (u 0)) (hu : AnalyticAt ℝ u 0)
    (hρ : AnalyticAt ℝ ρ 0) (hd : AnalyticAt ℝ d 0) (hl : AnalyticAt ℝ l 0)
    (hx : AnalyticAt ℝ x 0) (hl₀ : l 0 = 0) (hx₀ : x 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ X.RouteFamily L R
      (fun z => ‖x z‖ = d z ∧ |ρ z| ≤ 1 ∧ 0 ≤ l z)
      x (fun z => move hv X f g (u z) (ρ z^2*d z) (l z) (x z))
      (fun z => C*l z) (fun _ => 0) := by
  obtain ⟨C,hC,h⟩ := family hv X L R hf hg hu ((hρ.fun_pow 2).fun_mul hd) hl hx hl₀ hx₀
  have ht : FiniteTest (fun z => |ρ z| ≤ 1) := by
    simpa only [Real.norm_eq_abs] using FiniteTest.norm_le hρ (analyticAt_const (v := (1:ℝ)))
  refine ⟨C,hC,(FiniteTest.norm_eq hx hd).and (ht.and (FiniteTest.le analyticAt_const hl)),
    h.time,h.time_zero,h.mass,h.mass_zero,?_⟩
  filter_upwards [h.actual] with z hz hp
  exact hz ⟨mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans_eq hp.1),hp.2.2⟩

end Profile
end Motion
end STLC3
