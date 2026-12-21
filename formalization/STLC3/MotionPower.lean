/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionRescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Average Tame Tame.Radius RayHeight
variable {ι : Type} [Fintype ι] {m : ℕ} {v : ι → Input m}
  {a : Coeff ι} {w : Signal m} {X : System m}
  {f : ℝ → State} {p : PathSpace} {d : ℕ} {s r t C K : ℝ}

variable {c : ι → ℝ → ℝ}

lemma euler_power {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F G : ℝ → E}
    (hd : 0 < d) (hf : one.Tuple F) (he : ∀ᶠ s in 𝓝[>] (0:ℝ), F (s^d) = G s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), radial G s = (d:ℝ) • radial F (s^d) := by
  filter_upwards [right_open he,(powers hd).eventually (regular.analytic hf)] with s hh ht
  have hu : (F ∘ fun s => s^d) =ᶠ[𝓝 s] G := hh
  have hi := ht.differentiableAt.hasDerivAt.scomp_of_eq s (hasDerivAt_pow d s) rfl
  rw [radial,radial,← hu.deriv_eq,hi.deriv,smul_smul,smul_smul,
    mul_left_comm,← pow_succ',Nat.sub_add_cancel hd]

/-- Densities in the Euler parameter. Their ordinary counterparts are
divided by the parameter and need not be bounded. -/
structure Weighted (X : System m) (v : ι → Input m) (f : ℝ → State)
    (c : ι → ℝ → ℝ) : Prop where
  known : one.Tuple f
  zero : Tendsto f (𝓝[>] 0) (𝓝 0)
  tame : ∀ i, one.known (c i)
  small : ∀ i, Tendsto (c i) (𝓝[>] 0) (𝓝 0)
  equation : ∀ᶠ s in 𝓝[>] (0:ℝ), (∀ i, 0 ≤ c i s) ∧
    radial f s = ∑ i, c i s • X.velocity (v i) (f s)

lemma Weighted.analytic (H : Weighted X v f c) :
    ∃ (d : ℕ) (q : ℝ → State) (a : ι → ℝ → ℝ), 0 < d ∧ AnalyticAt ℝ q 0 ∧ q 0 = 0 ∧
      (∀ i, AnalyticAt ℝ (a i) 0) ∧ (∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = q s) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), (∀ i, 0 ≤ a i s) ∧
        HasDerivAt q (∑ i, a i s • X.velocity (v i) (q s)) s := by
  let b := fun s i => c i s
  have hb : one.Tuple b := one.pi H.tame
  have h₀ : Tendsto b (𝓝[>] 0) (𝓝 0) := tendsto_pi_nhds.mpr H.small
  obtain ⟨d,hd,G,hG,hg,he⟩ := tuple_reparam (H.known.prod hb) (H.zero.prodMk_nhds h₀)
  let q := fun s => (G s).1
  let p := fun i s => (G s).2 i
  let a := fun i s => (d:ℝ)*dslope (p i) 0 s
  have hq : AnalyticAt ℝ q 0 := (analytic_fst _).comp hG
  have hp (i) : AnalyticAt ℝ (p i) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt _).comp
      ((analytic_snd _).comp hG)
  have h₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = q s :=
    he.mono fun _ h => congrArg Prod.fst h
  refine ⟨d,q,a,hd,hq,by simp [q,hg],fun i => analyticAt_const.fun_mul ((hp i).dslope 0),h₁,?_⟩
  filter_upwards [euler_power hd H.known h₁,(powers hd).eventually H.equation,he,h₁,
    hq.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with s hr hv hs hs' ha ht
  change 0 < s at ht
  have h (i) : a i s = (d:ℝ)*(c i (s^d)/s) := by
    have h₀ : p i s = c i (s^d) := congrArg (fun p => p.2 i) hs.symm
    rw [show a i s = (d:ℝ)*dslope (p i) 0 s from rfl,dslope_of_ne _ ht.ne',slope_def_field,
      h₀,show p i 0 = 0 by simp [p,hg],sub_zero,sub_zero]
  refine ⟨fun i => by rw [h i]; exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hv.1 i) ht.le),
    ?_⟩
  have hm : deriv q s = ∑ i, a i s • X.velocity (v i) (q s) := by
    apply (smul_right_injective State ht.ne')
    dsimp only
    change radial q s = _
    rw [hr,hv.2,hs',Finset.smul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul,smul_smul,h i,mul_left_comm s,mul_div_cancel₀ _ ht.ne']
  exact hm ▸ ha.differentiableAt.hasDerivAt

theorem Weighted.realize (H : Weighted X v f c) (hv : ∀ i, InCube (v i)) :
    ∃ (d : ℕ) (C : ℝ) (q : ℝ → State), 0 < d ∧ 0 < C ∧ AnalyticAt ℝ q 0 ∧ q 0 = 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = q s ∧ q s ∈ X.reachable (C*s) := by
  obtain ⟨d,q,a,hd,hq,hz,ha,he,h⟩ := H.analytic
  obtain ⟨C,hC,hC'⟩ := analytic_follow hv hq hz ha h
  exact ⟨d,C,q,hd,hC,hq,hz,he.and hC'⟩

end Motion
end STLC3
