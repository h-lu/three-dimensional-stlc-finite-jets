/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AffineWindow

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t z w : α → ℝ}

open Polynomial Companion Sturm

variable {d : ℕ}

lemma Window.lower (h : Window K t z) (hi : Immediate K t) {c : α → Coeff (d+1)}
    (hc : ∀ i, K.known (fun x => c x i)) :
    ∃ k < d+1, ∃ (g : α → Coeff k) (a w u : α → ℝ), Window K t w ∧
      (∀ i, K.known (fun x => g x i)) ∧ K.known a ∧ Form K w u ∧
      (∃ r : ℝ, r ≠ 0 ∧ Tendsto u l (𝓝 r)) ∧
      ∀ᶠ x in l, poly (c x) (z x) = a x * u x * poly (g x) (w x) := by
  let := K.proper
  let m := fun x => monicPoly (c x)
  let v := fun x => -(m x).coeff d / (d+1:ℝ)
  have hv : K.known v := K.div (K.neg (known_monic hc d)) (K.const _)
  let r := fun x => taylor (v x) (m x)
  have hd (x) : (r x).natDegree = d+1 := by simp [r,m]
  have ht (x) : (r x).coeff (d+1) = 1 := by
    rw [← hd x,coeff_natDegree,leadingCoeff_taylor]
    exact (monic_monic _).leadingCoeff
  have hz (x) : (r x).coeff d = 0 := by
    dsimp only [r]
    rw [taylor_penultimate _ (degree_monic (c x)) (monic_monic _) _,show
      v x * (d+1:ℝ) = -(m x).coeff d from div_mul_cancel₀ _ (by positivity),add_neg_cancel]
  obtain ⟨s,b,hs,hp,hb,hl⟩ := h.immediate hi hv
  let w := fun x => (z x - v x)/s x - b
  have hw : Window K t w := h.change hv hs hp hl
  let a := fun (i : Fin (d+2)) x => (r x).coeff i * s x ^ i.val
  have ha (i) : K.known (a i) := K.mul (known_shift hc hv _) (K.pow hs _)
  rcases K.normalize ha with h₀|⟨j,q,hn,hq,hq'⟩
  · obtain ⟨x,hx,hy⟩ := (hp.and h₀).exists
    have he := hy (Fin.last (d+1))
    simp only [a,Fin.val_last,ht,one_mul] at he
    exact (pow_ne_zero _ hx.ne' he).elim
  let p := fun x i => a i x / a j x
  have hk : K.Tuple p := K.tuple_pi (fun i => K.div (ha i) (ha j)) hq'
  have hq₀ : q ≠ 0 := fun he => by simp [he] at hq
  have hqz : q ⟨d,by omega⟩ = 0 := by
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp hq' _)
    simp only [a,hz,zero_mul,zero_div]
    exact tendsto_const_nhds
  obtain ⟨k,hk',y,hy,hg⟩ := shifted_lead hq₀ hqz hb
  obtain ⟨g,U,hc',_,hU,hU₀,heq⟩ := prepare_at (shifted_analytic q b) hy hg
  have hlim := hq'.prodMk_nhds hw.1
  have hu : Form K w (fun x => U (p x,w x)) :=
    ((Form.param hw.1 hk hq').prod (Form.coord K hw.1)).bind hlim hU
  refine ⟨k,hk',fun x => g (p x),a j,w,_,hw,
    fun i => (hk.apply hq' hc') (ContinuousLinearMap.proj i),ha j,hu,
    ⟨_,hU₀.trans_ne hy,hU.continuousAt.tendsto.comp hlim⟩,?_⟩
  filter_upwards [hp,hn,hlim.eventually heq] with x hx hx' he
  have he' : a j x * shifted (d+2) b (p x,w x) = poly (c x) (z x) := by
    exact (shifted_value (r x) (Nat.lt_succ_of_le (hd x).le) hx.ne' hx' b (z x-v x)).trans
      (by rw [taylor_eval,sub_add_cancel,monic_eval])
  rw [← he',mul_assoc (a j x) (U (p x,w x))]
  exact congrArg (a j x * ·) he

end Tame
end STLC3
