module
public import Mathlib
@[expose] public section
/-! The extremal one-variable functions. -/
open Set Filter Topology
namespace Split

/-- `u = k (t + 1/t - 2)`. -/
noncomputable def uu (k t : ℝ) : ℝ := k * (t - 1)^2 / t
/-- The root `r ≥ 1` of `(r-1)²/r = u`. -/
noncomputable def rr (k t : ℝ) : ℝ := 1 + uu k t / 2 + √(uu k t + uu k t ^ 2 / 4)

lemma uu_nonneg {k t : ℝ} (hk : 0 ≤ k) (ht : 0 < t) : 0 ≤ uu k t := by unfold uu; positivity
lemma rr_ge {k t : ℝ} (hk : 0 ≤ k) (ht : 0 < t) : 1 ≤ rr k t := by
  have := uu_nonneg hk ht; have := Real.sqrt_nonneg (uu k t + uu k t ^ 2 / 4)
  unfold rr; linarith
lemma rr_eq {k t : ℝ} (hk : 0 ≤ k) (ht : 0 < t) : (rr k t - 1)^2 = uu k t * rr k t := by
  have h := uu_nonneg hk ht
  have := Real.sq_sqrt (show 0 ≤ uu k t + uu k t ^ 2 / 4 by positivity)
  unfold rr; nlinarith
lemma rr_zero (t : ℝ) : rr 0 t = 1 := by simp [rr, uu]

lemma root_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : (a-1)^2 * b ≤ (b-1)^2 * a) : a ≤ b := by
  by_contra hc
  push Not at hc
  have : (a - b) * (a * b - 1) ≤ 0 := by nlinarith
  have h1 : 0 < a * b - 1 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 hc) h1]

lemma rr_le {k t : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) (ht : 1 ≤ t) : rr k t ≤ t := by
  have h0 : 0 < t := by linarith
  refine root_le (rr_ge hk h0) ht ?_
  rw [rr_eq hk h0]
  have : uu k t * t = k * (t-1)^2 := by unfold uu; field_simp
  have hr := rr_ge hk h0
  calc uu k t * rr k t * t = k * ((t-1)^2 * rr k t) := by rw [← mul_assoc, ← this]; ring
    _ ≤ 1 * ((t-1)^2 * rr k t) := by gcongr
    _ = _ := one_mul _

lemma rr_one {t : ℝ} (ht : 1 ≤ t) : rr 1 t = t := by
  have h0 : 0 < t := by linarith
  refine le_antisymm (rr_le zero_le_one le_rfl ht) (root_le ht (rr_ge zero_le_one h0) ?_)
  rw [rr_eq zero_le_one h0]
  have : uu 1 t * t = (t-1)^2 := by unfold uu; field_simp
  rw [← this]; apply le_of_eq; ring

lemma rr_hasDeriv {k t : ℝ} (hk : 0 ≤ k) (ht : 1 < t) :
    HasDerivAt (rr k) ((t+1) * rr k t * (rr k t - 1) / (t * (t-1) * (rr k t + 1))) t := by
  have h0 : 0 < t := by linarith
  rcases hk.eq_or_lt with rfl | hk'
  · have : rr 0 = fun _ => 1 := funext rr_zero
    rw [this]; simpa using hasDerivAt_const t (1:ℝ)
  have t1 : 0 < t - 1 := by linarith
  have up : 0 < uu k t := by unfold uu; positivity
  have du : HasDerivAt (uu k) (uu k t * (t+1) / (t * (t-1))) t := by
    have := (((((hasDerivAt_id t).sub_const 1).pow 2).const_mul k).div (hasDerivAt_id t) h0.ne')
    refine this.congr_deriv ?_
    unfold uu; simp; field_simp; ring
  have w : 0 < uu k t + uu k t ^ 2 / 4 := by positivity
  have dS := (du.add ((du.pow 2).div_const 4)).sqrt w.ne'
  have dr := ((du.div_const 2).const_add 1).add dS
  have hr := rr_eq hk h0
  have hr1 := rr_ge hk h0
  have hr2 : 1 < rr k t := by
    rcases hr1.eq_or_lt with h | h
    · rw [← h] at hr; norm_num at hr; exact absurd hr.symm up.ne'
    · exact h
  have S : √(uu k t + uu k t ^ 2 / 4) = rr k t - 1 - uu k t / 2 := by unfold rr; ring
  have hu : uu k t = (rr k t - 1)^2 / rr k t := by rw [hr]; field_simp
  refine (dr.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [S]
  generalize rr k t = r at *
  generalize uu k t = u at *
  subst hu
  have r0 : 0 < r := by linarith
  have r1 : 0 < r - 1 := by linarith
  have e : r - 1 - (r-1)^2/r/2 = (r-1)*(r+1)/(2*r) := by field_simp; ring
  rw [e]
  field_simp
  ring

/-- extremal functions through all slopes, `κ ≥ 0`. -/
noncomputable def mF (κ t : ℝ) : ℝ :=
  Real.log (rr (min κ 1) t) + rr (min κ 1) t + max (κ - 1) 0 * t
noncomputable def mF1 (κ t : ℝ) : ℝ :=
  (rr (min κ 1) t - 1) * ((t+1) / (t * (t-1))) + max (κ - 1) 0
noncomputable def mF2 (κ t : ℝ) : ℝ :=
  (t+1) * rr (min κ 1) t * (rr (min κ 1) t - 1) / (t * (t-1) * (rr (min κ 1) t + 1))
      * ((t+1) / (t * (t-1)))
    + (rr (min κ 1) t - 1) * ((1 * (t * (t-1)) - (t+1) * (2*t-1)) / (t * (t-1))^2)

lemma mF_deriv {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 1 < t) : HasDerivAt (mF κ) (mF1 κ t) t := by
  have hk : 0 ≤ min κ 1 := le_min hκ zero_le_one
  have h0 : 0 < t := by linarith
  have t1 : 0 < t - 1 := by linarith
  have hr := rr_ge hk h0
  have d := rr_hasDeriv hk ht
  have := ((d.log (by linarith)).add d).add ((hasDerivAt_id t).const_mul (max (κ-1) 0))
  refine this.congr_deriv ?_
  unfold mF1
  generalize rr (min κ 1) t = r at *
  have : 0 < r := by linarith
  field_simp
  ring

lemma mF1_deriv {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 1 < t) : HasDerivAt (mF1 κ) (mF2 κ t) t := by
  have hk : 0 ≤ min κ 1 := le_min hκ zero_le_one
  have h0 : 0 < t := by linarith
  have t1 : 0 < t - 1 := by linarith
  have d := rr_hasDeriv hk ht
  have d2 : HasDerivAt (fun t : ℝ => (t+1) / (t * (t-1)))
      ((1 * (t * (t-1)) - (t+1) * (2*t-1)) / (t * (t-1))^2) t := by
    have a := (hasDerivAt_id t).add_const (1:ℝ)
    have b := (hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const (1:ℝ))
    refine (a.div b (by simp; constructor <;> linarith)).congr_deriv ?_
    simp; ring
  exact ((d.sub_const 1).mul d2).add_const _

/-- right side of (1.4) with `c`. -/
noncomputable def rhs (c t p : ℝ) : ℝ :=
  2 * (max (c * (t+1) - t * p) 0)^2 / ((t+1) * (t * (t-1) * p + 2 * c * (t+1)))

lemma mF_eq {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 1 < t) :
    0 ≤ mF1 κ t ∧ t^2 * mF2 κ t + 1 = rhs 1 t (mF1 κ t) := by
  have hk : 0 ≤ min κ 1 := le_min hκ zero_le_one
  have h0 : 0 < t := by linarith
  have t1 : 0 < t - 1 := by linarith
  have hr := rr_ge hk h0
  have hrt := rr_le hk (min_le_right _ _) ht.le
  have r0 : 0 < rr (min κ 1) t := by linarith
  constructor
  · unfold mF1
    have : 0 ≤ (t+1) / (t * (t-1)) := by positivity
    have := mul_nonneg (sub_nonneg.2 hr) this
    have := le_max_right (κ-1) 0
    linarith
  rcases le_total κ 1 with h | h
  · have e : max (κ - 1) 0 = 0 := max_eq_right (by linarith)
    unfold mF1 mF2 rhs
    rw [e]
    generalize rr (min κ 1) t = r at *
    have N : 1 * (t+1) - t * ((r-1) * ((t+1)/(t*(t-1))) + 0) = (t+1)*(t-r)/(t-1) := by
      field_simp; ring
    have D : t * (t-1) * ((r-1) * ((t+1)/(t*(t-1))) + 0) + 2*1*(t+1) = (t+1)*(r+1) := by
      field_simp; ring
    rw [N, D, max_eq_left (by have := sub_nonneg.2 hrt; positivity)]
    have : 0 < r + 1 := by linarith
    field_simp
    ring
  · have e : max (κ - 1) 0 = κ - 1 := max_eq_left (by linarith)
    have e1 : min κ 1 = 1 := min_eq_right h
    unfold mF1 mF2 rhs
    rw [e, e1, rr_one ht.le]
    have N : 1 * (t+1) - t * ((t-1) * ((t+1)/(t*(t-1))) + (κ-1)) = -(t*(κ-1)) := by
      field_simp; ring
    rw [N, max_eq_right (by have := sub_nonneg.2 h; have := mul_nonneg h0.le this; linarith)]
    field_simp
    ring

lemma rhs_anti {c t p q : ℝ} (hc : 0 < c) (ht : 1 < t) (hp : 0 ≤ p) (h : p ≤ q) :
    rhs c t q ≤ rhs c t p := by
  have t1 : 0 < t - 1 := by linarith
  have h0 : 0 < t := by linarith
  unfold rhs
  have : t * p ≤ t * q := by gcongr
  have a : max (c*(t+1) - t*q) 0 ≤ max (c*(t+1) - t*p) 0 := max_le_max (by linarith) le_rfl
  have b := le_max_right (c*(t+1) - t*q) 0
  gcongr

lemma rr_cont {k : ℝ} : ContinuousOn (rr k) (Ici 1) := by
  have : ∀ t ∈ Ici (1:ℝ), t ≠ 0 := fun t ht => by have : (1:ℝ) ≤ t := ht; linarith
  have u : ContinuousOn (uu k) (Ici 1) := by
    unfold uu; exact ContinuousOn.div (by fun_prop) continuousOn_id this
  unfold rr; fun_prop

lemma mF_cont {κ : ℝ} (hκ : 0 ≤ κ) : ContinuousOn (mF κ) (Ici 1) := by
  have hk : 0 ≤ min κ 1 := le_min hκ zero_le_one
  have a := rr_cont (k := min κ 1)
  have b := a.log (fun t ht => by
    have : (1:ℝ) ≤ t := ht
    have := rr_ge hk (show 0 < t by linarith); linarith)
  unfold mF; fun_prop

lemma mF_cont_kappa {t : ℝ} (ht : 0 < t) : ContinuousOn (fun κ => mF κ t) (Ici 0) := by
  have a : Continuous (fun κ => rr (min κ 1) t) := by unfold rr uu; fun_prop
  have b : ContinuousOn (fun κ => Real.log (rr (min κ 1) t)) (Ici 0) :=
    a.continuousOn.log (fun κ hκ => by
      have := rr_ge (le_min hκ zero_le_one) ht; linarith)
  unfold mF
  exact (b.add a.continuousOn).add (by fun_prop)

lemma mF_mono {κ : ℝ} (hκ : 0 ≤ κ) : MonotoneOn (mF κ) (Ici 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (mF_cont hκ) ?_ ?_
  · intro t ht; rw [interior_Ici] at ht
    exact (mF_deriv hκ ht).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Ici] at ht
    rw [(mF_deriv hκ ht).deriv]; exact (mF_eq hκ ht).1

end Split
