module
public import Split.Crit
@[expose] public section
/-! Corollary 1.3: the energies of Voss, Martin, Ghiba and Neff. -/
open Set Filter Topology
namespace Split

lemma test_drop {t p r : ℝ} (ht : 1 < t) (hp : 0 ≤ p)
    (H : 2 * ((t+1) - t*p)^2 ≤ (t^2*r+1) * ((t+1) * (t*(t-1)*p + 2*(t+1)))) :
    TestIneq 1 t p r := by
  have t1 : 0 < t - 1 := by linarith
  have t0 : 0 < t := by linarith
  refine ⟨hp, ?_⟩
  unfold rhs
  rw [one_mul, mul_one, div_le_iff₀ (by positivity)]
  refine le_trans ?_ H
  have : (max (t+1-t*p) 0)^2 ≤ (t+1-t*p)^2 := by
    rcases le_total 0 (t+1-t*p) with w | w
    · rw [max_eq_left w]
    · rw [max_eq_right w]; simpa using sq_nonneg (t+1-t*p)
  linarith

lemma poly_energy {h h1 h2 : ℝ → ℝ} (hc : ContinuousOn h (Ici 1))
    (d1 : ∀ t, 1 < t → HasDerivAt h (h1 t) t) (d2 : ∀ t, 1 < t → HasDerivAt h1 (h2 t) t)
    (H : ∀ t, 1 < t → TestIneq 1 t (h1 t) (h2 t)) :
    Polyconvex (fun F => h (lam1 F / lam2 F) - Real.log F.det) := by
  refine poly_log hc ?_ (visc_of_C2 d1 d2 zero_le_one le_rfl H)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hc ?_ ?_
  · intro t ht; rw [interior_Ici] at ht
    exact (d1 t ht).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Ici] at ht; rw [(d1 t ht).deriv]; exact (H t ht).1

/-- `W_smooth` is polyconvex. -/
theorem Wsmooth_polyconvex : Polyconvex (fun F =>
    1/3 * (lam1 F / lam2 F) + 4/3 * (lam2 F / lam1 F) + Real.log (lam1 F / lam2 F)
      - Real.log F.det) := by
  have := poly_energy (h := fun t => 1/3 * t + 4/3 * t⁻¹ + Real.log t)
    (h1 := fun t => 1/3 - 4/3 * (t^2)⁻¹ + t⁻¹) (h2 := fun t => 8/3 * (t^3)⁻¹ - (t^2)⁻¹) ?_ ?_ ?_ ?_
  · refine this.congr fun F _ => ?_
    simp only [inv_div]
  · have : ∀ t ∈ Ici (1:ℝ), t ≠ 0 := fun t ht => by have : (1:ℝ) ≤ t := ht; linarith
    fun_prop (disch := assumption)
  · intro t ht
    have t0 : t ≠ 0 := by linarith
    refine ((((hasDerivAt_id t).const_mul (1/3)).add ((hasDerivAt_inv t0).const_mul (4/3))).add
      (Real.hasDerivAt_log t0)).congr_deriv ?_
    ring
  · intro t ht
    have t0 : t ≠ 0 := by linarith
    have a := (((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 t0)).const_mul (4/3)
    refine ((a.const_sub (1/3)).add (hasDerivAt_inv t0)).congr_deriv ?_
    simp; field_simp; ring
  · intro t ht
    have t0 : 0 < t := by linarith
    have t1 : 0 < t - 1 := by linarith
    have e : 1/3 - 4/3 * (t^2)⁻¹ + t⁻¹ = (t-1)*(t+4)/(3*t^2) := by field_simp; ring
    rw [e]
    refine test_drop ht (by positivity) ?_
    have : (t^2*(8/3 * (t^3)⁻¹ - (t^2)⁻¹)+1) * ((t+1) * (t*(t-1)*((t-1)*(t+4)/(3*t^2)) + 2*(t+1)))
        - 2 * ((t+1) - t*((t-1)*(t+4)/(3*t^2)))^2 = 8*(3*t^2+t+1)/(3*t) := by
      field_simp; ring
    have : 0 < 8*(3*t^2+t+1)/(3*t) := by positivity
    linarith

/-- Functions of `u = t + 1/t`. -/
lemma poly_u {H H1 H2 : ℝ → ℝ} (hc : ContinuousOn H (Ici 2))
    (d1 : ∀ u, 2 < u → HasDerivAt H (H1 u) u) (d2 : ∀ u, 2 < u → HasDerivAt H1 (H2 u) u)
    (p : ∀ u, 2 < u → 0 ≤ H1 u)
    (q : ∀ u, 2 < u → 0 ≤ H1 u + (u-2) * H2 u * ((u-2) * H1 u + 2)) :
    Polyconvex (fun F => H (lam1 F / lam2 F + lam2 F / lam1 F) - Real.log F.det) := by
  have hu : ∀ t : ℝ, 1 < t → 2 < t + t⁻¹ := by
    intro t ht
    have t0 : 0 < t := by linarith
    have : t + t⁻¹ - 2 = (t-1)^2 / t := by field_simp; ring
    have : 0 < (t-1)^2/t := by have : 0 < t - 1 := by linarith
                               positivity
    linarith
  have du : ∀ t : ℝ, 1 < t → HasDerivAt (fun t : ℝ => t + t⁻¹) (1 - (t^2)⁻¹) t := fun t ht =>
    ((hasDerivAt_id t).add (hasDerivAt_inv (by linarith))).congr_deriv (by ring)
  have := poly_energy (h := fun t => H (t + t⁻¹)) (h1 := fun t => H1 (t + t⁻¹) * (1 - (t^2)⁻¹))
    (h2 := fun t => H2 (t + t⁻¹) * (1 - (t^2)⁻¹)^2 + H1 (t + t⁻¹) * (2 * (t^3)⁻¹)) ?_ ?_ ?_ ?_
  · refine this.congr fun F _ => ?_
    simp only [inv_div]
  · refine hc.comp ?_ ?_
    · have : ∀ t ∈ Ici (1:ℝ), t ≠ 0 := fun t ht => by have : (1:ℝ) ≤ t := ht; linarith
      fun_prop (disch := assumption)
    · intro t ht
      have ht : (1:ℝ) ≤ t := ht
      rcases ht.eq_or_lt with rfl | h
      · norm_num
      · exact (hu t h).le
  · intro t ht; exact (d1 _ (hu t ht)).comp t (du t ht)
  · intro t ht
    have t0 : t ≠ 0 := by linarith
    have a := (((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 t0)).const_sub 1
    refine (((d2 _ (hu t ht)).comp t (du t ht)).mul a).congr_deriv ?_
    simp; field_simp
  · intro t ht
    have t0 : 0 < t := by linarith
    have t1 : 0 < t - 1 := by linarith
    have p := p _ (hu t ht)
    have q := q _ (hu t ht)
    generalize H1 (t + t⁻¹) = A at *
    generalize H2 (t + t⁻¹) = B at *
    have e : 1 - (t^2)⁻¹ = (t-1)*(t+1)/t^2 := by field_simp; ring
    rw [e]
    refine test_drop ht (by positivity) ?_
    have : (t^2*(B*((t-1)*(t+1)/t^2)^2 + A*(2*(t^3)⁻¹))+1)
          * ((t+1) * (t*(t-1)*(A*((t-1)*(t+1)/t^2)) + 2*(t+1)))
        - 2 * ((t+1) - t*(A*((t-1)*(t+1)/t^2)))^2
        = (t+1)^4/t * (A + (t+t⁻¹-2)*B*((t+t⁻¹-2)*A+2)) := by
      field_simp; ring
    have : 0 ≤ (t+1)^4/t * (A + (t+t⁻¹-2)*B*((t+t⁻¹-2)*A+2)) := by positivity
    linarith

lemma poly_root {k m : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (q : ∀ u, 2 < u → ∀ R, 0 < R → R^2 = u^2 + 2*k*u + m →
      0 ≤ (1+(u+k)/R)*(1/2+1/(4+u+R)) + (u-2)*(-((k^2-m)/R^3)*(1/2+1/(4+u+R))
        - (1+(u+k)/R)^2/(4+u+R)^2) * ((u-2)*((1+(u+k)/R)*(1/2+1/(4+u+R)))+2)) :
    Polyconvex (fun F =>
      1/2 * ((lam1 F / lam2 F + lam2 F / lam1 F)
          + √((lam1 F / lam2 F + lam2 F / lam1 F)^2 + 2*k*(lam1 F / lam2 F + lam2 F / lam1 F) + m))
      + Real.log (4 + (lam1 F / lam2 F + lam2 F / lam1 F)
          + √((lam1 F / lam2 F + lam2 F / lam1 F)^2 + 2*k*(lam1 F / lam2 F + lam2 F / lam1 F) + m))
      - Real.log F.det) := by
  have pos : ∀ u : ℝ, 2 ≤ u → 0 < u^2+2*k*u+m := fun u hu => by
    have : 0 < u := by linarith
    positivity
  have dR : ∀ u : ℝ, 2 < u → HasDerivAt (fun u => √(u^2+2*k*u+m)) ((u+k)/√(u^2+2*k*u+m)) u := by
    intro u hu
    have := ((((hasDerivAt_id u).pow 2).add ((hasDerivAt_id u).const_mul (2*k))).add_const m).sqrt
      (pos u hu.le).ne'
    refine this.congr_deriv ?_
    have := Real.sqrt_pos.2 (pos u hu.le)
    simp; field_simp
  refine poly_u (H := fun u => 1/2 * (u + √(u^2+2*k*u+m)) + Real.log (4+u+√(u^2+2*k*u+m)))
    (H1 := fun u => (1+(u+k)/√(u^2+2*k*u+m))*(1/2+1/(4+u+√(u^2+2*k*u+m))))
    (H2 := fun u => -((k^2-m)/√(u^2+2*k*u+m)^3)*(1/2+1/(4+u+√(u^2+2*k*u+m)))
        - (1+(u+k)/√(u^2+2*k*u+m))^2/(4+u+√(u^2+2*k*u+m))^2) ?_ ?_ ?_ ?_ ?_
  · have : ∀ u ∈ Ici (2:ℝ), 4+u+√(u^2+2*k*u+m) ≠ 0 := fun u hu => by
      have : (2:ℝ) ≤ u := hu
      positivity
    fun_prop (disch := assumption)
  · intro u hu
    have u0 : 0 < u := by linarith
    have Rp := Real.sqrt_pos.2 (pos u hu.le)
    have a := (hasDerivAt_id u).add (dR u hu)
    have b := (((hasDerivAt_id u).const_add 4).add (dR u hu)).log (by simp; positivity)
    refine ((a.const_mul (1/2)).add b).congr_deriv ?_
    simp; field_simp
  · intro u hu
    have u0 : 0 < u := by linarith
    have Rp := Real.sqrt_pos.2 (pos u hu.le)
    have R2 := Real.sq_sqrt (pos u hu.le).le
    have a := (((hasDerivAt_id u).add_const k).div (dR u hu) Rp.ne').const_add 1
    have b := ((((hasDerivAt_id u).const_add 4).add (dR u hu)).inv
      (by simp; positivity)).const_add (1/2)
    have := a.mul b
    simp only [← one_div] at this
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv ?_
    simp only [id, Pi.add_apply, Pi.div_apply, Pi.one_apply]
    have e : (1 * √(u^2+2*k*u+m) - (u+k)*((u+k)/√(u^2+2*k*u+m)))/√(u^2+2*k*u+m)^2
        = -((k^2-m)/√(u^2+2*k*u+m)^3) := by
      generalize √(u^2+2*k*u+m) = R at *
      field_simp
      rw [R2]; ring
    rw [e]
    have : 0 < 4 + u + √(u^2+2*k*u+m) := by positivity
    generalize √(u^2+2*k*u+m) = R at *
    field_simp
    ring
  · intro u hu
    have u0 : 0 < u := by linarith
    have Rp := Real.sqrt_pos.2 (pos u hu.le)
    positivity
  · intro u hu
    exact q u hu _ (Real.sqrt_pos.2 (pos u hu.le)) (Real.sq_sqrt (pos u hu.le).le)

/-- `W_3b` as defined in (5.28) of Voss et al. is polyconvex. -/
theorem W3b_polyconvex : Polyconvex (fun F =>
    1/2 * ((lam1 F / lam2 F + lam2 F / lam1 F)
        + √((lam1 F / lam2 F + lam2 F / lam1 F)^2 + 6*(lam1 F / lam2 F + lam2 F / lam1 F)))
    + Real.log (4 + (lam1 F / lam2 F + lam2 F / lam1 F)
        + √((lam1 F / lam2 F + lam2 F / lam1 F)^2 + 6*(lam1 F / lam2 F + lam2 F / lam1 F)))
    - Real.log F.det) := by
  refine (poly_root (k := 3) (m := 0) (by norm_num) le_rfl ?_).congr fun F _ => ?_
  · intro u hu R hR h
    have u0 : 0 < u := by linarith
    obtain ⟨y, y1, y2, rfl, rfl⟩ : ∃ y : ℝ, 1 < y ∧ y < 2 ∧ u = 6/(y^2-1) ∧ R = 6/(y^2-1)*y := by
      have hy : (R/u)^2 - 1 = 6/u := by rw [div_pow, h]; field_simp; ring
      have hp : 0 < 6/u := by positivity
      have y1 : 1 < R/u := by
        by_contra hn
        have : (R/u)^2 ≤ 1 := pow_le_one₀ (by positivity) (not_lt.1 hn)
        linarith
      refine ⟨R/u, y1, ?_, ?_, ?_⟩
      · have : 6/u < 3 := by rw [div_lt_iff₀ u0]; linarith
        nlinarith
      · rw [hy]; field_simp
      · rw [hy]; field_simp
    have a : 0 < y - 1 := by linarith
    have a' : 0 < y^2 - 1 := by nlinarith
    have : 0 ≤ 26+34*y+22*y^2+2*y^3-3*y^4 := by
      have : y^2 ≤ 4 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 this), pow_pos (show 0 < y by linarith) 3]
    have hh : 0 ≤ (y-1)*(y+1)^2*(26+34*y+22*y^2+2*y^3-3*y^4)/(8*(2*y+1)^3) := by positivity
    refine hh.trans_eq (Eq.symm ?_)
    have e1 : 1+(6/(y^2-1)+3)/(6/(y^2-1)*y) = (y+1)^2/(2*y) := by field_simp; ring
    have e2 : 4+6/(y^2-1)+6/(y^2-1)*y = 2*(2*y+1)/(y-1) := by
      have : y^2-1 = (y-1)*(y+1) := by ring
      rw [this]; field_simp; ring
    rw [e1, e2]
    have e3 : 6/(y^2-1) - 2 = 2*(4-y^2)/(y^2-1) := by field_simp; ring
    rw [e3]
    have : y^2-1 = (y-1)*(y+1) := by ring
    rw [this]
    field_simp
    ring
  · norm_num

/-- The variant with formula (5.27) of Voss et al. is polyconvex. -/
theorem W3b_hat_polyconvex : Polyconvex (fun F =>
    1/2 * ((lam1 F / lam2 F + lam2 F / lam1 F)
        + √((lam1 F / lam2 F + lam2 F / lam1 F)^2 + 8*(lam1 F / lam2 F + lam2 F / lam1 F) + 12))
    + Real.log (4 + (lam1 F / lam2 F + lam2 F / lam1 F)
        + √((lam1 F / lam2 F + lam2 F / lam1 F)^2 + 8*(lam1 F / lam2 F + lam2 F / lam1 F) + 12))
    - Real.log F.det) := by
  refine (poly_root (k := 4) (m := 12) (by norm_num) (by norm_num) ?_).congr fun F _ => ?_
  · intro u hu R hR h
    have u0 : 0 < u := by linarith
    obtain ⟨y, y1, y2, rfl, rfl⟩ :
        ∃ y : ℝ, 1 < y ∧ y < 2 ∧ u = 4/(y^2-1) - 2 ∧ R = 4/(y^2-1)*y := by
      have hy : (R/(u+2))^2 - 1 = 4/(u+2) := by rw [div_pow, h]; field_simp; ring
      have hp : 0 < 4/(u+2) := by positivity
      have y1 : 1 < R/(u+2) := by
        by_contra hn
        have : (R/(u+2))^2 ≤ 1 := pow_le_one₀ (by positivity) (not_lt.1 hn)
        linarith
      refine ⟨R/(u+2), y1, ?_, ?_, ?_⟩
      · have : 4/(u+2) < 3 := by rw [div_lt_iff₀ (by linarith)]; linarith
        nlinarith
      · rw [hy]; field_simp; ring
      · rw [hy]; field_simp
    have a : 0 < y - 1 := by linarith
    have a' : 0 < y^2 - 1 := by nlinarith
    have : 0 < 2 - y := by linarith
    have hh : 0 ≤ (2-y)*(y-1)*(y+1)^3/(2*y) := by positivity
    refine hh.trans_eq (Eq.symm ?_)
    have e1 : 1+(4/(y^2-1)-2+4)/(4/(y^2-1)*y) = (y+1)^2/(2*y) := by field_simp; ring
    have e2 : 4+(4/(y^2-1)-2)+4/(y^2-1)*y = 2*(y+1)/(y-1) := by
      have : y^2-1 = (y-1)*(y+1) := by ring
      rw [this]; field_simp; ring
    rw [e1, e2]
    have e3 : 4/(y^2-1) - 2 - 2 = 4*(2-y^2)/(y^2-1) := by field_simp; ring
    rw [e3]
    have : y^2-1 = (y-1)*(y+1) := by ring
    rw [this]
    field_simp
    ring
  · norm_num

end Split
