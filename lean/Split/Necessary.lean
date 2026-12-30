module
public import Split.Compare
@[expose] public section
/-! Rank-one convexity of `h(λ₁/λ₂) + f(det)` gives the one-variable condition. -/
open Set Filter Topology
namespace Split

lemma second_order {φ φ1 : ℝ → ℝ} {r : ℝ} (h1 : ∀ᶠ τ in 𝓝 (0:ℝ), HasDerivAt φ (φ1 τ) τ)
    (h2 : HasDerivAt φ1 r 0) (h : ∀ᶠ τ in 𝓝 (0:ℝ), 2 * φ 0 ≤ φ τ + φ (-τ)) : 0 ≤ r := by
  by_contra hr
  push Not at hr
  have neg : Tendsto (fun τ : ℝ => -τ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have d : HasDerivAt (fun τ => φ1 τ - φ1 (-τ)) (2 * r) 0 := by
    have h2' : HasDerivAt φ1 r (-0) := by simpa using h2
    have := h2.sub (h2'.comp 0 (hasDerivAt_neg (0:ℝ)))
    refine this.congr_deriv (by ring)
  have sl := d.tendsto_slope_zero
  simp only [zero_add, neg_zero, sub_self, sub_zero] at sl
  have sl' := (sl.eventually (gt_mem_nhds (show 2 * r < 0 by linarith)))
  rw [eventually_nhdsWithin_iff] at sl'
  obtain ⟨ε, εp, hε⟩ := Metric.eventually_nhds_iff.1 (h1.and ((neg.eventually h1).and (sl'.and h)))
  have hin : ∀ τ ∈ Icc 0 (ε/2), dist τ 0 < ε := by
    intro τ hτ; rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; linarith [hτ.2]
  have dg : ∀ τ ∈ Icc 0 (ε/2), HasDerivAt (fun τ => φ τ + φ (-τ)) (φ1 τ - φ1 (-τ)) τ := by
    intro τ hτ
    obtain ⟨a, b, -, -⟩ := hε (hin τ hτ)
    exact (a.add (b.comp τ (hasDerivAt_neg τ))).congr_deriv (by ring)
  have anti : StrictAntiOn (fun τ => φ τ + φ (-τ)) (Icc 0 (ε/2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun τ hτ => (dg τ hτ).continuousAt.continuousWithinAt) ?_
    intro τ hτ
    rw [interior_Icc] at hτ
    have hτ' : τ ∈ Icc 0 (ε/2) := ⟨hτ.1.le, hτ.2.le⟩
    rw [(dg τ hτ').deriv]
    obtain ⟨-, -, c, -⟩ := hε (hin τ hτ')
    have c := c hτ.1.ne'
    rw [smul_eq_mul] at c
    by_contra hn
    have := mul_nonneg (inv_nonneg.2 hτ.1.le) (not_lt.1 hn)
    linarith
  have e : (0:ℝ) ≤ ε/2 := by linarith
  have := anti ⟨le_rfl, e⟩ ⟨e, le_rfl⟩ (by linarith)
  obtain ⟨-, -, -, q⟩ := hε (hin (ε/2) ⟨e, le_rfl⟩)
  simp only [neg_zero] at this
  linarith

/-- `t` as a function of `J = t + 1/t`. -/
noncomputable def TT (J : ℝ) : ℝ := (J + √(J^2 - 4)) / 2

lemma TT_deriv {J J1 : ℝ → ℝ} {τ : ℝ} (hJ : 2 < J τ) (d : HasDerivAt J (J1 τ) τ) :
    HasDerivAt (fun τ => TT (J τ)) (J1 τ * TT (J τ) / √(J τ ^2 - 4)) τ := by
  have p : 0 < J τ ^ 2 - 4 := by nlinarith
  have sp := Real.sqrt_pos.2 p
  have := (d.add (((d.pow 2).sub_const 4).sqrt p.ne')).div_const 2
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply]
  unfold TT; field_simp; simp; ring

lemma ratio_eq_TT {F : M2} (hF : 0 < F.det) :
    lam1 F / lam2 F = TT ((F 0 0 ^ 2 + F 0 1 ^ 2 + F 1 0 ^ 2 + F 1 1 ^ 2) / F.det) := by
  have l1 := lam1_pos hF; have l2 := lam2_pos hF; have l := lam2_le_lam1 F
  rw [← lam_sq_add, ← lam_mul]
  unfold TT
  have h1 : 0 ≤ lam1 F / lam2 F - lam2 F / lam1 F := by
    rw [sub_nonneg, div_le_div_iff₀ l1 l2]; nlinarith
  have : √(((lam1 F ^ 2 + lam2 F ^ 2) / (lam1 F * lam2 F))^2 - 4)
      = lam1 F / lam2 F - lam2 F / lam1 F := by
    rw [← Real.sqrt_sq h1]; congr 1; field_simp; ring
  rw [this]; field_simp; ring

/-- the test curve -/
noncomputable def Fc (x y a b c d τ : ℝ) : M2 := !![x + τ * a, τ * b; τ * c, y + τ * d]
noncomputable def zc (x y a d τ : ℝ) : ℝ := x * y + τ * (x * d + y * a)
noncomputable def Nc (x y a b c d τ : ℝ) : ℝ :=
  (x + τ * a)^2 + τ^2 * (b^2 + c^2) + (y + τ * d)^2
noncomputable def N1 (x y a b c d τ : ℝ) : ℝ :=
  2 * (x + τ * a) * a + 2 * τ * (b^2 + c^2) + 2 * (y + τ * d) * d
noncomputable def Jc (x y a b c d τ : ℝ) : ℝ := Nc x y a b c d τ / zc x y a d τ
noncomputable def J1 (x y a b c d τ : ℝ) : ℝ :=
  (N1 x y a b c d τ * zc x y a d τ - Nc x y a b c d τ * (x * d + y * a)) / zc x y a d τ ^ 2
/-- the quadratic form (2.1) in the variables `t = x/y`, `z = xy` -/
noncomputable def Q (x y a b c d p r s : ℝ) : ℝ :=
  let t := x / y
  let S := t - 1/t
  let j1 := J1 x y a b c d 0
  let j2 := (2 * (a^2 + b^2 + c^2 + d^2) * (x*y) - 2 * j1 * (x*y) * (x*d+y*a)) / (x*y)^2
  let t1 := j1 * t / S
  let t2 := (j2 * t + j1 * t1) / S - j1 * t * ((t+1/t) * j1 / S) / S^2
  r * t1^2 + p * t2 + s * (x*d+y*a)^2

lemma det_Fc {x y a b c d : ℝ} (h : a * d = b * c) (τ : ℝ) :
    (Fc x y a b c d τ).det = zc x y a d τ := by
  simp [Fc, zc, Matrix.det_fin_two]; linear_combination τ^2 * h

lemma zc_deriv (x y a d τ : ℝ) : HasDerivAt (zc x y a d) (x*d+y*a) τ := by
  have := ((hasDerivAt_id τ).mul_const (x*d+y*a)).const_add (x*y)
  exact this.congr_deriv (by simp)
lemma Nc_deriv (x y a b c d τ : ℝ) : HasDerivAt (Nc x y a b c d) (N1 x y a b c d τ) τ := by
  have h1 := (((hasDerivAt_id τ).mul_const a).const_add x).pow 2
  have h2 := ((hasDerivAt_id τ).pow 2).mul_const (b^2+c^2)
  have h3 := (((hasDerivAt_id τ).mul_const d).const_add y).pow 2
  exact ((h1.add h2).add h3).congr_deriv (by simp [N1])
lemma N1_deriv (x y a b c d τ : ℝ) :
    HasDerivAt (N1 x y a b c d) (2 * (a^2+b^2+c^2+d^2)) τ := by
  have h1 := ((((hasDerivAt_id τ).mul_const a).const_add x).const_mul 2).mul_const a
  have h2 := ((hasDerivAt_id τ).const_mul 2).mul_const (b^2+c^2)
  have h3 := ((((hasDerivAt_id τ).mul_const d).const_add y).const_mul 2).mul_const d
  exact ((h1.add h2).add h3).congr_deriv (by simp; ring)
lemma Jc_deriv {x y a b c d τ : ℝ} (hz : 0 < zc x y a d τ) :
    HasDerivAt (Jc x y a b c d) (J1 x y a b c d τ) τ :=
  (Nc_deriv x y a b c d τ).div (zc_deriv x y a d τ) hz.ne'
lemma J1_deriv {x y a b c d : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (J1 x y a b c d) ((2 * (a^2 + b^2 + c^2 + d^2) * (x*y)
      - 2 * J1 x y a b c d 0 * (x*y) * (x*d+y*a)) / (x*y)^2) 0 := by
  have z0 : zc x y a d 0 = x * y := by simp [zc]
  have h1 := (N1_deriv x y a b c d 0).mul (zc_deriv x y a d 0)
  have h2 := (Nc_deriv x y a b c d 0).mul_const (x*d+y*a)
  have h3 := (zc_deriv x y a d 0).pow 2
  have := (h1.sub h2).div h3 (by simp only [Pi.pow_apply]; rw [z0]; positivity)
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  unfold J1
  rw [z0]
  field_simp
  simp
  ring

lemma TT_val {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    TT ((x^2+y^2)/(x*y)) = x / y ∧ √(((x^2+y^2)/(x*y))^2 - 4) = x/y - 1/(x/y) := by
  have hx : 0 < x := hy.trans hxy
  have h1 : 0 ≤ x/y - 1/(x/y) := by
    rw [one_div_div, sub_nonneg, div_le_div_iff₀ hx hy]; nlinarith
  have : √(((x^2+y^2)/(x*y))^2 - 4) = x/y - 1/(x/y) := by
    rw [← Real.sqrt_sq h1]; congr 1; field_simp; ring
  refine ⟨?_, this⟩
  unfold TT; rw [this]; field_simp; ring

/-- The second-order test along a rank-one line. -/
lemma line_test {h f : ℝ → ℝ} (hW : RankOneConvex (fun F => h (lam1 F / lam2 F) + f F.det))
    {x y a b c d : ℝ} (hy : 0 < y) (hxy : y < x) (hr : a * d = b * c)
    {U U1 V V1 : ℝ → ℝ} {r s : ℝ}
    (dU : ∀ᶠ t in 𝓝 (x/y), HasDerivAt U (U1 t) t) (dU1 : HasDerivAt U1 r (x/y))
    (hU : ∀ᶠ t in 𝓝 (x/y), h t ≤ U t) (eU : h (x/y) = U (x/y))
    (dV : ∀ᶠ z in 𝓝 (x*y), HasDerivAt V (V1 z) z) (dV1 : HasDerivAt V1 s (x*y))
    (hV : ∀ᶠ z in 𝓝 (x*y), f z ≤ V z) (eV : f (x*y) = V (x*y)) :
    0 ≤ Q x y a b c d (U1 (x/y)) r s := by
  have hx : 0 < x := hy.trans hxy
  have z0 : zc x y a d 0 = x * y := by simp [zc]
  have N0 : Nc x y a b c d 0 = x^2 + y^2 := by simp [Nc]
  have J0 : Jc x y a b c d 0 = (x^2+y^2)/(x*y) := by rw [Jc, z0, N0]
  obtain ⟨T0, S0⟩ := TT_val hy hxy
  have hxy0 : 0 < x * y := by positivity
  have zpos : ∀ᶠ τ in 𝓝 (0:ℝ), 0 < zc x y a d τ :=
    (zc_deriv x y a d 0).continuousAt.eventually (lt_mem_nhds (by rw [z0]; exact hxy0))
  have dJ0 : HasDerivAt (Jc x y a b c d) (J1 x y a b c d 0) 0 := Jc_deriv (by rw [z0]; exact hxy0)
  have J2 : 2 < Jc x y a b c d 0 := by
    rw [J0, lt_div_iff₀ hxy0]; nlinarith [sq_pos_of_pos (sub_pos.2 hxy)]
  have Jpos : ∀ᶠ τ in 𝓝 (0:ℝ), 2 < Jc x y a b c d τ := dJ0.continuousAt.eventually (lt_mem_nhds J2)
  have dT : ∀ {τ}, 0 < zc x y a d τ → 2 < Jc x y a b c d τ →
      HasDerivAt (fun τ => TT (Jc x y a b c d τ))
        (J1 x y a b c d τ * TT (Jc x y a b c d τ) / √(Jc x y a b c d τ ^2 - 4)) τ :=
    fun h1 h2 => TT_deriv h2 (Jc_deriv h1)
  have dT0 := dT (by rw [z0]; exact hxy0) J2
  have ct : Tendsto (fun τ => TT (Jc x y a b c d τ)) (𝓝 0) (𝓝 (x/y)) := by
    have := dT0.continuousAt.tendsto; rwa [J0, T0] at this
  have cz : Tendsto (zc x y a d) (𝓝 0) (𝓝 (x*y)) := by
    have := (zc_deriv x y a d 0).continuousAt.tendsto; rwa [z0] at this
  have neg : Tendsto (fun τ : ℝ => -τ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have Wle : ∀ᶠ τ in 𝓝 (0:ℝ), h (lam1 (Fc x y a b c d τ) / lam2 (Fc x y a b c d τ))
      + f (Fc x y a b c d τ).det ≤ U (TT (Jc x y a b c d τ)) + V (zc x y a d τ) := by
    filter_upwards [zpos, ct.eventually hU, cz.eventually hV] with τ h1 h2 h3
    have hd : 0 < (Fc x y a b c d τ).det := by rw [det_Fc hr]; exact h1
    rw [ratio_eq_TT hd, det_Fc hr]
    have : ((Fc x y a b c d τ) 0 0 ^ 2 + (Fc x y a b c d τ) 0 1 ^ 2 + (Fc x y a b c d τ) 1 0 ^ 2
        + (Fc x y a b c d τ) 1 1 ^ 2) = Nc x y a b c d τ := by simp [Fc, Nc]; ring
    rw [this]; exact add_le_add h2 h3
  have hd0 : 0 < (Fc x y a b c d 0).det := by rw [det_Fc hr, z0]; exact hxy0
  have W0 : h (lam1 (Fc x y a b c d 0) / lam2 (Fc x y a b c d 0)) + f (Fc x y a b c d 0).det
      = U (TT (Jc x y a b c d 0)) + V (zc x y a d 0) := by
    rw [ratio_eq_TT hd0, det_Fc hr, z0, J0, T0, ← eU, ← eV]
    have : ((Fc x y a b c d 0) 0 0 ^ 2 + (Fc x y a b c d 0) 0 1 ^ 2 + (Fc x y a b c d 0) 1 0 ^ 2
        + (Fc x y a b c d 0) 1 1 ^ 2) = x^2+y^2 := by simp [Fc]
    rw [this, T0]
  refine second_order (φ := fun τ => U (TT (Jc x y a b c d τ)) + V (zc x y a d τ))
    (φ1 := fun τ => U1 (TT (Jc x y a b c d τ)) *
        (J1 x y a b c d τ * TT (Jc x y a b c d τ) / √(Jc x y a b c d τ ^2 - 4))
      + V1 (zc x y a d τ) * (x*d+y*a)) ?_ ?_ ?_
  · filter_upwards [zpos, Jpos, ct.eventually dU, cz.eventually dV] with τ h1 h2 h3 h4
    exact (h3.comp τ (dT h1 h2)).add (h4.comp τ (zc_deriv x y a d τ))
  · have p : 0 < Jc x y a b c d 0 ^ 2 - 4 := by nlinarith
    have a1 := HasDerivAt.comp (0:ℝ) (h₂ := U1) (h := fun τ => TT (Jc x y a b c d τ)) (h₂' := r)
      (by rw [J0, T0]; exact dU1) dT0
    have a2 := ((dJ0.pow 2).sub_const 4).sqrt p.ne'
    have a3 := ((J1_deriv (a := a) (b := b) (c := c) (d := d) hx hy).mul dT0).div a2
      (Real.sqrt_pos.2 p).ne'
    have a4 := HasDerivAt.comp (0:ℝ) (h₂ := V1) (h := zc x y a d) (h₂' := s)
      (by rw [z0]; exact dV1) (zc_deriv x y a d 0)
    have := (a1.mul a3).add (a4.mul_const (x*d+y*a))
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Function.comp]
    rw [J0, T0, S0]
    unfold Q
    have hS : 0 < x/y - 1/(x/y) := by
      rw [one_div_div, sub_pos, div_lt_div_iff₀ hx hy]; nlinarith
    have e : (x^2+y^2)/(x*y) = x/y + 1/(x/y) := by field_simp
    rw [e]
    dsimp only
    generalize x/y - 1/(x/y) = S at *
    generalize x/y + 1/(x/y) = J at *
    generalize x/y = t at *
    generalize J1 x y a b c d 0 = j at *
    field_simp
    simp
    ring
  · filter_upwards [zpos, neg.eventually zpos, Wle, neg.eventually Wle] with τ h1 h2 h3 h4
    have := hW (Fc x y a b c d τ) (Fc x y a b c d (-τ)) (by rw [det_Fc hr]; exact h1)
      (by rw [det_Fc hr]; exact h2)
      (by simp [Fc, Matrix.det_fin_two]; linear_combination 4 * τ^2 * hr)
      (1/2) (by norm_num) (by norm_num)
    have e : ((1:ℝ) - 1/2) • Fc x y a b c d τ + ((1:ℝ)/2) • Fc x y a b c d (-τ)
        = Fc x y a b c d 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Fc] <;> ring
    rw [e] at this
    dsimp only at this ⊢
    rw [W0] at this
    linarith

end Split
