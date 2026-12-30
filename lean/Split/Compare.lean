module
public import Split.Member
public import Split.Poly
@[expose] public section
/-! Comparison with the extremal functions; `h(λ₁/λ₂) - log det` is polyconvex. -/
open Set Filter Topology
namespace Split

/-- The one-variable condition (1.4) at `t`, for first derivative `p`, second derivative `r`. -/
def TestIneq (c t p r : ℝ) : Prop := 0 ≤ p ∧ rhs c t p ≤ t^2 * r + c

/-- (1.4) for all `C²` functions that touch `h` from above at an interior point. -/
def Visc (c : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ t₀ : ℝ, 1 < t₀ → ∀ (U U1 : ℝ → ℝ) (r : ℝ), (∀ᶠ t in 𝓝 t₀, HasDerivAt U (U1 t) t) →
    HasDerivAt U1 r t₀ → (∀ᶠ t in 𝓝 t₀, h t ≤ U t) → h t₀ = U t₀ → TestIneq c t₀ (U1 t₀) r

lemma no_double_fail {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 1)) (hv : Visc 1 h) {κ t₀ t₁ t₂ : ℝ}
    (hκ : 0 ≤ κ) (h1 : 1 ≤ t₁) (h10 : t₁ ≤ t₀) (h02 : t₀ ≤ t₂)
    (f1 : h t₁ - mF κ t₁ < h t₀ - mF κ t₀) (f2 : h t₂ - mF κ t₂ < h t₀ - mF κ t₀) : False := by
  have t0 : 0 < t₀ := by linarith
  have t2 : 0 < t₂ := by linarith
  set g2 := (h t₀ - mF κ t₀) - (h t₂ - mF κ t₂) with hg2
  have g2p : 0 < g2 := by linarith
  set δ := g2 / t₂^2 with hδ
  have δp : 0 < δ := by positivity
  let g : ℝ → ℝ := fun t => h t - mF κ t + δ * t^2
  have sub : Icc t₁ t₂ ⊆ Ici 1 := fun t ht => h1.trans ht.1
  have gc : ContinuousOn g (Icc t₁ t₂) :=
    ((hc.mono sub).sub ((mF_cont hκ).mono sub)).add (by fun_prop)
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, h10, h02⟩ gc
  have m0 : g t₀ ≤ g s := hmax ⟨h10, h02⟩
  have e1 : g t₁ < g t₀ := by
    have : t₁^2 ≤ t₀^2 := pow_le_pow_left₀ (by linarith) h10 2
    have := mul_le_mul_of_nonneg_left this δp.le
    simp only [g]; linarith
  have e2 : g t₂ < g t₀ := by
    have a : δ * t₂^2 = g2 := by rw [hδ]; field_simp
    have b : 0 < δ * t₀^2 := by positivity
    simp only [g]; linarith
  have s1 : t₁ < s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
  have s2 : s < t₂ := lt_of_le_of_ne hs.2 (by rintro rfl; linarith)
  have hs1 : 1 < s := by linarith
  have key := hv s hs1 (fun t => mF κ t - δ * t^2 + g s) (fun t => mF1 κ t - δ * (2 * t))
    (mF2 κ s - δ * 2) ?_ ?_ ?_ ?_
  · obtain ⟨k1, k2⟩ := key
    obtain ⟨m1, m2⟩ := mF_eq hκ hs1
    have := rhs_anti (c := 1) one_pos hs1 k1 (q := mF1 κ s) (by nlinarith)
    have : 0 < s^2 * δ := by positivity
    nlinarith
  · filter_upwards [lt_mem_nhds hs1] with t ht
    have := ((mF_deriv hκ ht).sub ((((hasDerivAt_id t).pow 2)).const_mul δ)).add_const (g s)
    refine this.congr_deriv ?_
    simp
  · have := (mF1_deriv hκ hs1).sub (((hasDerivAt_id s).const_mul 2).const_mul δ)
    refine this.congr_deriv ?_
    simp
  · filter_upwards [Ioo_mem_nhds s1 s2] with t ht
    have : g t ≤ g s := hmax ⟨ht.1.le, ht.2.le⟩
    simp only [g] at this ⊢; linarith
  · simp only [g]; ring

lemma mF_zero (t : ℝ) : mF 0 t = 1 := by simp [mF, rr_zero]

/-- Through each point there is an extremal function below `h`. -/
lemma exists_kappa {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 1)) (hm : MonotoneOn h (Ici 1))
    (hv : Visc 1 h) {t₀ : ℝ} (h0 : 1 ≤ t₀) :
    ∃ κ, 0 ≤ κ ∧ ∀ t, 1 ≤ t → h t₀ + mF κ t - mF κ t₀ ≤ h t := by
  let S : ℝ → Set ℝ := fun t => {κ | κ ∈ Ici (0:ℝ) ∧ h t₀ + mF κ t - mF κ t₀ ≤ h t}
  have Sc : ∀ t, 1 ≤ t → IsClosed (S t) := by
    intro t ht
    have c1 := mF_cont_kappa (show 0 < t by linarith)
    have c2 := mF_cont_kappa (show 0 < t₀ by linarith)
    have : ContinuousOn (fun κ => h t₀ + mF κ t - mF κ t₀) (Ici 0) :=
      (continuousOn_const.add c1).sub c2
    exact this.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  let L := ⋂ t ∈ Icc 1 t₀, S t
  let R := ⋂ t ∈ Ici t₀, S t
  have Lc : IsClosed L := isClosed_biInter fun t ht => Sc t ht.1
  have Rc : IsClosed R := isClosed_biInter fun t ht => Sc t (h0.trans ht)
  have cover : Ici (0:ℝ) ⊆ L ∪ R := by
    intro κ hκ
    by_contra hcon
    simp only [mem_union, not_or, L, R, mem_iInter, not_forall] at hcon
    obtain ⟨⟨t₁, h1, h2⟩, ⟨t₂, h3, h4⟩⟩ := hcon
    have a : ¬ (h t₀ + mF κ t₁ - mF κ t₀ ≤ h t₁) := fun q => h2 ⟨hκ, q⟩
    have b : ¬ (h t₀ + mF κ t₂ - mF κ t₀ ≤ h t₂) := fun q => h4 ⟨hκ, q⟩
    push Not at a b
    exact no_double_fail hc hv hκ h1.1 h1.2 h3 (by linarith) (by linarith)
  have Rn : (Ici (0:ℝ) ∩ R).Nonempty := by
    refine ⟨0, self_mem_Ici, ?_⟩
    simp only [R, mem_iInter]
    intro t ht
    refine ⟨self_mem_Ici, ?_⟩
    rw [mF_zero, mF_zero]
    have := hm h0 (h0.trans ht) ht
    linarith
  have Ln : (Ici (0:ℝ) ∩ L).Nonempty := by
    by_contra hcon
    have all : ∀ κ, 0 ≤ κ → κ ∈ R := by
      intro κ hκ
      rcases cover hκ with q | q
      · exact absurd ⟨κ, hκ, q⟩ hcon
      · exact q
    set κ := 1 + |h (t₀+1) - h t₀| + 1 with hκd
    have := abs_nonneg (h (t₀+1) - h t₀)
    have hκ : 0 ≤ κ := by linarith
    have q := all κ hκ
    simp only [R, mem_iInter] at q
    obtain ⟨-, q⟩ := q (t₀+1) (by simp)
    have m1 : mF 1 t₀ ≤ mF 1 (t₀+1) := mF_mono zero_le_one h0 (show 1 ≤ t₀+1 by linarith) (by linarith)
    unfold mF at m1 q
    rw [min_eq_right (show 1 ≤ κ by linarith), max_eq_left (show 0 ≤ κ - 1 by linarith)] at q
    simp only [min_self, sub_self, max_self, zero_mul, add_zero] at m1
    have := le_abs_self (h (t₀+1) - h t₀)
    nlinarith
  obtain ⟨κ, hκ, hL, hR⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Ici L R Lc Rc cover Ln Rn
  refine ⟨κ, hκ, fun t ht => ?_⟩
  simp only [L, R, mem_iInter] at hL hR
  rcases le_total t t₀ with q | q
  · exact (hL t ⟨ht, q⟩).2
  · exact (hR t q).2

lemma ratio_ge {F : M2} (hF : 0 < F.det) : 1 ≤ lam1 F / lam2 F := by
  rw [le_div_iff₀ (lam2_pos hF)]; linarith [lam2_le_lam1 F]

/-- The polyconvex support of `mF κ (λ₁/λ₂) - log det`. -/
lemma mF_support {κ : ℝ} (hκ : 0 ≤ κ) {F₀ : M2} (h0 : 0 < F₀.det) :
    ∃ P : M2 → ℝ, Polyconvex P ∧
      P F₀ = mF κ (lam1 F₀ / lam2 F₀) - Real.log F₀.det ∧
      ∀ F : M2, 0 < F.det → P F ≤ mF κ (lam1 F / lam2 F) - Real.log F.det := by
  set k := min κ 1 with hk'
  have hk : 0 ≤ k := le_min hκ zero_le_one
  set r₀ := rr k (lam1 F₀ / lam2 F₀) with hr₀
  have r0 : 1 ≤ r₀ := rr_ge hk (by have := ratio_ge h0; linarith)
  set m := r₀ / F₀.det with hm
  have mp : 0 < m := by positivity
  have hb : 0 ≤ max (κ - 1) 0 := le_max_right _ _
  -- the pointwise identity
  have main : ∀ F : M2, 0 < F.det → ∃ y, 0 < y ∧ m * F.det = rr k (lam1 F / lam2 F) * y^2 ∧
      2 * √(k * m) * sM F = 2 * (rr k (lam1 F / lam2 F) - 1) * y := by
    intro F hF
    have l1 := lam1_pos hF; have l2 := lam2_pos hF
    have hr := rr_ge hk (show 0 < lam1 F / lam2 F by positivity)
    have he := rr_eq hk (show 0 < lam1 F / lam2 F by positivity)
    set r := rr k (lam1 F / lam2 F)
    have rp : 0 < r := by linarith
    refine ⟨√(m * F.det / r), by positivity, ?_, ?_⟩
    · rw [Real.sq_sqrt (by positivity)]; field_simp
    · have a : 0 ≤ √(k*m) * sM F := mul_nonneg (Real.sqrt_nonneg _) (sM_nonneg F)
      have b : 0 ≤ (r-1) * √(m * F.det / r) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      have : √(k*m) * sM F = (r-1) * √(m * F.det / r) := by
        rw [← sq_eq_sq₀ a b, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), he, ← lam_mul F]
        have : sM F = lam1 F - lam2 F := by unfold lam1 lam2; ring
        rw [this]; unfold uu; field_simp
      linarith
  refine ⟨fun F => (Real.log m + 2) + (2 * √(k*m)) * sM F + (-(m * F.det))
      + max (κ-1) 0 * (lam1 F / lam2 F), ?_, ?_, ?_⟩
  · refine (((poly_const _).add (poly_sM.smul (by positivity))).add
      (poly_det (f := fun z => -(m * z)) ?_)).add (poly_ratio.smul hb)
    refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul]; ring
  · obtain ⟨y, yp, y1, y2⟩ := main F₀ h0
    have : m * F₀.det = r₀ := by rw [hm]; field_simp
    rw [← hr₀, this] at y1
    have hy : y = 1 := by
      have : y^2 = 1 := by
        have h : r₀ * (y^2 - 1) = 0 := by linarith
        rcases mul_eq_zero.1 h with h | h <;> linarith
      nlinarith
    dsimp only
    rw [y2, ← hr₀, hy, this]
    unfold mF
    rw [← hk', ← hr₀, hm, Real.log_div (by linarith) h0.ne']
    ring
  · intro F hF
    obtain ⟨y, yp, y1, y2⟩ := main F hF
    have hr := rr_ge hk (show 0 < lam1 F / lam2 F by have := ratio_ge hF; linarith)
    dsimp only
    rw [y2, y1]
    unfold mF
    rw [← hk']
    set r := rr k (lam1 F / lam2 F)
    have rp : 0 < r := by linarith
    have lg : Real.log m + Real.log F.det = Real.log r + 2 * Real.log y := by
      rw [← Real.log_mul mp.ne' hF.ne', y1, Real.log_mul rp.ne' (by positivity), Real.log_pow]
      norm_num
    have ly := Real.log_le_sub_one_of_pos yp
    nlinarith [mul_nonneg rp.le (sq_nonneg (y-1))]

/-- Proposition 3.1 (and its extension to continuous `h`), normalised volumetric part. -/
theorem poly_log {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 1)) (hm : MonotoneOn h (Ici 1))
    (hv : Visc 1 h) : Polyconvex (fun F => h (lam1 F / lam2 F) - Real.log F.det) := by
  refine poly_of_support fun F₀ h0 => ?_
  obtain ⟨κ, hκ, hle⟩ := exists_kappa hc hm hv (ratio_ge h0)
  obtain ⟨P, hP, h1, h2⟩ := mF_support hκ h0
  refine ⟨_, hP.add (poly_const (h (lam1 F₀ / lam2 F₀) - mF κ (lam1 F₀ / lam2 F₀))), ?_, ?_⟩
  · rw [h1]; ring
  · intro F hF
    have := h2 F hF; have := hle _ (ratio_ge hF)
    linarith

lemma rhs_scale {c : ℝ} (hc : 0 < c) (t p : ℝ) : rhs 1 t (p / c) = rhs c t p / c := by
  unfold rhs
  have : max (1 * (t+1) - t * (p/c)) 0 = max (c*(t+1) - t*p) 0 / c := by
    rw [← max_div_div_right hc.le, zero_div]; congr 1; field_simp
  rw [this]
  have e : (t+1) * (t*(t-1)*(p/c) + 2*1*(t+1)) = (t+1) * (t*(t-1)*p + 2*c*(t+1)) / c := by
    field_simp
  rw [e]
  by_cases hz : (t+1) * (t*(t-1)*p + 2*c*(t+1)) = 0
  · rw [hz]; simp
  · field_simp

theorem poly_clog {h : ℝ → ℝ} {c : ℝ} (cp : 0 < c) (hc : ContinuousOn h (Ici 1))
    (hm : MonotoneOn h (Ici 1)) (hv : Visc c h) :
    Polyconvex (fun F => h (lam1 F / lam2 F) - c * Real.log F.det) := by
  have hv' : Visc 1 (fun t => h t / c) := by
    intro t₀ h0 U U1 r d1 d2 hle heq
    obtain ⟨a, b⟩ := hv t₀ h0 (fun t => c * U t) (fun t => c * U1 t) (c * r)
      (d1.mono fun t ht => ht.const_mul c) (d2.const_mul c)
      (hle.mono fun t ht => by rwa [div_le_iff₀' cp] at ht) (by rw [← heq]; field_simp)
    have p0 : 0 ≤ U1 t₀ := by
      by_contra hn; have := mul_neg_of_pos_of_neg cp (not_le.1 hn); linarith
    refine ⟨p0, ?_⟩
    have := rhs_scale cp t₀ (c * U1 t₀)
    rw [mul_div_cancel_left₀ _ cp.ne'] at this
    rw [this, div_le_iff₀ cp]; linarith
  have := (poly_log (hc.div_const c)
    (fun x hx y hy hxy => div_le_div_of_nonneg_right (hm hx hy hxy) cp.le) hv').smul cp.le
  refine this.congr fun F _ => ?_
  field_simp

end Split
