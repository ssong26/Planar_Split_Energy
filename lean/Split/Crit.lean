module
public import Split.QEval
@[expose] public section
open Set Filter Topology
namespace Split

/-- `c_f`, the largest `c ≥ 0` for which `f + c log` is convex on `(0,∞)`. -/
noncomputable def cvol (f : ℝ → ℝ) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ConvexOn ℝ (Ioi 0) (fun z => f z + c * Real.log z)}

section
variable {f : ℝ → ℝ}
lemma cset_zero (hf : ConvexOn ℝ (Ioi 0) f) :
    (0:ℝ) ∈ {c : ℝ | 0 ≤ c ∧ ConvexOn ℝ (Ioi 0) (fun z => f z + c * Real.log z)} :=
  ⟨le_rfl, by simpa using hf⟩

lemma cset_bdd (f : ℝ → ℝ) :
    BddAbove {c : ℝ | 0 ≤ c ∧ ConvexOn ℝ (Ioi 0) (fun z => f z + c * Real.log z)} := by
  have l : 0 < Real.log (5/2) - Real.log 2 :=
    sub_pos.2 (Real.log_lt_log (by norm_num) (by norm_num))
  refine ⟨((f 1 + f 4)/2 - f (5/2)) / (Real.log (5/2) - Real.log 2), ?_⟩
  rintro c ⟨-, hc⟩
  rw [le_div_iff₀ l]
  have := hc.2 (show (1:ℝ) ∈ Ioi 0 by norm_num [mem_Ioi]) (show (4:ℝ) ∈ Ioi 0 by norm_num [mem_Ioi])
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.log_one] at this
  rw [show (1/2*1+1/2*4 : ℝ) = 5/2 by norm_num, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at this
  rw [show (4:ℝ) = 2^2 by norm_num]
  push_cast at this
  linarith

lemma cvol_mem (hf : ConvexOn ℝ (Ioi 0) f) :
    0 ≤ cvol f ∧ ConvexOn ℝ (Ioi 0) (fun z => f z + cvol f * Real.log z) := by
  refine ⟨le_csSup (cset_bdd f) (cset_zero hf), convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have cl : IsClosed {c : ℝ | f (a • x + b • y) + c * Real.log (a • x + b • y)
      ≤ a • (f x + c * Real.log x) + b • (f y + c * Real.log y)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have sub : {c : ℝ | 0 ≤ c ∧ ConvexOn ℝ (Ioi 0) (fun z => f z + c * Real.log z)} ⊆
      {c : ℝ | f (a • x + b • y) + c * Real.log (a • x + b • y)
        ≤ a • (f x + c * Real.log x) + b • (f y + c * Real.log y)} :=
    fun c hc => hc.2.2 hx hy ha hb hab
  exact closure_minimal sub cl
    (csSup_mem_closure ⟨0, cset_zero hf⟩ (cset_bdd f))

lemma not_convex_of_gt (hf : ConvexOn ℝ (Ioi 0) f) {c : ℝ} (hc : cvol f < c) :
    ¬ ConvexOn ℝ (Ioi 0) (fun z => f z + c * Real.log z) := fun h =>
  absurd (le_csSup (cset_bdd f) ⟨(cvol_mem hf).1.trans hc.le, h⟩) (not_le.2 hc)
end

lemma visc_of_rankOne {h f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    (hW : RankOneConvex (fun F => h (lam1 F / lam2 F) + f F.det)) {c : ℝ} (hc : cvol f < c) :
    Visc c h := by
  have c0 : 0 < c := (cvol_mem hf).1.trans_lt hc
  obtain ⟨z₀, hz, V, V1, s, hs, dV, dV1, hV, eV⟩ :=
    exists_touch (hf.continuousOn isOpen_Ioi) (not_convex_of_gt hf hc)
  intro t₀ ht U U1 r dU dU1 hU eU
  exact test_of_touch hW ht hz c0 hs dU dU1 hU eU dV dV1 hV eV

lemma shear_ratio {t : ℝ} (ht : 1 ≤ t) {τ : ℝ} (hτ : τ^2 = (t-1)^2/t) :
    lam1 !![1, τ; 0, 1] / lam2 !![1, τ; 0, 1] = t := by
  have t0 : 0 < t := by linarith
  have s0 : 0 < √t := Real.sqrt_pos.2 t0
  have ss := Real.sq_sqrt t0.le
  obtain ⟨a, b⟩ := lam_unique (F := !![1, τ; 0, 1]) (x := √t) (y := 1/√t) (by positivity)
    (by rw [div_le_iff₀ s0]; nlinarith) (by simp [Matrix.det_fin_two]; field_simp)
    (by simp; rw [hτ, ss]; field_simp; ring)
  rw [a, b]; field_simp; exact ss

lemma mono_of_rankOne {h f : ℝ → ℝ}
    (hW : RankOneConvex (fun F => h (lam1 F / lam2 F) + f F.det)) : MonotoneOn h (Ici 1) := by
  intro t₁ h1 t₂ h2 h12
  have h1 : 1 ≤ t₁ := h1
  have h2 : 1 ≤ t₂ := h2
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  have p1 : 0 < t₁ := by linarith
  have p2 : 0 < t₂ := by linarith
  set τ₁ := √((t₁-1)^2/t₁)
  set τ₂ := √((t₂-1)^2/t₂)
  have e1 : τ₁^2 = (t₁-1)^2/t₁ := Real.sq_sqrt (by positivity)
  have e2 : τ₂^2 = (t₂-1)^2/t₂ := Real.sq_sqrt (by positivity)
  have q1 : 0 ≤ τ₁ := Real.sqrt_nonneg _
  have q2 : 0 < τ₂ := Real.sqrt_pos.2 (by have : 0 < t₂ - 1 := by linarith
                                          positivity)
  have q12 : τ₁ ≤ τ₂ := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ p1 p2]
    have : 0 ≤ (t₂ - t₁) * (t₁ * t₂ - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have := hW !![1, -τ₂; 0, 1] !![1, τ₂; 0, 1] (by simp [Matrix.det_fin_two])
    (by simp [Matrix.det_fin_two]) (by simp [Matrix.det_fin_two]) ((τ₁+τ₂)/(2*τ₂))
    (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have e : (1 - (τ₁+τ₂)/(2*τ₂)) • !![1, -τ₂; 0, 1] + ((τ₁+τ₂)/(2*τ₂)) • !![1, τ₂; 0, 1]
      = !![1, τ₁; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
    field_simp; ring
  rw [e] at this
  dsimp only at this
  rw [shear_ratio h1 e1, shear_ratio h2 (by rw [neg_sq]; exact e2), shear_ratio h2 e2] at this
  simp [Matrix.det_fin_two] at this
  linarith

/-- The conditions for all `c > c_f` give polyconvexity. -/
theorem poly_of_visc {h f : ℝ → ℝ} (hc : ContinuousOn h (Ici 1)) (hf : ConvexOn ℝ (Ioi 0) f)
    (hm : MonotoneOn h (Ici 1)) (hv : ∀ c, cvol f < c → Visc c h) :
    Polyconvex (fun F => h (lam1 F / lam2 F) + f F.det) := by
  obtain ⟨c0, hconv⟩ := cvol_mem hf
  refine poly_of_tendsto (Wn := fun n F => (h (lam1 F / lam2 F)
      - (cvol f + 1/((n:ℝ)+1)) * Real.log F.det) + (f F.det + cvol f * Real.log F.det)) ?_ ?_
  · intro n
    have : 0 < 1/((n:ℝ)+1) := by positivity
    exact (poly_clog (by linarith) hc hm (hv _ (by linarith))).add (poly_det hconv)
  · intro F _
    have l := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log F.det)
    have := l.const_sub (h (lam1 F / lam2 F) + f F.det)
    rw [zero_mul, sub_zero] at this
    refine this.congr fun n => ?_
    ring

/-- **Theorem 1.1.** -/
theorem rankOneConvex_imp_polyconvex {h f : ℝ → ℝ} (hh : ContinuousOn h (Ici 1))
    (hf : ConvexOn ℝ (Ioi 0) f)
    (hW : RankOneConvex (fun F => h (lam1 F / lam2 F) + f F.det)) :
    Polyconvex (fun F => h (lam1 F / lam2 F) + f F.det) :=
  poly_of_visc hh hf (mono_of_rankOne hW) fun _ hc => visc_of_rankOne hf hW hc

/-- Polyconvex functions are rank-one convex. -/
theorem Polyconvex.rankOneConvex {W : M2 → ℝ} (h : Polyconvex W) : RankOneConvex W := by
  obtain ⟨G, hG, h⟩ := h
  intro F K hF hK hd θ h0 h1
  have e : ((1-θ) • F + θ • K).det = (1-θ) * F.det + θ * K.det := by
    rw [Matrix.det_fin_two] at hd ⊢
    rw [Matrix.det_fin_two F, Matrix.det_fin_two K]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hd ⊢
    linear_combination (-(θ*(1-θ))) * hd
  have := hG.2 (show (F, F.det) ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)) from ⟨mem_univ _, hF⟩)
    (show (K, K.det) ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)) from ⟨mem_univ _, hK⟩)
    (sub_nonneg.2 h1) h0 (by ring)
  have hp : 0 < (1-θ) * F.det + θ * K.det := by
    rcases h0.eq_or_lt with r | r
    · rw [← r]; simpa using hF
    · have := mul_pos r hK; have := mul_nonneg (sub_nonneg.2 h1) hF.le; linarith
  rw [h _ (by rw [e]; exact hp), h F hF, h K hK, e]
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this

/-! ### The criterion (Theorem 1.2) -/

lemma rhs_mono_c {c c' t p : ℝ} (h0 : 0 ≤ c') (hc : c' < c) (ht : 1 < t) (hp : 0 ≤ p) :
    rhs c t p - c ≤ rhs c' t p - c' := by
  have t0 : 0 < t := by linarith
  have t1 : 0 < t - 1 := by linarith
  have cp : 0 < c := by linarith
  unfold rhs
  set N := max (c*(t+1) - t*p) 0 with hN
  set D := t*(t-1)*p + 2*c*(t+1) with hD
  set N' := max (c'*(t+1) - t*p) 0 with hN'
  set D' := t*(t-1)*p + 2*c'*(t+1) with hD'
  have Dp : 0 < D := by positivity
  have Dp' : 0 ≤ D' := by positivity
  have N0 : 0 ≤ N := le_max_right _ _
  have N0' : 0 ≤ N' := le_max_right _ _
  set Y := N / D with hY
  have Y0 : 0 ≤ Y := by positivity
  have hND : N * (c*(t+1) - t*p) = N^2 := by
    rcases le_total 0 (c*(t+1) - t*p) with w | w
    · rw [hN, max_eq_left w]; ring
    · rw [hN, max_eq_right w]; ring
  have e1 : 2 * N^2 / ((t+1)*D) = 2 * (2 * (Y * (c*(t+1) - t*p)) - Y^2 * D) / (t+1) := by
    have : Y * (c*(t+1) - t*p) = N^2/D := by rw [hY, div_mul_eq_mul_div, hND]
    rw [this, hY]; field_simp; ring
  have e2 : 2 * (2 * (Y * (c'*(t+1) - t*p)) - Y^2 * D') / (t+1) ≤ 2 * N'^2 / ((t+1)*D') := by
    have a : Y * (c'*(t+1) - t*p) ≤ Y * N' := by gcongr; exact le_max_left _ _
    rcases Dp'.eq_or_lt with w | w
    · have c0 : c' = 0 := by
        have : 0 ≤ t*(t-1)*p := by positivity
        have : 0 ≤ c'*(t+1) := by positivity
        have : c'*(t+1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · linarith
      have : N' = 0 := by
        rw [hN', c0]; apply max_eq_right; have := mul_nonneg t0.le hp; linarith
      rw [this, mul_zero] at a
      rw [← w, this]
      simp only [mul_zero, sub_zero, div_zero]
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith
    · have b : 2*(Y*N') - Y^2*D' ≤ N'^2/D' := by
        rw [le_div_iff₀ w]; nlinarith [sq_nonneg (Y*D' - N')]
      calc _ ≤ 2 * (N'^2/D') / (t+1) := by gcongr; linarith
        _ = _ := by field_simp
  have e3 : 2 * (2 * (Y * (c*(t+1) - t*p)) - Y^2 * D) / (t+1) - c
      = 2 * (2 * (Y * (c'*(t+1) - t*p)) - Y^2 * D') / (t+1) - c' - (c-c')*(1-2*Y)^2 := by
    rw [hD, hD']; field_simp; ring
  have : 0 ≤ (c-c')*(1-2*Y)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- For `C²` functions the pointwise condition with `c'` gives the touching condition, `c > c'`. -/
lemma visc_of_C2 {h h1 h2 : ℝ → ℝ} (d1 : ∀ t, 1 < t → HasDerivAt h (h1 t) t)
    (d2 : ∀ t, 1 < t → HasDerivAt h1 (h2 t) t) {c c' : ℝ} (h0 : 0 ≤ c') (hc : c' ≤ c)
    (H : ∀ t, 1 < t → TestIneq c' t (h1 t) (h2 t)) : Visc c h := by
  intro t₀ ht U U1 r dU dU1 hU eU
  have e : U1 t₀ - h1 t₀ = 0 := by
    have m : IsLocalMin (fun t => U t - h t) t₀ := by
      filter_upwards [hU] with t q
      rw [← eU]; linarith
    exact m.hasDerivAt_eq_zero (dU.self_of_nhds.sub (d1 t₀ ht))
  have hr : h2 t₀ ≤ r := by
    have T : Tendsto (fun τ : ℝ => t₀ + τ) (𝓝 0) (𝓝 t₀) := by
      have : ContinuousAt (fun τ : ℝ => t₀ + τ) 0 := by fun_prop
      simpa [ContinuousAt] using this
    have T' : Tendsto (fun τ : ℝ => t₀ + -τ) (𝓝 0) (𝓝 t₀) := by
      have : ContinuousAt (fun τ : ℝ => t₀ + -τ) 0 := by fun_prop
      simpa [ContinuousAt] using this
    have := second_order (φ := fun τ => U (t₀+τ) - h (t₀+τ))
      (φ1 := fun τ => U1 (t₀+τ) - h1 (t₀+τ)) (r := r - h2 t₀) ?_ ?_ ?_
    · linarith
    · filter_upwards [T.eventually dU, T.eventually (lt_mem_nhds ht)] with τ a b
      exact (a.comp_const_add t₀ τ).sub ((d1 _ b).comp_const_add t₀ τ)
    · exact (HasDerivAt.comp_const_add t₀ 0 (by simpa using dU1)).sub
        (HasDerivAt.comp_const_add t₀ 0 (by simpa using d2 t₀ ht))
    · filter_upwards [T.eventually hU, T'.eventually hU] with τ a b
      simp only [add_zero, eU, sub_self, mul_zero]; linarith
  obtain ⟨a, b⟩ := H t₀ ht
  have e' : U1 t₀ = h1 t₀ := by linarith
  rw [e']
  refine ⟨a, ?_⟩
  have : t₀^2 * h2 t₀ ≤ t₀^2 * r := by gcongr
  rcases hc.eq_or_lt with rfl | hc
  · linarith
  · have := rhs_mono_c h0 hc ht a
    linarith

lemma test_limit {c' t p r : ℝ} (h0 : 0 ≤ c') (ht : 1 < t)
    (H : ∀ c, c' < c → TestIneq c t p r) : TestIneq c' t p r := by
  have t0 : 0 < t := by linarith
  have t1 : 0 < t - 1 := by linarith
  have hp := (H (c'+1) (by linarith)).1
  have im : ∀ᶠ c in 𝓝[>] c', rhs c t p ≤ t^2*r + c := by
    filter_upwards [self_mem_nhdsWithin] with c hc using (H c hc).2
  have r1 : Tendsto (fun c => t^2*r + c) (𝓝[>] c') (𝓝 (t^2*r + c')) :=
    ((continuous_const.add continuous_id).tendsto c').mono_left nhdsWithin_le_nhds
  refine ⟨hp, ?_⟩
  rcases h0.eq_or_lt with rfl | h
  · have : rhs 0 t p = 0 := by
      unfold rhs
      rw [max_eq_right (by have := mul_nonneg t0.le hp; linarith)]; simp
    rw [this]
    refine ge_of_tendsto r1 ?_
    filter_upwards [im, self_mem_nhdsWithin] with c a hc
    have hc : 0 < c := hc
    refine le_trans ?_ a
    unfold rhs; positivity
  · refine le_of_tendsto_of_tendsto ?_ r1 im
    have : ContinuousAt (fun c => rhs c t p) c' := by
      unfold rhs
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      positivity
    exact this.tendsto.mono_left nhdsWithin_le_nhds

/-- **Theorem 1.2.** For `h` continuous on `[1,∞)`, `C²` on `(1,∞)` and `f` convex, rank-one
convexity, polyconvexity and the one-variable condition (1.4) with `c = c_f` are equivalent.
(If `c = 0` the right side is `0`.) -/
theorem criterion {h f : ℝ → ℝ} (hh : ContinuousOn h (Ici 1)) (h2 : ContDiffOn ℝ 2 h (Ioi 1))
    (hf : ConvexOn ℝ (Ioi 0) f) :
    List.TFAE [
      RankOneConvex (fun F => h (lam1 F / lam2 F) + f F.det),
      Polyconvex (fun F => h (lam1 F / lam2 F) + f F.det),
      ∀ t : ℝ, 1 < t → 0 ≤ deriv h t ∧
        2 * (max (cvol f * (t+1) - t * deriv h t) 0)^2
            / ((t+1) * (t * (t-1) * deriv h t + 2 * cvol f * (t+1)))
          ≤ t^2 * deriv (deriv h) t + cvol f] := by
  have d1 : ∀ t, 1 < t → HasDerivAt h (deriv h t) t := fun t ht =>
    ((h2.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have h2' : ContDiffOn ℝ 1 (deriv h) (Ioi 1) :=
    h2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have d2 : ∀ t, 1 < t → HasDerivAt (deriv h) (deriv (deriv h) t) t := fun t ht =>
    ((h2'.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  tfae_have 1 → 2 := rankOneConvex_imp_polyconvex hh hf
  tfae_have 2 → 1 := Polyconvex.rankOneConvex
  tfae_have 1 → 3 := by
    intro hW t ht
    refine test_limit (cvol_mem hf).1 ht fun c hc => ?_
    exact visc_of_rankOne hf hW hc t ht h (deriv h) _
      (by filter_upwards [lt_mem_nhds ht] with s hs using d1 s hs) (d2 t ht)
      (Eventually.of_forall fun _ => le_rfl) rfl
  tfae_have 3 → 2 := by
    intro H
    refine poly_of_visc hh hf ?_ fun c hc => visc_of_C2 d1 d2 (cvol_mem hf).1 hc.le H
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hh ?_ ?_
    · rw [interior_Ici]; exact h2.differentiableOn (by norm_num)
    · intro t ht; rw [interior_Ici] at ht; exact (H t ht).1
  tfae_finish

end Split
