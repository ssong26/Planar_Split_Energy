module
public import Split.Necessary
@[expose] public section
open Set Filter Topology
namespace Split

lemma Q_shear {x y p r s : ℝ} (hy : 0 < y) (hxy : y < x) :
    Q x y 0 1 0 0 p r s = p * (2 * x^2 / (x*y*(x^2-y^2))) := by
  have hx : 0 < x := hy.trans hxy
  have h : 0 < x - y := by linarith
  have e : x/y - 1/(x/y) = (x-y)*(x+y)/(x*y) := by field_simp; ring
  have e' : x^2 - y^2 = (x-y)*(x+y) := by ring
  unfold Q J1 N1 Nc zc
  dsimp only
  rw [e, e']
  field_simp
  ring

lemma Q_main {x y b p r s Y : ℝ} (hy : 0 < y) (hxy : y < x) (hb : b^2 = (1-Y)*Y*(x*y)) :
    Q x y (x*(1-Y)) b (-b) (-(y*Y)) p r s =
      (x/y)^2 * r + (x*y)^2 * s * (1-2*Y)^2 + 2*(x/y)*p*Y^2
        + 4*(x/y)*p*Y*(1-Y)/(x/y+1) := by
  have hx : 0 < x := hy.trans hxy
  have h : 0 < x - y := by linarith
  have e : x/y - 1/(x/y) = (x-y)*(x+y)/(x*y) := by field_simp; ring
  have j : J1 x y (x*(1-Y)) b (-b) (-(y*Y)) 0 = (x-y)*(x+y)/(x*y) := by
    unfold J1 N1 Nc zc; field_simp; ring
  unfold Q
  dsimp only
  rw [j, e, neg_sq, hb]
  have e2 : x/y+1 = (x+y)/y := by field_simp
  rw [e2]
  field_simp
  ring

/-- Rank-one convexity gives (1.4) for functions touching from above. -/
lemma test_of_touch {h f : ℝ → ℝ} (hW : RankOneConvex (fun F => h (lam1 F / lam2 F) + f F.det))
    {t₀ z₀ c : ℝ} (ht : 1 < t₀) (hz : 0 < z₀) (hc : 0 < c)
    {U U1 V V1 : ℝ → ℝ} {r s : ℝ} (hs : z₀^2 * s ≤ c)
    (dU : ∀ᶠ t in 𝓝 t₀, HasDerivAt U (U1 t) t) (dU1 : HasDerivAt U1 r t₀)
    (hU : ∀ᶠ t in 𝓝 t₀, h t ≤ U t) (eU : h t₀ = U t₀)
    (dV : ∀ᶠ z in 𝓝 z₀, HasDerivAt V (V1 z) z) (dV1 : HasDerivAt V1 s z₀)
    (hV : ∀ᶠ z in 𝓝 z₀, f z ≤ V z) (eV : f z₀ = V z₀) :
    TestIneq c t₀ (U1 t₀) r := by
  have t0 : 0 < t₀ := by linarith
  obtain ⟨x, y, hy, hxy, rfl, rfl⟩ : ∃ x y : ℝ, 0 < y ∧ y < x ∧ x / y = t₀ ∧ x * y = z₀ := by
    refine ⟨t₀ * √(z₀/t₀), √(z₀/t₀), by positivity, ?_, by field_simp, ?_⟩
    · have : 0 < √(z₀/t₀) := by positivity
      nlinarith
    · rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; field_simp
  have hx : 0 < x := hy.trans hxy
  have hp : 0 ≤ U1 (x/y) := by
    have q := line_test hW (a := 0) (b := 1) (c := 0) (d := 0) hy hxy (by ring)
      dU dU1 hU eU dV dV1 hV eV
    rw [Q_shear hy hxy] at q
    have : 0 < 2 * x^2 / (x*y*(x^2-y^2)) := by
      have : 0 < x^2-y^2 := by nlinarith
      positivity
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) this
    linarith
  refine ⟨hp, ?_⟩
  set t := x / y
  set p := U1 t
  set z := x * y
  have t1 : 0 < t - 1 := by linarith
  set N := max (c*(t+1) - t*p) 0 with hN
  set D := t*(t-1)*p + 2*c*(t+1) with hD
  have Dp : 0 < D := by positivity
  have N0 : 0 ≤ N := le_max_right _ _
  have tp : 0 ≤ t * p := by positivity
  have ND : N ≤ D := by
    refine max_le ?_ Dp.le
    have : 0 ≤ t*(t-1)*p := by positivity
    have : 0 < c*(t+1) := by positivity
    linarith
  set Y := N / D with hY
  have Y0 : 0 ≤ Y := by positivity
  have Y1 : Y ≤ 1 := (div_le_one Dp).2 ND
  have q := line_test hW (a := x*(1-Y)) (b := √((1-Y)*Y*(x*y))) (c := -√((1-Y)*Y*(x*y)))
      (d := -(y*Y)) hy hxy ?_ dU dU1 hU eU dV dV1 hV eV
  · rw [Q_main hy hxy (Real.sq_sqrt (by have := sub_nonneg.2 Y1; positivity))] at q
    change 0 ≤ t^2 * r + z^2 * s * (1-2*Y)^2 + 2*t*p*Y^2 + 4*t*p*Y*(1-Y)/(t+1) at q
    have a : z^2 * s * (1-2*Y)^2 ≤ c * (1-2*Y)^2 := by gcongr
    have hND : N * (c*(t+1) - t*p) = N^2 := by
      rcases le_total 0 (c*(t+1) - t*p) with w | w
      · rw [hN, max_eq_left w]; ring
      · rw [hN, max_eq_right w]; ring
    have hYD : Y * D = N := by rw [hY]; field_simp
    have e1 : rhs c t p = 2 * (Y * N) / (t+1) := by
      unfold rhs; rw [← hN, ← hD, hY]; field_simp
    have e2 : Y * (c*(t+1) - t*p) = Y * N := by
      rw [hY, div_mul_eq_mul_div, hND]; field_simp
    have e3 : Y^2 * D = Y * N := by rw [← hYD]; ring
    have e4 : c * (1-2*Y)^2 + 2*t*p*Y^2 + 4*t*p*Y*(1-Y)/(t+1)
        = c - 2 * (2 * (Y * (c*(t+1) - t*p)) - Y^2 * D) / (t+1) := by
      rw [hD]; field_simp; ring
    rw [e2, e3] at e4
    rw [e1]
    have : 2 * (2 * (Y * N) - Y * N) / (t+1) = 2 * (Y * N) / (t+1) := by ring
    linarith
  · have := Real.sq_sqrt (show 0 ≤ (1-Y)*Y*(x*y) by have := sub_nonneg.2 Y1; positivity)
    linear_combination this

/-- If `f + c log` is not convex, a `C²` function with `z² V'' ≤ c` touches `f` from above. -/
lemma exists_touch {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousOn f (Ioi 0))
    (hn : ¬ ConvexOn ℝ (Ioi 0) (fun z => f z + c * Real.log z)) :
    ∃ z₀ : ℝ, 0 < z₀ ∧ ∃ (V V1 : ℝ → ℝ) (s : ℝ), z₀^2 * s ≤ c ∧
      (∀ᶠ z in 𝓝 z₀, HasDerivAt V (V1 z) z) ∧ HasDerivAt V1 s z₀ ∧
      (∀ᶠ z in 𝓝 z₀, f z ≤ V z) ∧ f z₀ = V z₀ := by
  set g : ℝ → ℝ := fun z => f z + c * Real.log z with hg
  have gc : ContinuousOn g (Ioi 0) :=
    hf.add (continuousOn_const.mul (Real.continuousOn_log.mono fun z hz => ne_of_gt hz))
  have : ∃ x y a b : ℝ, 0 < x ∧ x < y ∧ 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      a * g x + b * g y < g (a * x + b * y) := by
    by_contra hcon
    push Not at hcon
    refine hn (LinearOrder.convexOn_of_lt (convex_Ioi 0) ?_)
    intro x hx y _ hxy a b ha hb hab
    exact hcon x y a b hx hxy ha hb hab
  obtain ⟨x, y, a, b, hx, hxy, ha, hb, hab, hlt⟩ := this
  have hb' : b = 1 - a := by linarith
  set w := a * x + b * y with hw
  have w1 : x < w := by rw [hw, hb']; nlinarith
  have w2 : w < y := by rw [hw, hb']; nlinarith
  set B := (g y - g x) / (y - x) with hB
  have hyx : 0 < y - x := by linarith
  have By : g x + B * (y - x) = g y := by rw [hB]; field_simp; ring
  have Bw : g x + B * (w - x) = a * g x + b * g y := by
    rw [← By, hw, hb']; ring
  set e := g w - (g x + B * (w - x)) with he
  have ep : 0 < e := by rw [he, Bw]; linarith
  set δ := e / (y-x)^2 with hδ
  have δp : 0 < δ := by positivity
  let G : ℝ → ℝ := fun z => g z - (g x + B * (z - x)) + δ * (z - x)^2
  have sub : Icc x y ⊆ Ioi 0 := fun z hz => hx.trans_le hz.1
  have Gc : ContinuousOn G (Icc x y) := ((gc.mono sub).sub (by fun_prop)).add (by fun_prop)
  obtain ⟨z₀, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨w, w1.le, w2.le⟩ Gc
  have m0 : G w ≤ G z₀ := hmax ⟨w1.le, w2.le⟩
  have Gw : e < G w := by
    have : 0 < δ * (w-x)^2 := by have := sub_pos.2 w1; positivity
    simp only [G]; linarith
  have Gx : G x = 0 := by simp [G]
  have Gy : G y = e := by
    simp only [G]; rw [By, hδ]; field_simp; ring
  have z1 : x < z₀ := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
  have z2 : z₀ < y := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
  have z0 : 0 < z₀ := by linarith
  refine ⟨z₀, z0, fun z => (g x + B * (z - x)) - δ * (z - x)^2 + G z₀ - c * Real.log z,
    fun z => B - δ * (2 * (z - x)) - c * z⁻¹, - (δ * 2) + c / z₀^2, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < z₀^2 * (δ*2) := by positivity
    have e : z₀^2 * (-(δ*2) + c/z₀^2) = c - z₀^2 * (δ*2) := by field_simp; ring
    linarith
  · filter_upwards [lt_mem_nhds z0] with z hz
    have h1 := (((hasDerivAt_id z).sub_const x).const_mul B).const_add (g x)
    have h2 := (((hasDerivAt_id z).sub_const x).pow 2).const_mul δ
    have h3 := (Real.hasDerivAt_log hz.ne').const_mul c
    refine (((h1.sub h2).add_const (G z₀)).sub h3).congr_deriv ?_
    simp
  · have h2 := (((hasDerivAt_id z₀).sub_const x).const_mul 2).const_mul δ
    have h3 := (hasDerivAt_inv z0.ne').const_mul c
    refine ((h2.const_sub B).sub h3).congr_deriv ?_
    simp; ring
  · filter_upwards [Ioo_mem_nhds z1 z2] with z hz
    have : G z ≤ G z₀ := hmax ⟨hz.1.le, hz.2.le⟩
    simp only [G, hg] at this ⊢; linarith
  · simp only [G, hg]; ring

end Split
