module
public import Split.Defs
@[expose] public section
open Set Filter Topology
namespace Split

lemma exists_perp (α β s : ℝ) (hs : 0 ≤ s) : ∃ p q : ℝ, α * p + β * q = 0 ∧ p^2 + q^2 = s := by
  by_cases h : α^2 + β^2 = 0
  · have ha : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hb : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    exact ⟨√s, 0, by simp [ha], by simp [Real.sq_sqrt hs]⟩
  · have hp : 0 < α^2 + β^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    refine ⟨√(s/(α^2+β^2)) * β, -√(s/(α^2+β^2)) * α, by ring, ?_⟩
    have := Real.sq_sqrt (show 0 ≤ s/(α^2+β^2) by positivity)
    calc _ = √(s/(α^2+β^2))^2 * (α^2+β^2) := by ring
      _ = s := by rw [this]; field_simp

/-- Lemma 2.1(a): every `(X,d)` is the midpoint of two points `(F, det F)`. -/
lemma exists_mid (X : M2) (d : ℝ) :
    ∃ M : M2, (X + M).det = d ∧ (X - M).det = d := by
  have key : ∃ p q r s : ℝ, X 1 1 * p + X 0 0 * s - X 1 0 * q - X 0 1 * r = 0 ∧
      p * s - q * r = d - X.det := by
    rcases le_total 0 (d - X.det) with h | h
    · obtain ⟨p, q, h1, h2⟩ := exists_perp (X 1 1 + X 0 0) (X 1 0 - X 0 1) _ h
      exact ⟨p, -q, q, p, by linarith, by linarith⟩
    · obtain ⟨p, q, h1, h2⟩ := exists_perp (X 1 1 - X 0 0) (- X 1 0 - X 0 1) _ (neg_nonneg.2 h)
      exact ⟨p, q, q, -p, by linarith, by linarith⟩
  obtain ⟨p, q, r, s, h1, h2⟩ := key
  rw [Matrix.det_fin_two] at h2
  refine ⟨!![p, q; r, s], ?_, ?_⟩ <;> rw [Matrix.det_fin_two] <;>
    simp [Matrix.add_apply, Matrix.sub_apply] <;> linarith

lemma cvx_mid {G : M2 × ℝ → ℝ} (hG : ConvexOn ℝ (univ ×ˢ Ioi 0) G) {X M : M2} {d : ℝ}
    (hd : 0 < d) (h1 : (X + M).det = d) (h2 : (X - M).det = d) :
    G (X, d) ≤ (G (X + M, (X + M).det) + G (X - M, (X - M).det)) / 2 := by
  rw [h1, h2]
  have a1 : (X + M, d) ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)) := ⟨mem_univ _, hd⟩
  have a2 : (X - M, d) ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)) := ⟨mem_univ _, hd⟩
  have := hG.2 a1 a2 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have e : (1/2 : ℝ) • (X + M, d) + (1/2 : ℝ) • (X - M, d) = (X, d) := by
    ext i j
    · simp; ring
    · simp; ring
  rw [e] at this
  simp only [smul_eq_mul] at this; linarith

/-- Lemma 2.1(b) in the form used: a function with polyconvex supports is polyconvex. -/
theorem poly_of_support {W : M2 → ℝ}
    (h : ∀ F₀ : M2, 0 < F₀.det → ∃ P : M2 → ℝ, Polyconvex P ∧ P F₀ = W F₀ ∧
      ∀ F : M2, 0 < F.det → P F ≤ W F) : Polyconvex W := by
  have h' : ∀ i : {F : M2 // 0 < F.det}, ∃ G : M2 × ℝ → ℝ, ConvexOn ℝ (univ ×ˢ Ioi 0) G ∧
      G (i.1, i.1.det) = W i.1 ∧ ∀ F : M2, 0 < F.det → G (F, F.det) ≤ W F := by
    rintro ⟨F₀, h0⟩
    obtain ⟨P, ⟨G, hG, hPG⟩, h1, h2⟩ := h F₀ h0
    exact ⟨G, hG, by rw [← hPG _ h0, h1], fun F hF => by rw [← hPG _ hF]; exact h2 F hF⟩
  choose G hG h1 h2 using h'
  have : Nonempty {F : M2 // 0 < F.det} := ⟨⟨1, by simp⟩⟩
  have bdd : ∀ x ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)), BddAbove (range fun i => G i x) := by
    rintro ⟨X, d⟩ ⟨-, hd⟩
    have hd : 0 < d := hd
    obtain ⟨M, m1, m2⟩ := exists_mid X d
    refine ⟨(W (X + M) + W (X - M)) / 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    have := cvx_mid (hG i) hd m1 m2
    have a := h2 i (X + M) (by rw [m1]; exact hd)
    have b := h2 i (X - M) (by rw [m2]; exact hd)
    dsimp only; linarith
  refine ⟨fun x => ⨆ i, G i x, ⟨(convex_univ.prod (convex_Ioi 0)), ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ciSup_le fun i => ((hG i).2 hx hy ha hb hab).trans ?_
    simp only [smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (bdd x hx) i) ha)
      (mul_le_mul_of_nonneg_left (le_ciSup (bdd y hy) i) hb)
  · intro F hF
    apply le_antisymm
    · rw [← h1 ⟨F, hF⟩]; exact le_ciSup (bdd (F, F.det) ⟨mem_univ _, hF⟩) ⟨F, hF⟩
    · exact ciSup_le fun i => h2 i F hF

/-- Lemma 2.1(c): pointwise limits. -/
theorem poly_of_tendsto {W : M2 → ℝ} {Wn : ℕ → M2 → ℝ} (h : ∀ n, Polyconvex (Wn n))
    (hl : ∀ F : M2, 0 < F.det → Tendsto (fun n => Wn n F) atTop (𝓝 (W F))) : Polyconvex W := by
  choose G hG hGW using h
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have up : ∀ x ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)), ∃ C, ∀ n, G n x ≤ C := by
    rintro ⟨X, d⟩ ⟨-, hd⟩
    have hd : 0 < d := hd
    obtain ⟨M, m1, m2⟩ := exists_mid X d
    have p1 : 0 < (X + M).det := by rw [m1]; exact hd
    have p2 : 0 < (X - M).det := by rw [m2]; exact hd
    obtain ⟨C1, hC1⟩ := (hl _ p1).bddAbove_range
    obtain ⟨C2, hC2⟩ := (hl _ p2).bddAbove_range
    refine ⟨(C1 + C2)/2, fun n => ?_⟩
    have := cvx_mid (hG n) hd m1 m2
    rw [← hGW n _ p1, ← hGW n _ p2] at this
    have a := hC1 ⟨n, rfl⟩; have b := hC2 ⟨n, rfl⟩
    dsimp only at a b; linarith
  have lo : ∀ x ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)), ∃ C, ∀ n, C ≤ G n x := by
    rintro ⟨X, d⟩ ⟨-, hd⟩
    have hd : 0 < d := hd
    let E : M2 := !![√d, 0; 0, √d]
    have hE : E.det = d := by simp [E, Matrix.det_fin_two, Real.mul_self_sqrt hd.le]
    have pE : 0 < E.det := by rw [hE]; exact hd
    obtain ⟨C1, hC1⟩ := up ((2:ℝ) • E - X, d) ⟨mem_univ _, hd⟩
    obtain ⟨C2, hC2⟩ := (hl _ pE).bddBelow_range
    refine ⟨2 * C2 - C1, fun n => ?_⟩
    have a1 : (X, d) ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)) := ⟨mem_univ _, hd⟩
    have a2 : ((2:ℝ) • E - X, d) ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)) := ⟨mem_univ _, hd⟩
    have := (hG n).2 a1 a2 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)
    have e : (1/2 : ℝ) • (X, d) + (1/2 : ℝ) • ((2:ℝ) • E - X, d) = (E, E.det) := by
      rw [hE]
      ext i j
      · simp; ring
      · simp; ring
    rw [e, ← hGW n _ pE] at this
    have a := hC2 ⟨n, rfl⟩; have b := hC1 n
    simp only [smul_eq_mul] at this
    dsimp only at a; linarith
  have lim : ∀ x ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)), ∃ l, Tendsto (fun n => G n x) U (𝓝 l) := by
    intro x hx
    obtain ⟨C, hC⟩ := up x hx; obtain ⟨c, hc⟩ := lo x hx
    have : ((U.map fun n => G n x : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc c C) := by
      rw [le_principal_iff]
      change ∀ᶠ y in ((U : Filter ℕ).map fun n => G n x), y ∈ Icc c C
      rw [eventually_map]
      exact Eventually.of_forall fun n => ⟨hc n, hC n⟩
    obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds _ this
    exact ⟨l, hl⟩
  classical
  choose! g hg using lim
  refine ⟨g, ⟨convex_univ.prod (convex_Ioi 0), ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hz := (convex_univ.prod (convex_Ioi (0:ℝ))) hx hy ha hb hab
    refine le_of_tendsto_of_tendsto (hg _ hz)
      (((hg x hx).const_smul a).add ((hg y hy).const_smul b)) ?_
    exact Eventually.of_forall fun n => (hG n).2 hx hy ha hb hab
  · intro F hF
    refine tendsto_nhds_unique ((hl F hF).mono_left hU) ?_
    have := hg (F, F.det) ⟨mem_univ _, hF⟩
    simpa only [hGW _ F hF] using this

lemma Polyconvex.congr {W V : M2 → ℝ} (h : Polyconvex W) (e : ∀ F : M2, 0 < F.det → V F = W F) :
    Polyconvex V := by
  obtain ⟨G, hG, h⟩ := h
  exact ⟨G, hG, fun F hF => (e F hF).trans (h F hF)⟩

lemma Polyconvex.add {W V : M2 → ℝ} (h : Polyconvex W) (h' : Polyconvex V) :
    Polyconvex (fun F => W F + V F) := by
  obtain ⟨G, hG, h⟩ := h; obtain ⟨G', hG', h'⟩ := h'
  exact ⟨G + G', hG.add hG', fun F hF => by dsimp only; rw [h F hF, h' F hF]; rfl⟩

lemma Polyconvex.smul {W : M2 → ℝ} (h : Polyconvex W) {c : ℝ} (hc : 0 ≤ c) :
    Polyconvex (fun F => c * W F) := by
  obtain ⟨G, hG, h⟩ := h
  exact ⟨fun x => c • G x, hG.smul hc, fun F hF => by dsimp only; rw [h F hF]; rfl⟩

lemma poly_det {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f) : Polyconvex (fun F => f F.det) := by
  refine ⟨fun x => f x.2, ⟨convex_univ.prod (convex_Ioi 0), ?_⟩, fun _ _ => rfl⟩
  intro x hx y hy a b ha hb hab
  exact hf.2 hx.2 hy.2 ha hb hab

lemma poly_const (c : ℝ) : Polyconvex (fun _ => c) := poly_det (f := fun _ => c)
  (convexOn_const c (convex_Ioi 0))

lemma sqrt_conv (a b c d : ℝ) : √((a + c)^2 + (b + d)^2) ≤ √(a^2 + b^2) + √(c^2 + d^2) := by
  have h1 := Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ c^2+d^2 by positivity)
  have p1 := Real.sqrt_nonneg (a^2+b^2); have p2 := Real.sqrt_nonneg (c^2+d^2)
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : a*c + b*d ≤ √(a^2+b^2) * √(c^2+d^2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (a*d - b*c)]
  nlinarith

lemma sqrt_hom {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) : √((t*a)^2 + (t*b)^2) = t * √(a^2+b^2) := by
  rw [show (t*a)^2 + (t*b)^2 = t^2 * (a^2+b^2) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq ht]

lemma sM_conv (X Y : M2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sM (a • X + b • Y) ≤ a * sM X + b * sM Y := by
  unfold sM
  rw [← sqrt_hom ha, ← sqrt_hom hb]
  refine le_trans (le_of_eq ?_) (sqrt_conv _ _ _ _)
  congr 1; simp; ring

lemma sP_conv (X Y : M2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sP (a • X + b • Y) ≤ a * sP X + b * sP Y := by
  unfold sP
  rw [← sqrt_hom ha, ← sqrt_hom hb]
  refine le_trans (le_of_eq ?_) (sqrt_conv _ _ _ _)
  congr 1; simp; ring

lemma lam1_conv (X Y : M2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lam1 (a • X + b • Y) ≤ a * lam1 X + b * lam1 Y := by
  have := sP_conv X Y ha hb; have := sM_conv X Y ha hb
  unfold lam1; linarith

lemma poly_sM : Polyconvex sM := by
  refine ⟨fun x => sM x.1, ⟨convex_univ.prod (convex_Ioi 0), ?_⟩, fun _ _ => rfl⟩
  intro x _ y _ a b ha hb _
  exact sM_conv x.1 y.1 ha hb

/-- `λ₁/λ₂ = |F|²/det F` is polyconvex. -/
lemma poly_ratio : Polyconvex (fun F => lam1 F / lam2 F) := by
  refine ⟨fun x => lam1 x.1 ^ 2 / x.2, ⟨convex_univ.prod (convex_Ioi 0), ?_⟩, ?_⟩
  · rintro ⟨X, c⟩ ⟨-, hc⟩ ⟨Y, d⟩ ⟨-, hd⟩ a b ha hb hab
    have hc : 0 < c := hc
    have hd : 0 < d := hd
    have h1 := lam1_conv X Y ha hb
    have h0 := lam1_nonneg (a • X + b • Y)
    have hp : 0 < a * c + b * d := by
      rcases ha.eq_or_lt with h | h
      · have : b = 1 := by linarith
        subst h; subst this; simpa using hd
      · have := mul_pos h hc; have := mul_nonneg hb hd.le; linarith
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
    have : lam1 (a • X + b • Y) ^ 2 ≤ (a * lam1 X + b * lam1 Y)^2 := pow_le_pow_left₀ h0 h1 2
    refine (div_le_div_of_nonneg_right this hp.le).trans ?_
    rw [div_le_iff₀ hp]
    have e : (a * (lam1 X^2/c) + b * (lam1 Y^2/d)) * (a*c + b*d) - (a * lam1 X + b * lam1 Y)^2
        = a*b*(lam1 X * d - lam1 Y * c)^2/(c*d) := by field_simp; ring
    have : 0 ≤ a*b*(lam1 X * d - lam1 Y * c)^2/(c*d) := by positivity
    linarith
  · intro F hF
    have := lam2_pos hF; have := lam1_pos hF
    simp only [← lam_mul F]; field_simp

end Split
