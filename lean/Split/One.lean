module
public import Split.Crit
@[expose] public section
/-! Proposition 1.7: energies `φ(λ₁) + f(det F)` and `ψ(λ₂) λ₁ + f(det F)`; the Shield
transformation. -/
open Set Filter Topology
namespace Split

lemma det_seg {F K : M2} (hd : (K - F).det = 0) (θ : ℝ) :
    ((1-θ) • F + θ • K).det = (1-θ) * F.det + θ * K.det := by
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.det_fin_two F, Matrix.det_fin_two K]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hd ⊢
  linear_combination (-(θ*(1-θ))) * hd

lemma seg_pos {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 < (1-θ) * a + θ * b := by
  rcases h0.eq_or_lt with r | r
  · rw [← r]; simpa using ha
  · have := mul_pos r hb; have := mul_nonneg (sub_nonneg.2 h1) ha.le; linarith

lemma RankOneConvex.congr {W V : M2 → ℝ} (h : RankOneConvex W)
    (e : ∀ F : M2, 0 < F.det → V F = W F) : RankOneConvex V := by
  intro F K hF hK hd θ h0 h1
  rw [e F hF, e K hK, e _ (by rw [det_seg hd]; exact seg_pos hF hK h0 h1)]
  exact h F K hF hK hd θ h0 h1

/-! ### Part (i) -/

lemma convexOn_of_seg {g : ℝ → ℝ} (h : ∀ x y : ℝ, 0 < x → 0 < y → ∀ θ, 0 ≤ θ → θ ≤ 1 →
    g ((1-θ)*x + θ*y) ≤ (1-θ) * g x + θ * g y) : ConvexOn ℝ (Ioi 0) g := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  exact h x y hx hy b hb (by linarith)

variable {φ f : ℝ → ℝ}

lemma one_f (hW : RankOneConvex (fun F => φ (lam1 F) + f F.det)) : ConvexOn ℝ (Ioi 0) f := by
  refine convexOn_of_seg fun z w hz hw θ h0 h1 => ?_
  set x := 1 + z + w with hx
  have x0 : 0 < x := by positivity
  have key : ∀ v, 0 < v → v ≤ z + w → (!![x, 0; 0, v/x] : M2).det = v ∧
      lam1 (!![x, 0; 0, v/x] : M2) = x := by
    intro v hv hvz
    have d : (!![x, 0; 0, v/x] : M2).det = v := by
      rw [Matrix.det_fin_two]; simp; field_simp
    refine ⟨d, (lam_unique (y := v/x) (by positivity) ?_ ?_ ?_).1⟩
    · rw [div_le_iff₀ x0]; nlinarith
    · rw [d]; field_simp
    · simp
  have kz := key z hz (by linarith)
  have kw := key w hw (by linarith)
  have p := seg_pos hz hw h0 h1
  have km := key ((1-θ)*z+θ*w) p (by nlinarith)
  have := hW !![x, 0; 0, z/x] !![x, 0; 0, w/x] (by rw [kz.1]; exact hz) (by rw [kw.1]; exact hw)
    (by rw [Matrix.det_fin_two]; simp) θ h0 h1
  have e : (1-θ) • (!![x, 0; 0, z/x] : M2) + θ • !![x, 0; 0, w/x]
      = !![x, 0; 0, ((1-θ)*z+θ*w)/x] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  dsimp only at this
  rw [e, kz.1, kz.2, kw.1, kw.2, km.1, km.2] at this
  linarith

lemma one_mono (hW : RankOneConvex (fun F => φ (lam1 F) + f F.det)) : MonotoneOn φ (Ioi 0) := by
  intro r hr s hs hrs
  have hr : 0 < r := hr
  have hs : 0 < s := hs
  set τ := s - r^2/s with hτ
  have dF : ∀ σ : ℝ, (!![r, σ; 0, r] : M2).det = r^2 := fun σ => by
    rw [Matrix.det_fin_two]; simp; ring
  have key : ∀ σ : ℝ, σ^2 = τ^2 → lam1 (!![r, σ; 0, r] : M2) = s := by
    intro σ hσ
    refine (lam_unique (y := r^2/s) (by positivity) ?_ ?_ ?_).1
    · rw [div_le_iff₀ hs]; nlinarith
    · rw [dF]; field_simp
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hσ, hτ]; field_simp; ring
  have k0 : lam1 (!![r, 0; 0, r] : M2) = r :=
    (lam_unique (y := r) hr le_rfl (by rw [dF]; ring) (by simp)).1
  have := hW !![r, τ; 0, r] !![r, -τ; 0, r] (by rw [dF]; positivity) (by rw [dF]; positivity)
    (by rw [Matrix.det_fin_two]; simp) (1/2) (by norm_num) (by norm_num)
  have e : (1-1/2:ℝ) • (!![r, τ; 0, r] : M2) + (1/2:ℝ) • !![r, -τ; 0, r] = !![r, 0; 0, r] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  dsimp only at this
  rw [e, dF, dF, dF, k0, key τ rfl, key (-τ) (by ring)] at this
  linarith

lemma one_conv (hφ : ContinuousOn φ (Ioi 0))
    (hW : RankOneConvex (fun F => φ (lam1 F) + f F.det)) : ConvexOn ℝ (Ioi 0) φ := by
  refine convexOn_of_seg fun r s hr hs θ h0 h1 => ?_
  let A : ℝ → ℝ → M2 := fun τ k => !![r+τ, k*τ; -(k*τ), k^2*(r-τ)]
  have dA : ∀ τ k, (A τ k).det = k^2*r^2 := fun τ k => by
    rw [Matrix.det_fin_two]; simp [A]; ring
  have lim : ∀ τ, 0 < r + τ → Tendsto (fun k => φ (lam1 (A τ k))) (𝓝[>] 0) (𝓝 (φ (r+τ))) := by
    intro τ hτ
    have c : Continuous (fun k => lam1 (A τ k)) := by
      unfold lam1 sP sM
      simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      fun_prop
    have v : lam1 (A τ 0) = r + τ := by
      unfold lam1 sP sM
      simp [A, Real.sqrt_sq hτ.le]
    have a := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [v] at a
    exact ((hφ.continuousAt (Ioi_mem_nhds hτ)).tendsto).comp a
  have p := seg_pos hr hs h0 h1
  have l0 := lim 0 (by linarith)
  have l1 := lim (s-r) (by linarith)
  have lm := lim (θ*(s-r)) (by linarith)
  have := le_of_tendsto_of_tendsto lm ((l0.const_mul (1-θ)).add (l1.const_mul θ)) ?_
  · convert this using 2 <;> ring_nf
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hk : 0 < k := hk
    have := hW (A 0 k) (A (s-r) k) (by rw [dA]; positivity) (by rw [dA]; positivity)
      (by rw [Matrix.det_fin_two]; simp [A]; ring) θ h0 h1
    have e : (1-θ) • A 0 k + θ • A (s-r) k = A (θ*(s-r)) k := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
    dsimp only at this
    rw [e, dA, dA, dA] at this
    linarith

lemma poly_lam1 : Polyconvex lam1 := by
  refine ⟨fun x => lam1 x.1, ⟨convex_univ.prod (convex_Ioi 0), ?_⟩, fun _ _ => rfl⟩
  intro x _ y _ a b ha hb _
  exact lam1_conv x.1 y.1 ha hb

/-- A convex nondecreasing function on `(0,∞)` has supporting lines of nonnegative slope. -/
lemma exists_support (hc : ConvexOn ℝ (Ioi 0) φ) (hm : MonotoneOn φ (Ioi 0)) {r : ℝ}
    (hr : 0 < r) : ∃ m : ℝ, 0 ≤ m ∧ ∀ s, 0 < s → φ r + m * (s - r) ≤ φ s := by
  let S : Set ℝ := (fun s => (φ r - φ s)/(r - s)) '' Ioo 0 r
  have ub : ∀ u, r < u → ∀ y ∈ S, y ≤ (φ u - φ r)/(u - r) := by
    rintro u hu _ ⟨s, hs, rfl⟩
    exact hc.slope_mono_adjacent hs.1 (hr.trans hu) hs.2 hu
  have ne : S.Nonempty := ⟨_, r/2, ⟨by positivity, by linarith⟩, rfl⟩
  have bd : BddAbove S := ⟨_, ub (r+1) (by linarith)⟩
  refine ⟨sSup S, ?_, fun s hs => ?_⟩
  · refine le_csSup_of_le bd ⟨r/2, ⟨by positivity, by linarith⟩, rfl⟩ ?_
    have := hm (show r/2 ∈ Ioi (0:ℝ) from by simpa using hr) hr (by linarith)
    exact div_nonneg (by linarith) (by linarith)
  · rcases lt_trichotomy s r with h | rfl | h
    · have := le_csSup bd ⟨s, ⟨hs, h⟩, rfl⟩
      dsimp only at this
      rw [div_le_iff₀ (by linarith)] at this
      linarith
    · simp
    · have := csSup_le ne (ub s h)
      rw [le_div_iff₀ (by linarith)] at this
      linarith

lemma poly_one (hc : ConvexOn ℝ (Ioi 0) φ) (hm : MonotoneOn φ (Ioi 0)) :
    Polyconvex (fun F => φ (lam1 F)) := by
  refine poly_of_support fun F₀ h => ?_
  obtain ⟨m, m0, hs⟩ := exists_support hc hm (lam1_pos h)
  refine ⟨fun F => (φ (lam1 F₀) - m * lam1 F₀) + m * lam1 F, (poly_const _).add (poly_lam1.smul m0),
    by ring, fun F hF => ?_⟩
  have := hs _ (lam1_pos hF)
  linarith

/-- Proposition 1.7 (i). -/
theorem one_i (hφ : ContinuousOn φ (Ioi 0)) :
    List.TFAE [
      RankOneConvex (fun F => φ (lam1 F) + f F.det),
      Polyconvex (fun F => φ (lam1 F) + f F.det),
      ConvexOn ℝ (Ioi 0) f ∧ ConvexOn ℝ (Ioi 0) φ ∧ MonotoneOn φ (Ioi 0)] := by
  tfae_have 1 → 3 := fun h => ⟨one_f h, one_conv hφ h, one_mono h⟩
  tfae_have 3 → 2 := fun h => (poly_one h.2.1 h.2.2).add (poly_det h.1)
  tfae_have 2 → 1 := fun h => h.rankOneConvex
  tfae_finish

/-! ### The Shield transformation -/

/-- `W#(F) = det F · W(F⁻¹)`. -/
noncomputable def shield (W : M2 → ℝ) (F : M2) : ℝ := F.det * W F⁻¹

lemma det_inv' (F : M2) : (F⁻¹).det = 1 / F.det := by rw [Matrix.det_nonsing_inv]; simp

lemma shield_shield (W : M2 → ℝ) {F : M2} (h : 0 < F.det) : shield (shield W) F = W F := by
  unfold shield
  rw [det_inv', Matrix.nonsing_inv_nonsing_inv F (isUnit_iff_ne_zero.2 h.ne')]
  field_simp

lemma inv_eq (F : M2) : F⁻¹ = (1 / F.det) • F.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', one_div]

theorem RankOneConvex.shield {W : M2 → ℝ} (h : RankOneConvex W) : RankOneConvex (shield W) := by
  intro F K hF hK hd θ h0 h1
  have dm := det_seg hd θ
  have p := seg_pos hF hK h0 h1
  set e := (1-θ) * F.det + θ * K.det with he
  have q0 : 0 ≤ θ * K.det / e := by positivity
  have q1 : 1 - θ * K.det / e = (1-θ) * F.det / e := by
    rw [eq_div_iff p.ne', sub_mul, div_mul_cancel₀ _ p.ne', he]; ring
  have q2 : 0 ≤ (1-θ) * F.det / e := by
    have := sub_nonneg.2 h1
    positivity
  have r1 : (K⁻¹ - F⁻¹).det = 0 := by
    have : K⁻¹ - F⁻¹ = K⁻¹ * (F - K) * F⁻¹ := by
      rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hK.ne'),
        mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF.ne')]
      simp
    rw [this, Matrix.det_mul, Matrix.det_mul, ← neg_sub K F, Matrix.det_neg, hd]; simp
  have := h F⁻¹ K⁻¹ (by rw [det_inv']; positivity) (by rw [det_inv']; positivity) r1
    (θ * K.det / e) q0 (by linarith)
  have m : (1 - θ * K.det / e) • F⁻¹ + (θ * K.det / e) • K⁻¹ = ((1-θ) • F + θ • K)⁻¹ := by
    rw [q1, inv_eq F, inv_eq K, inv_eq ((1-θ) • F + θ • K), dm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> field_simp <;> ring
  rw [m, q1] at this
  unfold Split.shield
  rw [dm]
  calc e * W ((1-θ) • F + θ • K)⁻¹
      ≤ e * ((1-θ) * F.det / e * W F⁻¹ + θ * K.det / e * W K⁻¹) :=
        mul_le_mul_of_nonneg_left this p.le
    _ = _ := by field_simp

theorem Polyconvex.shield {W : M2 → ℝ} (h : Polyconvex W) : Polyconvex (shield W) := by
  obtain ⟨G, hG, h⟩ := h
  refine ⟨fun x => x.2 * G ((1/x.2) • x.1.adjugate, 1/x.2),
    ⟨convex_univ.prod (convex_Ioi 0), ?_⟩, ?_⟩
  · rintro ⟨X, c⟩ ⟨-, hc⟩ ⟨Y, d⟩ ⟨-, hd⟩ a b ha hb hab
    have hc : 0 < c := hc
    have hd : 0 < d := hd
    obtain rfl : a = 1 - b := by linarith
    have p := seg_pos hc hd hb (by linarith)
    set e := (1-b) * c + b * d with he
    have w1 : 0 ≤ (1-b) * c / e := by positivity
    have w2 : 0 ≤ b * d / e := by positivity
    have := hG.2 (show ((1/c) • X.adjugate, 1/c) ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)) from
      ⟨mem_univ _, by show 0 < 1/c; positivity⟩)
      (show ((1/d) • Y.adjugate, 1/d) ∈ (univ ×ˢ Ioi 0 : Set (M2 × ℝ)) from
      ⟨mem_univ _, by show 0 < 1/d; positivity⟩) w1 w2 (by rw [← add_div, ← he, div_self p.ne'])
    have m : ((1-b) * c / e) • ((1/c) • X.adjugate, 1/c) + (b * d / e) • ((1/d) • Y.adjugate, 1/d)
        = ((1/e) • ((1-b) • X + b • Y).adjugate, 1/e) := by
      refine Prod.ext ?_ ?_
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> field_simp <;>
          ring
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; field_simp; ring
    rw [m] at this
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this ⊢
    rw [← he]
    refine (mul_le_mul_of_nonneg_left this p.le).trans (le_of_eq ?_)
    field_simp
  · intro F hF
    show F.det * W F⁻¹ = F.det * G ((1/F.det) • F.adjugate, 1/F.det)
    rw [h _ (by rw [det_inv']; positivity), det_inv', inv_eq]

lemma lam_inv {F : M2} (h : 0 < F.det) : lam1 F⁻¹ = 1 / lam2 F ∧ lam2 F⁻¹ = 1 / lam1 F := by
  have l1 := lam1_pos h; have l2 := lam2_pos h; have l := lam2_le_lam1 F
  have m := lam_mul F
  refine lam_unique (by positivity) (one_div_le_one_div_of_le l2 l) ?_ ?_
  · rw [det_inv', ← m]; field_simp
  · have s := lam_sq_add F
    rw [inv_eq, ← m]
    simp [Matrix.adjugate_fin_two]
    field_simp
    linarith

/-! ### Part (ii) -/

variable {ψ : ℝ → ℝ}

lemma conv_persp {g : ℝ → ℝ} (h : ConvexOn ℝ (Ioi 0) g) :
    ConvexOn ℝ (Ioi 0) (fun z => z * g (1/z)) := by
  refine convexOn_of_seg fun c d hc hd θ h0 h1 => ?_
  have p := seg_pos hc hd h0 h1
  set e := (1-θ) * c + θ * d with he
  have w1 : 0 ≤ (1-θ) * c / e := by have := sub_nonneg.2 h1; positivity
  have w2 : 0 ≤ θ * d / e := by positivity
  have := h.2 (show 1/c ∈ Ioi (0:ℝ) from one_div_pos.2 hc)
    (show 1/d ∈ Ioi (0:ℝ) from one_div_pos.2 hd) w1 w2 (by rw [← add_div, ← he, div_self p.ne'])
  simp only [smul_eq_mul] at this
  rw [show (1-θ) * c / e * (1/c) + θ * d / e * (1/d) = 1/e by field_simp; ring] at this
  refine (mul_le_mul_of_nonneg_left this p.le).trans (le_of_eq ?_)
  field_simp

lemma conv_persp_iff {g : ℝ → ℝ} :
    ConvexOn ℝ (Ioi 0) (fun z => z * g (1/z)) ↔ ConvexOn ℝ (Ioi 0) g := by
  refine ⟨fun h => (conv_persp h).congr fun z hz => ?_, conv_persp⟩
  have hz : 0 < z := hz
  dsimp only
  rw [one_div_one_div]; field_simp

lemma mono_iff : MonotoneOn (fun r => r * ψ (1/r)) (Ioi 0) ↔ AntitoneOn (fun y => ψ y / y) (Ioi 0) := by
  constructor
  · intro h x hx y hy hxy
    have := h (show 1/y ∈ Ioi (0:ℝ) from one_div_pos.2 hy)
      (show 1/x ∈ Ioi (0:ℝ) from one_div_pos.2 hx) (one_div_le_one_div_of_le hx hxy)
    simp only [one_div_one_div] at this
    simpa [div_eq_inv_mul] using this
  · intro h x hx y hy hxy
    have := h (show 1/y ∈ Ioi (0:ℝ) from one_div_pos.2 hy)
      (show 1/x ∈ Ioi (0:ℝ) from one_div_pos.2 hx) (one_div_le_one_div_of_le hx hxy)
    simpa [div_eq_inv_mul] using this

lemma shield_ii {F : M2} (h : 0 < F.det) :
    shield (fun F => ψ (lam2 F) * lam1 F + f F.det) F
      = lam1 F * ψ (1 / lam1 F) + F.det * f (1 / F.det) := by
  have l2 := lam2_pos h
  unfold shield
  dsimp only
  rw [(lam_inv h).1, (lam_inv h).2, det_inv', mul_add]
  congr 1
  rw [← lam_mul]; field_simp

/-- Proposition 1.7 (ii). -/
theorem one_ii (hψ : ContinuousOn ψ (Ioi 0)) :
    List.TFAE [
      RankOneConvex (fun F => ψ (lam2 F) * lam1 F + f F.det),
      Polyconvex (fun F => ψ (lam2 F) * lam1 F + f F.det),
      ConvexOn ℝ (Ioi 0) f ∧ ConvexOn ℝ (Ioi 0) ψ ∧ AntitoneOn (fun y => ψ y / y) (Ioi 0)] := by
  have c : ContinuousOn (fun r => r * ψ (1/r)) (Ioi 0) := by
    refine continuousOn_id.mul (hψ.comp ?_ fun r hr => one_div_pos.2 hr)
    exact continuousOn_const.div continuousOn_id fun r hr => (ne_of_gt hr)
  have T := one_i (φ := fun r => r * ψ (1/r)) (f := fun z => z * f (1/z)) c
  tfae_have 1 → 3 := by
    intro h
    have := (T.out 1 3).1 (h.shield.congr fun F hF => (shield_ii hF).symm)
    exact ⟨conv_persp_iff.1 this.1, conv_persp_iff.1 this.2.1, mono_iff.1 this.2.2⟩
  tfae_have 3 → 2 := by
    intro h
    have h' : ConvexOn ℝ (Ioi 0) (fun z => z * f (1/z)) ∧ ConvexOn ℝ (Ioi 0) (fun r => r * ψ (1/r)) ∧
        MonotoneOn (fun r => r * ψ (1/r)) (Ioi 0) :=
      ⟨conv_persp_iff.2 h.1, conv_persp_iff.2 h.2.1, mono_iff.2 h.2.2⟩
    have := (T.out 3 2).1 h'
    have := (this.congr (V := Split.shield (fun F => ψ (lam2 F) * lam1 F + f F.det))
      fun F hF => shield_ii hF).shield
    exact this.congr fun F hF => (shield_shield (fun F => ψ (lam2 F) * lam1 F + f F.det) hF).symm
  tfae_have 2 → 1 := fun h => h.rankOneConvex
  tfae_finish

end Split
