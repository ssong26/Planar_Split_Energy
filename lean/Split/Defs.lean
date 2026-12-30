module
public import Mathlib
@[expose] public section
/-! Definitions: singular values, rank-one convexity, polyconvexity on GL⁺(2). -/
open Set
namespace Split

/-- Real 2×2 matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

/-- `2|a₊|`, the sum of the singular values if `det F > 0`. -/
noncomputable def sP (F : M2) : ℝ := √((F 0 0 + F 1 1)^2 + (F 1 0 - F 0 1)^2)
/-- `2|a₋|`, the difference of the singular values if `det F > 0`. -/
noncomputable def sM (F : M2) : ℝ := √((F 0 0 - F 1 1)^2 + (F 1 0 + F 0 1)^2)
/-- The larger singular value (of a matrix with positive determinant). -/
noncomputable def lam1 (F : M2) : ℝ := (sP F + sM F) / 2
/-- The smaller singular value (of a matrix with positive determinant). -/
noncomputable def lam2 (F : M2) : ℝ := (sP F - sM F) / 2

/-- `W` is convex along all segments in GL⁺(2) whose direction has rank at most one. -/
def RankOneConvex (W : M2 → ℝ) : Prop :=
  ∀ F G : M2, 0 < F.det → 0 < G.det → (G - F).det = 0 → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    W ((1 - θ) • F + θ • G) ≤ (1 - θ) * W F + θ * W G

/-- `W F = G (F, det F)` on GL⁺(2) with `G` convex on `M2 × (0,∞)`. -/
def Polyconvex (W : M2 → ℝ) : Prop :=
  ∃ G : M2 × ℝ → ℝ, ConvexOn ℝ (univ ×ˢ Ioi 0) G ∧ ∀ F : M2, 0 < F.det → W F = G (F, F.det)

/-! ### Singular values -/

lemma sP_sq (F : M2) : sP F ^ 2 = (F 0 0 + F 1 1)^2 + (F 1 0 - F 0 1)^2 :=
  Real.sq_sqrt (by positivity)
lemma sM_sq (F : M2) : sM F ^ 2 = (F 0 0 - F 1 1)^2 + (F 1 0 + F 0 1)^2 :=
  Real.sq_sqrt (by positivity)
lemma sP_nonneg (F : M2) : 0 ≤ sP F := Real.sqrt_nonneg _
lemma sM_nonneg (F : M2) : 0 ≤ sM F := Real.sqrt_nonneg _

lemma lam_mul (F : M2) : lam1 F * lam2 F = F.det := by
  have h1 := sP_sq F; have h2 := sM_sq F
  rw [Matrix.det_fin_two]; unfold lam1 lam2; nlinarith

lemma lam_sq_add (F : M2) :
    lam1 F ^ 2 + lam2 F ^ 2 = F 0 0 ^ 2 + F 0 1 ^ 2 + F 1 0 ^ 2 + F 1 1 ^ 2 := by
  have h1 := sP_sq F; have h2 := sM_sq F
  unfold lam1 lam2; nlinarith

lemma lam2_le_lam1 (F : M2) : lam2 F ≤ lam1 F := by
  have := sM_nonneg F; unfold lam1 lam2; linarith

lemma lam1_nonneg (F : M2) : 0 ≤ lam1 F := by
  have := sM_nonneg F; have := sP_nonneg F; unfold lam1; linarith

lemma lam2_pos {F : M2} (h : 0 < F.det) : 0 < lam2 F := by
  have h0 := lam_mul F
  by_contra hc
  have := mul_nonneg (lam1_nonneg F) (neg_nonneg.2 (not_lt.1 hc))
  linarith

lemma lam1_pos {F : M2} (h : 0 < F.det) : 0 < lam1 F := (lam2_pos h).trans_le (lam2_le_lam1 F)

/-- `lam1 F ^ 2`, `lam2 F ^ 2` are the eigenvalues of `Fᵀ F`, with multiplicity: so for
`det F > 0` the numbers `lam1 F ≥ lam2 F > 0` are the singular values. -/
theorem charpoly_transpose_mul (F : M2) :
    (F.transpose * F).charpoly =
      (Polynomial.X - Polynomial.C (lam1 F ^ 2)) * (Polynomial.X - Polynomial.C (lam2 F ^ 2)) := by
  have h1 := lam_mul F; have h2 := lam_sq_add F
  have hd : (F.transpose * F).det = lam1 F ^ 2 * lam2 F ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← h1]; ring
  have ht : (F.transpose * F).trace = lam1 F ^ 2 + lam2 F ^ 2 := by
    rw [h2]; simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [Matrix.charpoly_fin_two, hd, ht]; simp only [map_add, map_mul]; ring

/-- Uniqueness: numbers `x ≥ y > 0` with the right product and sum of squares. -/
lemma lam_unique {F : M2} {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) (h1 : x * y = F.det)
    (h2 : x^2 + y^2 = F 0 0 ^ 2 + F 0 1 ^ 2 + F 1 0 ^ 2 + F 1 1 ^ 2) :
    lam1 F = x ∧ lam2 F = y := by
  have hd := Matrix.det_fin_two F
  have a : sP F = x + y := by
    unfold sP; rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by linarith)]; nlinarith
  have b : sM F = x - y := by
    unfold sM; rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by linarith)]; nlinarith
  unfold lam1 lam2; rw [a, b]; constructor <;> ring

end Split
