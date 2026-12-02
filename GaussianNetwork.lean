import Mathlib

/-!
# Optimal subway network (toy model): the small-length regime

Source: https://mathoverflow.net/questions/510391
Credit: Sudharsan Rajendiran

A subway network is a connected union of lines of total length `L` in the plane; its cost is
the expected distance from a standard bivariate normal random point to the closest point of
the network. Among the conjectures the question lists (from simulations and heuristics in
arXiv:1902.08786), the first one is: for very small `L` the optimal network is a single
straight line segment of length `L` centered at the origin. We state this one.

Conventions:
* the plane is `EuclideanSpace ℝ (Fin 2)`; the standard bivariate normal law has density
  `exp (-‖x‖^2 / 2) / (2π)` with respect to Lebesgue measure;
* a network of total length at most `L` is a compact connected set `N` with one-dimensional
  Hausdorff measure at most `L` (allowing `≤ L` instead of `= L` does not change the
  minimisation, since enlarging a network cannot increase its cost);
* by rotational symmetry the centered segment is taken along the first coordinate axis;
* very small `L` is read as: for all `L` in some interval `(0, L₀)` with `L₀ > 0`.
-/

namespace OMA.S_mo_510391

open MeasureTheory

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Standard bivariate normal density. -/
noncomputable def gaussDensity (x : Plane) : ℝ :=
  Real.exp (-(‖x‖ ^ 2) / 2) / (2 * Real.pi)

/-- Expected distance from a standard normal point to the network `N`. -/
noncomputable def cost (N : Set Plane) : ℝ :=
  ∫ x, Metric.infDist x N * gaussDensity x

/-- The segment of length `L` centered at the origin along the first axis. -/
noncomputable def centeredSegment (L : ℝ) : Set Plane :=
  segment ℝ (EuclideanSpace.single (0 : Fin 2) (-(L / 2)))
    (EuclideanSpace.single (0 : Fin 2) (L / 2))

end OMA.S_mo_510391


/- PlanePoint.lean -/
section

namespace MO510391

/-- A point in the Euclidean plane with the given two real coordinates. -/
def planePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

@[simp] theorem planePoint_zero (x y : ℝ) : planePoint x y 0 = x := rfl
@[simp] theorem planePoint_one (x y : ℝ) : planePoint x y 1 = y := rfl

theorem planePoint_coordinates (p : EuclideanSpace ℝ (Fin 2)) :
    planePoint (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

end MO510391

end

/- TentGeometry.lean -/
section

namespace MO510391

open Set MeasureTheory

theorem dist_planePoint (x y u v : ℝ) :
    dist (planePoint x y) (planePoint u v) = Real.sqrt ((x-u)^2 + (y-v)^2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem dist_planePoint_vertical (x y v : ℝ) :
    dist (planePoint x y) (planePoint x v) = |y-v| := by
  simp [dist_planePoint, Real.sqrt_sq_eq_abs]

theorem dist_planePoint_horizontal (x y u : ℝ) :
    dist (planePoint x y) (planePoint u y) = |x-u| := by
  simp [dist_planePoint, Real.sqrt_sq_eq_abs]

theorem planePoint_affineGraph_mem {l r u m c : ℝ} (hl : l ≤ u) (hr : u ≤ r) :
    planePoint u (m*u+c) ∈ segment ℝ (planePoint l (m*l+c)) (planePoint r (m*r+c)) := by
  by_cases h : l = r
  · have hu : u = l := le_antisymm (h ▸ hr) hl
    rw [hu]
    exact left_mem_segment ℝ _ _
  have hpos : 0 < r-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) h)
  let s := (u-l)/(r-l)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hl) hpos.le
  have hs1 : s ≤ 1 := (div_le_one₀ hpos).mpr (sub_le_sub_right hr _)
  have hlin : s*(r-l) = u-l := div_mul_cancel₀ _ hpos.ne'
  rw [segment_eq_image_lineMap]
  refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  ext i
  fin_cases i
  · change (1-s)*l+s*r = u
    linarith only [hlin]
  · change (1-s)*(m*l+c)+s*(m*r+c) = m*u+c
    linear_combination m * hlin

noncomputable def tentLeftArm (b a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (planePoint (-b) 0) (planePoint (-a) 0)

noncomputable def tentLeftLeg (a t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (planePoint (-a) 0) (planePoint 0 (t*a))

noncomputable def tentRightLeg (a t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (planePoint 0 (t*a)) (planePoint a 0)

noncomputable def tentRightArm (b a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (planePoint a 0) (planePoint b 0)

/-- Four segments joining consecutive vertices of a tent with horizontal arms. -/
noncomputable def tentNetwork (b a t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ((tentLeftArm b a ∪ tentLeftLeg a t) ∪ tentRightLeg a t) ∪ tentRightArm b a

theorem leftArm_mem_tentNetwork {b a t : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ tentLeftArm b a) : p ∈ tentNetwork b a t :=
  Or.inl (Or.inl (Or.inl hp))

theorem leftLeg_mem_tentNetwork {b a t : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ tentLeftLeg a t) : p ∈ tentNetwork b a t :=
  Or.inl (Or.inl (Or.inr hp))

theorem rightLeg_mem_tentNetwork {b a t : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ tentRightLeg a t) : p ∈ tentNetwork b a t :=
  Or.inl (Or.inr hp)

theorem rightArm_mem_tentNetwork {b a t : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ tentRightArm b a) : p ∈ tentNetwork b a t :=
  Or.inr hp

theorem tentNetwork_left_arm {b a t x : ℝ} (hx₀ : -b ≤ x) (hx₁ : x ≤ -a) :
    planePoint x 0 ∈ tentNetwork b a t := by
  apply leftArm_mem_tentNetwork
  simpa [tentLeftArm] using (planePoint_affineGraph_mem (m := 0) (c := 0) hx₀ hx₁)

theorem tentNetwork_right_arm {b a t x : ℝ} (hx₀ : a ≤ x) (hx₁ : x ≤ b) :
    planePoint x 0 ∈ tentNetwork b a t := by
  apply rightArm_mem_tentNetwork
  simpa [tentRightArm] using (planePoint_affineGraph_mem (m := 0) (c := 0) hx₀ hx₁)

theorem tentNetwork_left_leg {b a t x : ℝ} (hx₀ : -a ≤ x) (hx₁ : x ≤ 0) :
    planePoint x (t*x+t*a) ∈ tentNetwork b a t := by
  apply leftLeg_mem_tentNetwork
  simpa [tentLeftLeg, mul_neg] using (planePoint_affineGraph_mem (m := t) (c := t*a) hx₀ hx₁)

theorem tentNetwork_right_leg {b a t x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ a) :
    planePoint x (-t*x+t*a) ∈ tentNetwork b a t := by
  apply rightLeg_mem_tentNetwork
  simpa [tentRightLeg, neg_mul] using (planePoint_affineGraph_mem (m := -t) (c := t*a) hx₀ hx₁)

private theorem compact_segment (u v : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (segment ℝ u v) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

private theorem connected_segment (u v : EuclideanSpace ℝ (Fin 2)) :
    IsConnected (segment ℝ u v) := by
  rw [segment_eq_image_lineMap]
  exact (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).image _ AffineMap.lineMap_continuous.continuousOn

theorem tentNetwork_compact (b a t : ℝ) : IsCompact (tentNetwork b a t) :=
  (((compact_segment _ _).union (compact_segment _ _)).union (compact_segment _ _)).union
    (compact_segment _ _)

theorem tentNetwork_connected (b a t : ℝ) : IsConnected (tentNetwork b a t) := by
  unfold tentNetwork
  apply IsConnected.union
  · exact ⟨planePoint a 0, Or.inr (right_mem_segment ℝ _ _), left_mem_segment ℝ _ _⟩
  · apply IsConnected.union
    · exact ⟨planePoint 0 (t*a), Or.inr (right_mem_segment ℝ _ _), left_mem_segment ℝ _ _⟩
    · exact IsConnected.union
        ⟨planePoint (-a) 0, right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
        (connected_segment _ _) (connected_segment _ _)
    · exact connected_segment _ _
  · exact connected_segment _ _

theorem tentNetwork_length_le {b a t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Measure.hausdorffMeasure 1 (tentNetwork b a t) ≤
      ENNReal.ofReal (2*b + 2*a*(Real.sqrt (1+t^2)-1)) := by
  have hleft : dist (planePoint (-b) 0) (planePoint (-a) 0) = b-a := by
    rw [dist_planePoint_horizontal, abs_of_nonpos (by linarith)]
    ring
  have hright : dist (planePoint a 0) (planePoint b 0) = b-a := by
    rw [dist_planePoint_horizontal, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  have hlegL : dist (planePoint (-a) 0) (planePoint 0 (t*a)) =
      a*Real.sqrt (1+t^2) := by
    rw [dist_planePoint]
    rw [show (-a-0)^2+(0-t*a)^2 = a^2*(1+t^2) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have hlegR : dist (planePoint 0 (t*a)) (planePoint a 0) =
      a*Real.sqrt (1+t^2) := by
    rw [dist_planePoint]
    rw [show (0-a)^2+(t*a-0)^2 = a^2*(1+t^2) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.hausdorffMeasure 1
  have ha' : 0 ≤ a*Real.sqrt (1+t^2) := by positivity
  change μ (tentNetwork b a t) ≤ _
  unfold tentNetwork
  calc
    _ ≤ μ (tentLeftArm b a ∪ tentLeftLeg a t ∪ tentRightLeg a t) + μ (tentRightArm b a) :=
      measure_union_le _ _
    _ ≤ (μ (tentLeftArm b a ∪ tentLeftLeg a t) + μ (tentRightLeg a t)) + μ (tentRightArm b a) :=
      add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ((μ (tentLeftArm b a) + μ (tentLeftLeg a t)) + μ (tentRightLeg a t)) +
        μ (tentRightArm b a) :=
      add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ = _ := by
      unfold μ tentLeftArm tentLeftLeg tentRightLeg tentRightArm
      simp only [hausdorffMeasure_segment, edist_dist, hleft, hright, hlegL, hlegR,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hab) ha',
        ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hab) ha') ha',
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg (sub_nonneg.mpr hab) ha') ha') (sub_nonneg.mpr hab)]
      congr 1
      ring

/-- The horizontal coordinate of the orthogonal projection onto y = m*x+c. -/
noncomputable def slopeProjection (m c x y : ℝ) : ℝ :=
  (x + m*(y-c))/(1+m^2)

theorem dist_to_slopeProjection (m c x y : ℝ) :
    dist (planePoint x y)
      (planePoint (slopeProjection m c x y) (m*slopeProjection m c x y+c)) =
      |y-m*x-c|/Real.sqrt (1+m^2) := by
  have hpos : 0 < 1+m^2 := by positivity
  rw [dist_planePoint]
  have hid :
      (x-slopeProjection m c x y)^2 + (y-(m*slopeProjection m c x y+c))^2 =
        (y-m*x-c)^2/(1+m^2) := by
    unfold slopeProjection
    field_simp
    ring
  rw [hid, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem infDist_tentNetwork_left_projection {b a t x y : ℝ}
    (hu₀ : -a ≤ slopeProjection t (t*a) x y) (hu₁ : slopeProjection t (t*a) x y ≤ 0) :
    Metric.infDist (planePoint x y) (tentNetwork b a t) ≤ |y-t*x-t*a|/Real.sqrt (1+t^2) := by
  rw [← dist_to_slopeProjection]
  exact Metric.infDist_le_dist_of_mem (tentNetwork_left_leg hu₀ hu₁)

theorem infDist_tentNetwork_right_projection {b a t x y : ℝ}
    (hu₀ : 0 ≤ slopeProjection (-t) (t*a) x y) (hu₁ : slopeProjection (-t) (t*a) x y ≤ a) :
    Metric.infDist (planePoint x y) (tentNetwork b a t) ≤ |y+t*x-t*a|/Real.sqrt (1+t^2) := by
  have hh := dist_to_slopeProjection (-t) (t*a) x y
  simp only [neg_mul, sub_neg_eq_add, neg_sq] at hh
  rw [← hh]
  apply Metric.infDist_le_dist_of_mem
  simpa only [neg_mul] using (tentNetwork_right_leg (b := b) (t := t) hu₀ hu₁)

theorem infDist_tentNetwork_vertical {b a t x y : ℝ} (hx₀ : -a ≤ x) (hx₁ : x ≤ a) :
    Metric.infDist (planePoint x y) (tentNetwork b a t) ≤ |y-t*(a-|x|)| := by
  by_cases hx : 0 ≤ x
  · have hh := Metric.infDist_le_dist_of_mem (x := planePoint x y)
      (tentNetwork_right_leg (b := b) (t := t) hx hx₁)
    rw [dist_planePoint_vertical] at hh
    have h : -t*x+t*a = t*(a-x) := by ring
    simpa only [h, abs_of_nonneg hx] using hh
  · have hneg : x ≤ 0 := le_of_not_ge hx
    have hh := Metric.infDist_le_dist_of_mem (x := planePoint x y)
      (tentNetwork_left_leg (b := b) (t := t) hx₀ hneg)
    rw [dist_planePoint_vertical] at hh
    have h : t*x+t*a = t*(a-(-x)) := by ring
    simpa only [h, abs_of_nonpos hneg] using hh

theorem infDist_tentNetwork_on_arm {b a t x y : ℝ}
    (hx : (-b ≤ x ∧ x ≤ -a) ∨ (a ≤ x ∧ x ≤ b)) :
    Metric.infDist (planePoint x y) (tentNetwork b a t) ≤ |y| := by
  have h : planePoint x 0 ∈ tentNetwork b a t := hx.elim
    (fun ⟨hl, hr⟩ ↦ tentNetwork_left_arm hl hr)
    (fun ⟨hl, hr⟩ ↦ tentNetwork_right_arm hl hr)
  have hh := Metric.infDist_le_dist_of_mem (x := planePoint x y) h
  simpa only [dist_planePoint_vertical, sub_zero] using hh

theorem centeredSegment_two_mul (b : ℝ) :
    OMA.S_mo_510391.centeredSegment (2*b) = segment ℝ (planePoint (-b) 0) (planePoint b 0) := by
  have hs (x : ℝ) : EuclideanSpace.single (0 : Fin 2) x = planePoint x 0 := by
    ext i
    fin_cases i <;> simp
  unfold OMA.S_mo_510391.centeredSegment
  rw [show 2*b/2 = b by ring, hs, hs]

private theorem horizontalSegment_coordinates {b : ℝ} (hb : 0 ≤ b)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ segment ℝ (planePoint (-b) 0) (planePoint b 0)) :
    -b ≤ z 0 ∧ z 0 ≤ b ∧ z 1 = 0 := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  rw [AffineMap.lineMap_apply_module]
  change -b ≤ (1-s)*(-b)+s*b ∧ (1-s)*(-b)+s*b ≤ b ∧ (1-s)*0+s*0 = 0
  have hs₀ : 0 ≤ s := hs.1
  have hs₁ : s ≤ 1 := hs.2
  exact ⟨by nlinarith [mul_nonneg hs₀ hb], by nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) hb], by ring⟩

theorem infDist_centeredSegment_planePoint {b x y : ℝ} (hb : 0 ≤ b) :
    Metric.infDist (planePoint x y) (OMA.S_mo_510391.centeredSegment (2*b)) =
      Real.sqrt ((max 0 (|x|-b))^2+y^2) := by
  rw [centeredSegment_two_mul]
  let u := max (-b) (min b x)
  have hu₀ : -b ≤ u := le_max_left _ _
  have hu₁ : u ≤ b := (max_le_iff).mpr ⟨by linarith, min_le_left _ _⟩
  have hu : |x-u| = max 0 (|x|-b) := by
    by_cases hl : x < -b
    · have hx : x ≤ 0 := by linarith
      have hx' : x ≤ b := by linarith
      have ht : 0 ≤ -x-b := by linarith
      simp only [u, min_eq_right hx', max_eq_left hl.le, abs_of_nonpos hx, max_eq_right ht]
      rw [abs_of_nonpos (by linarith : x - -b ≤ 0)]
      ring
    · by_cases hr : b < x
      · have hx : 0 ≤ x := by linarith
        have ht : 0 ≤ x-b := by linarith
        have hb' : -b ≤ b := by linarith
        simp [u, min_eq_left hr.le, max_eq_right hb', abs_of_nonneg hx, abs_of_nonneg ht, max_eq_right ht]
      · have hx₀ : -b ≤ x := le_of_not_gt hl
        have hx₁ : x ≤ b := le_of_not_gt hr
        have hx : |x| ≤ b := abs_le.mpr ⟨hx₀, hx₁⟩
        simp [u, min_eq_right hx₁, max_eq_right hx₀, max_eq_left (sub_nonpos.mpr hx)]
  have hpoint : planePoint u 0 ∈ segment ℝ (planePoint (-b) 0) (planePoint b 0) := by
    simpa using (planePoint_affineGraph_mem (m := 0) (c := 0) hu₀ hu₁)
  refine le_antisymm ?_ ((Metric.le_infDist ⟨_, hpoint⟩).mpr ?_)
  · have hh := Metric.infDist_le_dist_of_mem (x := planePoint x y) hpoint
    rw [dist_planePoint, sub_zero, ← sq_abs (x-u), hu] at hh
    exact hh
  · intro z hz
    obtain ⟨hl, hr, hz₂⟩ := horizontalSegment_coordinates hb hz
    have hdist : max 0 (|x|-b) ≤ |x-z 0| := by
      apply max_le (abs_nonneg _)
      have hz' : |z 0| ≤ b := abs_le.mpr ⟨hl,hr⟩
      linarith [abs_sub_abs_le_abs_sub x (z 0)]
    conv_rhs => rw [← planePoint_coordinates z, hz₂, dist_planePoint, sub_zero]
    apply Real.sqrt_le_sqrt
    rw [← sq_abs (x-z 0)]
    gcongr

theorem infDist_tentNetwork_le_centered_outside {b a t x y : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hx : a ≤ |x|) :
    Metric.infDist (planePoint x y) (tentNetwork b a t) ≤
      Metric.infDist (planePoint x y) (OMA.S_mo_510391.centeredSegment (2*b)) := by
  have hb := ha.trans hab
  rw [infDist_centeredSegment_planePoint hb]
  by_cases hs : 0 ≤ x
  · rw [abs_of_nonneg hs] at hx ⊢
    by_cases hxb : x ≤ b
    · rw [max_eq_left (sub_nonpos.mpr hxb), zero_pow (by decide), zero_add, Real.sqrt_sq_eq_abs]
      exact infDist_tentNetwork_on_arm (Or.inr ⟨hx,hxb⟩)
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hxb))]
      have hh := Metric.infDist_le_dist_of_mem (x := planePoint x y)
        (tentNetwork_right_arm (t := t) hab le_rfl)
      simpa only [dist_planePoint, sub_zero] using hh
  · have hn : x ≤ 0 := le_of_not_ge hs
    rw [abs_of_nonpos hn] at hx ⊢
    by_cases hxb : -b ≤ x
    · rw [max_eq_left (by linarith : -x-b ≤ 0), zero_pow (by decide), zero_add, Real.sqrt_sq_eq_abs]
      exact infDist_tentNetwork_on_arm (Or.inl ⟨hxb, by linarith⟩)
    · rw [max_eq_right (by linarith : 0 ≤ -x-b)]
      have hh := Metric.infDist_le_dist_of_mem (x := planePoint x y)
        (tentNetwork_left_arm (t := t) le_rfl (by linarith : -b ≤ -a))
      rwa [dist_planePoint, sub_zero, show (x - -b)^2 = (-x-b)^2 by ring] at hh

theorem slopeProjection_right_mem {a t x y : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hx₀ : t*|y| ≤ x) (hx₁ : x+t*|y| ≤ a) :
    0 ≤ slopeProjection (-t) (t*a) x y ∧ slopeProjection (-t) (t*a) x y ≤ a := by
  have hpos : 0 < 1+(-t)^2 := by positivity
  have hy₀ : t*(-|y|) ≤ t*y := mul_le_mul_of_nonneg_left (neg_abs_le _) ht
  have hy₁ : t*y ≤ t*|y| := mul_le_mul_of_nonneg_left (le_abs_self _) ht
  unfold slopeProjection
  exact ⟨div_nonneg (by nlinarith [mul_nonneg (sq_nonneg t) ha]) hpos.le,
    (div_le_iff₀ hpos).mpr (by nlinarith)⟩

theorem infDist_tentNetwork_projection {b a t x y : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hx₀ : t*|y| ≤ |x|) (hx₁ : |x|+t*|y| ≤ a) :
    Metric.infDist (planePoint x y) (tentNetwork b a t) ≤
      |y-t*(a-|x|)|/Real.sqrt (1+t^2) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at hx₀ hx₁ ⊢
    obtain ⟨hu₀, hu₁⟩ := slopeProjection_right_mem ha ht hx₀ hx₁
    rw [show y-t*(a-x) = y+t*x-t*a by ring]
    exact infDist_tentNetwork_right_projection hu₀ hu₁
  · have hn : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hn] at hx₀ hx₁ ⊢
    obtain ⟨hu₀, hu₁⟩ := slopeProjection_right_mem ha ht hx₀ hx₁
    have hproj : slopeProjection t (t*a) x y = -slopeProjection (-t) (t*a) (-x) y := by
      unfold slopeProjection
      rw [neg_sq, ← neg_div]
      congr 1
      ring
    rw [show y-t*(a-(-x)) = y-t*x-t*a by ring]
    exact infDist_tentNetwork_left_projection
      (by rw [hproj]; linarith) (by rw [hproj]; linarith)

theorem infDist_tentNetwork_vertical_pair {b a t x y : ℝ} (ht : 0 ≤ t)
    (hx₀ : -a ≤ x) (hx₁ : x ≤ a) (hy : 0 ≤ y) :
    Metric.infDist (planePoint x y) (tentNetwork b a t) +
        Metric.infDist (planePoint x (-y)) (tentNetwork b a t) ≤
      2 * max y (t*(a-|x|)) := by
  let h := t*(a-|x|)
  have hh : 0 ≤ h := mul_nonneg ht (sub_nonneg.mpr (abs_le.mpr ⟨hx₀,hx₁⟩))
  calc
    _ ≤ |y-h|+|-y-h| := add_le_add
      (infDist_tentNetwork_vertical hx₀ hx₁) (infDist_tentNetwork_vertical hx₀ hx₁)
    _ = _ := by
      rw [abs_of_nonpos (by linarith : -y-h ≤ 0)]
      change |y-h| + -(-y-h) = 2 * max y h
      rcases le_total y h with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle]
        ring

theorem infDist_tentNetwork_projection_pair {b a t x y : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hx₀ : t*y ≤ |x|) (hx₁ : |x|+t*y ≤ a) (hy : 0 ≤ y) (hh : t*(a-|x|) ≤ y) :
    Metric.infDist (planePoint x y) (tentNetwork b a t) +
        Metric.infDist (planePoint x (-y)) (tentNetwork b a t) ≤
      2 * y / Real.sqrt (1+t^2) := by
  let h := t*(a-|x|)
  have hnon : 0 ≤ h := mul_nonneg ht (sub_nonneg.mpr (by nlinarith))
  have hp (v : ℝ) (hvy : |v| = y) :
      Metric.infDist (planePoint x v) (tentNetwork b a t) ≤
        |v-h|/Real.sqrt (1+t^2) :=
    infDist_tentNetwork_projection ha ht (hvy ▸ hx₀) (hvy ▸ hx₁)
  calc
    _ ≤ |y-h|/Real.sqrt (1+t^2)+|-y-h|/Real.sqrt (1+t^2) :=
      add_le_add (hp y (abs_of_nonneg hy)) (hp (-y) (by simp [abs_of_nonneg hy]))
    _ = _ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hh), abs_of_nonpos (by linarith : -y-h ≤ 0), ← add_div]
      congr 1
      ring

end MO510391

end

/- TentMass.lean -/
section

open Set MeasureTheory
open scoped Topology ENNReal

namespace MO510391

noncomputable def tentWeight (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

def slopeBands (a d : ℝ) : Set ℝ :=
  Icc (-a + d) (-d) ∪ Icc d (a - d)

def goodProjectionBox (a d M : ℝ) : Set (ℝ × ℝ) :=
  slopeBands a d ×ˢ Icc (-M) M

def tentErrorBox (a t : ℝ) : Set (ℝ × ℝ) :=
  Icc (-a) a ×ˢ Icc (-(t * a)) (t * a)

theorem tentWeight_nonneg (x : ℝ) : 0 ≤ tentWeight x := (Real.exp_pos _).le

theorem tentWeight_le_one (x : ℝ) : tentWeight x ≤ 1 := by
  unfold tentWeight
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)

theorem tentWeight_even (x : ℝ) : tentWeight (-x) = tentWeight x := by
  unfold tentWeight
  congr 1
  ring

theorem tentWeight_continuous : Continuous tentWeight := by
  unfold tentWeight
  fun_prop

theorem tentWeight_integrable : Integrable tentWeight volume := by
  convert integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2) using 1
  ext x
  unfold tentWeight
  congr 1
  ring

theorem abs_mul_tentWeight_integrable : Integrable (fun x => |x| * tentWeight x) volume := by
  convert (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).abs using 1
  ext x
  unfold tentWeight
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  congr 2
  ring

theorem slopeBands_measurable (a d : ℝ) : MeasurableSet (slopeBands a d) :=
  measurableSet_Icc.union measurableSet_Icc

theorem goodProjectionBox_measurable (a d M : ℝ) :
    MeasurableSet (goodProjectionBox a d M) :=
  (slopeBands_measurable a d).prod measurableSet_Icc

theorem tentErrorBox_measurable (a t : ℝ) : MeasurableSet (tentErrorBox a t) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem moment_interval (M : ℝ) (hM : 0 ≤ M) :
    (∫ y in Icc (-M) M, |y| * tentWeight y) = 2 * (1 - tentWeight M) := by
  let f : ℝ → ℝ := fun y => |y| * tentWeight y
  have hf : Continuous f := continuous_abs.mul tentWeight_continuous
  have heven : ∀ y, f (-y) = f y := fun y => by simp [f, tentWeight_even]
  have hpos : (∫ y in (0 : ℝ)..M, f y) = 1 - tentWeight M := by
    have hd (y : ℝ) : HasDerivAt (fun u => -tentWeight u) (y * tentWeight y) y := by
      unfold tentWeight
      have hh := (((hasDerivAt_id y).pow 2).neg.div_const 2).exp.neg
      change HasDerivAt (fun u : ℝ => -Real.exp (-(u^2)/2))
        (-(Real.exp (-(y^2)/2) * (-(2*y^(2-1)*1)/2))) y at hh
      convert hh using 1 <;> ring
    have hc : EqOn f (fun y => y * tentWeight y) (uIcc (0 : ℝ) M) := by
      intro y hy
      rw [uIcc_of_le hM] at hy
      exact congrArg (fun r => r * tentWeight y) (abs_of_nonneg hy.1)
    rw [intervalIntegral.integral_congr hc,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => -tentWeight u) (fun y _ => hd y)
        ((continuous_id.mul tentWeight_continuous).intervalIntegrable _ _)]
    simp [tentWeight, sub_eq_add_neg, add_comm]
  have hneg : (∫ y in (-M)..(0 : ℝ), f y) = ∫ y in (0 : ℝ)..M, f y := by
    simpa only [heven, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := M) f).symm
  change (∫ y in Icc (-M) M, f y) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-M) 0)
      (hf.intervalIntegrable 0 M), hneg, hpos]
  ring

theorem setIntegral_weight_Icc_ge {l r a : ℝ} (ha : 0 ≤ a) (hl : -a ≤ l) (hr : r ≤ a)
    (hlr : l ≤ r) : (r - l) * tentWeight a ≤ ∫ x in Icc l r, tentWeight x := by
  have hb : ∀ x ∈ Icc l r, tentWeight a ≤ tentWeight x := by
    intro x hx
    change Real.exp (-(a ^ 2) / 2) ≤ Real.exp (-(x ^ 2) / 2)
    apply Real.exp_le_exp.mpr
    have habs : |x| ≤ a := abs_le.mpr ⟨hl.trans hx.1, hx.2.trans hr⟩
    have hsq : x ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs x]
      nlinarith [abs_nonneg x]
    linarith
  have hh := setIntegral_mono_on
    (integrableOn_const (C := tentWeight a) (by simp [Real.volume_Icc]))
    tentWeight_integrable.integrableOn measurableSet_Icc hb
  simpa [setIntegral_const, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr),
    max_eq_left (sub_nonneg.mpr hlr), smul_eq_mul] using hh

theorem slopeBands_weight_ge {a d : ℝ} (hd : 0 < d) (hda : 2 * d ≤ a) :
    2 * (a - 2*d) * tentWeight a ≤ ∫ x in slopeBands a d, tentWeight x := by
  have hleft := setIntegral_weight_Icc_ge (a := a) (l := -a+d) (r := -d)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hright := setIntegral_weight_Icc_ge (a := a) (l := d) (r := a-d)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hdis : Disjoint (Icc (-a + d) (-d)) (Icc d (a - d)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith [hx.2, hx'.1]
  unfold slopeBands
  rw [setIntegral_union hdis measurableSet_Icc tentWeight_integrable.integrableOn
    tentWeight_integrable.integrableOn]
  nlinarith

theorem tent_weight_moment_rect (a d M : ℝ) :
    (∫ p in goodProjectionBox a d M, |p.2| * (tentWeight p.1 * tentWeight p.2)) =
      (∫ x in slopeBands a d, tentWeight x) *
        (∫ y in Icc (-M) M, |y| * tentWeight y) := by
  change (∫ p in goodProjectionBox a d M,
    |p.2| * (tentWeight p.1 * tentWeight p.2) ∂((volume : Measure ℝ).prod volume)) = _
  simp only [goodProjectionBox]
  rw [show (fun p : ℝ × ℝ => |p.2| * (tentWeight p.1 * tentWeight p.2)) =
      (fun p : ℝ × ℝ => tentWeight p.1 * (|p.2| * tentWeight p.2)) by ext; ring]
  exact setIntegral_prod_mul tentWeight (fun y => |y| * tentWeight y) _ _

theorem tent_weight_error_rect_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (∫ p in tentErrorBox a t, t*a * (tentWeight p.1 * tentWeight p.2)) ≤ 4*t^2*a^3 := by
  have hta : 0 ≤ t*a := mul_nonneg ht ha
  have hvol : (volume (tentErrorBox a t)).toReal = (2*a)*(2*(t*a)) := by
    change (((volume : Measure ℝ).prod volume)
      (Icc (-a) a ×ˢ Icc (-(t*a)) (t*a))).toReal = _
    rw [Measure.prod_prod, ENNReal.toReal_mul]
    simp only [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ a - -a),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ t*a - -(t*a))]
    ring
  have hle (p : ℝ × ℝ) : t*a * (tentWeight p.1 * tentWeight p.2) ≤ t*a := by
    apply mul_le_of_le_one_right hta
    exact mul_le_one₀ (tentWeight_le_one _) (tentWeight_nonneg _) (tentWeight_le_one _)
  have hfinite : volume (tentErrorBox a t) ≠ ∞ :=
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hint : IntegrableOn (fun p : ℝ × ℝ => t*a * (tentWeight p.1 * tentWeight p.2))
      (tentErrorBox a t) := by
    exact ((continuous_const.mul ((tentWeight_continuous.comp continuous_fst).mul
      (tentWeight_continuous.comp continuous_snd))).continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  calc
    _ ≤ ∫ _ in tentErrorBox a t, t*a :=
      setIntegral_mono_on hint (integrableOn_const hfinite) (tentErrorBox_measurable a t)
        (fun p _ => hle p)
    _ = _ := by simp only [setIntegral_const, smul_eq_mul, Measure.real, hvol]; ring

end MO510391

end

/- TentComparison.lean -/
section

open Set MeasureTheory

namespace MO510391

theorem abs_pair_average (y h : ℝ) (hh : 0 ≤ h) :
    (|y-h|+|-y-h|)/2 = max |y| h := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonpos (by linarith : -y-h ≤ 0)]
    rcases le_total h y with hs | hs
    · rw [abs_of_nonneg (sub_nonneg.mpr hs), max_eq_left hs]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hs), max_eq_right hs]
      ring
  · rw [abs_of_nonpos hy, abs_of_nonpos (by linarith : y-h ≤ 0)]
    rcases le_total h (-y) with hs | hs
    · rw [abs_of_nonneg (sub_nonneg.mpr hs), max_eq_left hs]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hs), max_eq_right hs]
      ring

theorem goodProjectionBox_x {a d M : ℝ} {p : ℝ × ℝ} (hd : 0 ≤ d)
    (hp : p ∈ goodProjectionBox a d M) : |p.1| ≤ a := by
  apply abs_le.mpr
  rcases hp.1 with hx | hx
  · exact ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  · exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩

theorem comparing_symmetrized_distances {a d M t s : ℝ}
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hs : 1 ≤ s) (D C : ℝ × ℝ → ℝ)
    (hc : ∀ x y, |x| ≤ a → C (x,y) = |y|)
    (hfar : ∀ x y, a < |x| → D (x,y)+D (x,-y) ≤ 2*C (x,y))
    (hvert : ∀ x y, |x| ≤ a → D (x,y) ≤ |y-(t*(a-|x|))|)
    (horth : ∀ x y, (x,y) ∈ goodProjectionBox a d M →
      D (x,y) ≤ |y-(t*(a-|x|))|/s)
    (p : ℝ × ℝ) :
    (D p + D (p.1,-p.2))/2 - C p ≤
      (tentErrorBox a t).indicator (fun _ => t*a) p -
        (goodProjectionBox a d M).indicator (fun p => (1-1/s)*|p.2|) p := by
  rcases p with ⟨x,y⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hinv : 1/s ≤ 1 := (div_le_iff₀ hs0).mpr (by linarith)
  by_cases hx : |x| ≤ a
  · let h := t*(a-|x|)
    have hh : 0 ≤ h := mul_nonneg ht (sub_nonneg.mpr hx)
    have hha : h ≤ t*a := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x]) ht
    have hb : max |y| h ≤ |y|+(tentErrorBox a t).indicator (fun _ => t*a) (x,y) := by
      by_cases he : (x,y) ∈ tentErrorBox a t
      · rw [indicator_of_mem he]
        exact max_le (le_add_of_nonneg_right (hh.trans hha)) (hha.trans (by linarith [abs_nonneg y]))
      · rw [indicator_of_notMem he, add_zero, max_eq_left]
        apply hha.trans
        by_contra! hy
        exact he ⟨abs_le.mp hx, abs_le.mp hy.le⟩
    rw [hc x y hx]
    by_cases hg : (x,y) ∈ goodProjectionBox a d M
    · have hn : (x,-y) ∈ goodProjectionBox a d M :=
        ⟨hg.1, by constructor <;> linarith [hg.2.1, hg.2.2]⟩
      rw [indicator_of_mem hg]
      have hhorth := add_le_add (horth x y hg) (horth x (-y) hn)
      change D (x,y)+D (x,-y) ≤ |y-h|/s+|-y-h|/s at hhorth
      have hdiv : (D (x,y)+D (x,-y))/2 ≤ max |y| h/s := by
        rw [← abs_pair_average y h hh]
        rw [← add_div] at hhorth
        linarith [show (|y-h|+|-y-h|)/2/s = ((|y-h|+|-y-h|)/s)/2 by ring]
      have hbb := div_le_div_of_nonneg_right hb hs0.le
      have hpos : 0 ≤ (tentErrorBox a t).indicator (fun _ => t*a) (x,y) :=
        indicator_nonneg (fun _ _ => hh.trans hha) _
      have herr := mul_le_of_le_one_right hpos hinv
      rw [← mul_div_assoc, mul_one] at herr
      rw [add_div] at hbb
      linarith [show (1-1/s)*|y| = |y|-|y|/s by ring]
    · rw [indicator_of_notMem hg, sub_zero]
      have hspan := add_le_add (hvert x y hx) (hvert x (-y) hx)
      change D (x,y)+D (x,-y) ≤ |y-h|+|-y-h| at hspan
      have hi := abs_pair_average y h hh
      linarith
  · have hge : (x,y) ∉ goodProjectionBox a d M := fun hp =>
      hx (goodProjectionBox_x hd hp)
    have he : (x,y) ∉ tentErrorBox a t := fun hp => hx (abs_le.mpr hp.1)
    rw [indicator_of_notMem hge, indicator_of_notMem he, sub_zero]
    linarith [hfar x y (lt_of_not_ge hx)]

theorem tent_good_moment_ge {a d M q : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hda : 2*d = (1-q)*a)
    (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hqa : q ≤ tentWeight a) (hqM : q ≤ 1-tentWeight M) :
    4*a*q^3 ≤ ∫ p in goodProjectionBox a d M, |p.2| * (tentWeight p.1*tentWeight p.2) := by
  have hdle : 2*d ≤ a := by nlinarith
  have hb := slopeBands_weight_ge hd hdle
  have hba : 2*a*q^2 ≤ ∫ x in slopeBands a d, tentWeight x := by
    have hdq : a-2*d = a*q := by linarith
    rw [hdq] at hb
    have hh := mul_le_mul_of_nonneg_left hqa
      (show 0 ≤ 2*(a*q) by positivity)
    nlinarith
  rw [tent_weight_moment_rect, moment_interval M hM]
  have hmult := mul_le_mul hba (show 2*q ≤ 2*(1-tentWeight M) by linarith)
    (show 0 ≤ 2*q by positivity) ((by positivity : 0 ≤ 2*a*q^2).trans hba)
  nlinarith

end MO510391

end

/- Endpoint.lean -/
section

namespace MO510391

open Set MeasureTheory
noncomputable section

def endpointDistance (b : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.sqrt ((max 0 (|z.1|-b))^2+z.2^2)

def endpointRate (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  max 0 (|z.1|-c) / endpointDistance c z

def productGaussian (z : ℝ × ℝ) : ℝ := Real.exp (-(z.1^2+z.2^2)/2)

private def radius (u y : ℝ) : ℝ := Real.sqrt (u^2+y^2)

private theorem radius_sq (u y : ℝ) : radius u y ^ 2 = u^2+y^2 :=
  Real.sq_sqrt (by positivity)

private theorem radius_nonneg (u y : ℝ) : 0 ≤ radius u y := Real.sqrt_nonneg _

private theorem radius_mono {u v y : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    radius u y ≤ radius v y := by
  apply Real.sqrt_le_sqrt
  nlinarith

private theorem radius_ge_left (u y : ℝ) (hu : 0 ≤ u) : u ≤ radius u y := by
  apply (sq_le_sq₀ hu (radius_nonneg _ _)).mp
  rw [radius_sq]
  nlinarith [sq_nonneg y]

private theorem ratio_mono {u v y : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u/radius u y ≤ v/radius v y := by
  by_cases h0 : radius u y = 0
  · rw [h0, div_zero]
    exact div_nonneg (hu.trans huv) (radius_nonneg _ _)
  have hU : 0 < radius u y := lt_of_le_of_ne (radius_nonneg _ _) (Ne.symm h0)
  have hV : 0 < radius v y := hU.trans_le (radius_mono hu huv)
  apply (div_le_div_iff₀ hU hV).mpr
  apply (sq_le_sq₀ (mul_nonneg hu hV.le) (mul_nonneg (hu.trans huv) hU.le)).mp
  rw [mul_pow, mul_pow, radius_sq, radius_sq]
  have hsq : 0 ≤ v^2-u^2 := by nlinarith
  nlinarith [mul_nonneg hsq (sq_nonneg y)]

private theorem radius_sub_upper {u v y : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    radius v y-radius u y ≤ (v-u)*(v/radius v y) := by
  by_cases h0 : radius v y = 0
  · have hu0 : radius u y = 0 := le_antisymm (h0 ▸ radius_mono hu huv) (radius_nonneg _ _)
    rw [h0, hu0, sub_self, div_zero, mul_zero]
  have hV : 0 < radius v y := lt_of_le_of_ne (radius_nonneg _ _) (Ne.symm h0)
  have hm : u*v+y^2 ≤ radius u y * radius v y := by
    apply (sq_le_sq₀ (by positivity [hu.trans huv])
      (mul_nonneg (radius_nonneg _ _) (radius_nonneg _ _))).mp
    rw [mul_pow,radius_sq,radius_sq]
    nlinarith [mul_nonneg (sq_nonneg (v-u)) (sq_nonneg y)]
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hV).mpr
  nlinarith [radius_sq v y]

theorem endpoint_shortening_pointwise (b δ : ℝ) (hδ : 0 ≤ δ) (hδb : δ ≤ b/2)
    (z : ℝ × ℝ) :
    endpointDistance (b-δ) z - endpointDistance b z ≤ δ * endpointRate (b/2) z := by
  let u := max 0 (|z.1|-b)
  let v := max 0 (|z.1|-(b-δ))
  let w := max 0 (|z.1|-b/2)
  have hu : 0 ≤ u := le_max_left _ _
  have hv : 0 ≤ v := le_max_left _ _
  have huv : u ≤ v := max_le_max_left _ (by linarith)
  have hvw : v ≤ w := max_le_max_left _ (by linarith)
  have hvu : v-u ≤ δ := by
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith
    · have hh : |z.1|-b ≤ u := le_max_right _ _
      linarith
  change radius v z.2-radius u z.2 ≤ δ*(w/radius w z.2)
  exact (radius_sub_upper hu huv).trans
    (mul_le_mul hvu (ratio_mono hv hvw) (div_nonneg hv (radius_nonneg _ _)) hδ)

theorem endpoint_shortening_nonneg (b δ : ℝ) (hδ : 0 ≤ δ) (z : ℝ×ℝ) :
    0 ≤ endpointDistance (b-δ) z-endpointDistance b z := by
  apply sub_nonneg.mpr
  exact radius_mono (le_max_left _ _) (max_le_max_left _ (by linarith))

theorem productGaussian_nonneg (z : ℝ×ℝ) : 0 ≤ productGaussian z := (Real.exp_pos _).le

theorem productGaussian_integrable : Integrable productGaussian := by
  have h := integrable_exp_neg_mul_sq (show (0:ℝ)<1/2 by norm_num)
  have hh := h.mul_prod h
  have he : productGaussian = fun z : ℝ × ℝ =>
      Real.exp (-(1/2)*z.1^2)*Real.exp (-(1/2)*z.2^2) := by
    funext z
    unfold productGaussian
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, Measure.volume_eq_prod]
  exact hh

private theorem rate_bound (u y : ℝ) (hu : 0 ≤ u) :
    0 ≤ u/radius u y ∧ u/radius u y ≤ 1 := by
  refine ⟨div_nonneg hu (radius_nonneg _ _), ?_⟩
  by_cases h0 : radius u y = 0
  · simp [h0]
  exact (div_le_one₀ (lt_of_le_of_ne (radius_nonneg _ _) (Ne.symm h0))).mpr (radius_ge_left u y hu)

private def oneSidedRate (c : ℝ) (z : ℝ×ℝ) : ℝ :=
  max 0 (z.1-c)/radius (max 0 (z.1-c)) z.2

private def reflect (z : ℝ×ℝ) : ℝ×ℝ := (-z.1,z.2)

private theorem oneSided_integrable (c : ℝ) :
    Integrable (fun z => oneSidedRate c z*productGaussian z) := by
  apply productGaussian_integrable.mono' (by
    apply Measurable.aestronglyMeasurable
    unfold oneSidedRate radius productGaussian
    exact Measurable.mul (Measurable.div (by fun_prop) (by fun_prop)) (by fun_prop))
  apply ae_of_all
  intro z
  have h : 0 ≤ oneSidedRate c z ∧ oneSidedRate c z ≤ 1 :=
    rate_bound (max 0 (z.1-c)) z.2 (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h.1 (productGaussian_nonneg z))]
  exact mul_le_of_le_one_left (productGaussian_nonneg z) h.2

theorem endpoint_rate_integrable (c : ℝ) :
    Integrable (fun z => endpointRate c z*productGaussian z) := by
  apply productGaussian_integrable.mono' (by
    apply Measurable.aestronglyMeasurable
    unfold endpointRate endpointDistance productGaussian
    exact Measurable.mul (Measurable.div (by fun_prop) (by fun_prop)) (by fun_prop))
  apply ae_of_all
  intro z
  have h : 0 ≤ endpointRate c z ∧ endpointRate c z ≤ 1 :=
    rate_bound (max 0 (|z.1|-c)) z.2 (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h.1 (productGaussian_nonneg z))]
  exact mul_le_of_le_one_left (productGaussian_nonneg z) h.2

private theorem endpointRate_eq_two_sides {c : ℝ} (hc : 0 ≤ c) (z : ℝ×ℝ) :
    endpointRate c z = oneSidedRate c z + oneSidedRate c (reflect z) := by
  by_cases hx : 0 ≤ z.1
  · have h : -z.1-c ≤ 0 := by linarith
    simp [oneSidedRate, endpointRate, endpointDistance, radius, reflect,
      abs_of_nonneg hx, max_eq_left h]
  · have h : z.1-c ≤ 0 := by linarith
    simp [oneSidedRate, endpointRate, endpointDistance, radius, reflect,
      abs_of_neg (lt_of_not_ge hx), max_eq_left h]

private theorem reflect_preserving : MeasurePreserving reflect volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)

private theorem integral_endpoint_rate_eq_twice {c : ℝ} (hc : 0 ≤ c) :
    (∫ z, endpointRate c z*productGaussian z) = 2*(∫ z, oneSidedRate c z*productGaussian z) := by
  let f : ℝ×ℝ → ℝ := fun z => oneSidedRate c z*productGaussian z
  have hweight (z : ℝ×ℝ) : productGaussian (reflect z) = productGaussian z := by
    simp [productGaussian, reflect]
  have hfun (z : ℝ×ℝ) : endpointRate c z*productGaussian z = f z+f (reflect z) := by
    rw [endpointRate_eq_two_sides hc]
    simp only [f,hweight,add_mul]
  have hmeas : MeasurableEmbedding reflect := by
    let e := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
    exact e.measurableEmbedding
  have hfi : Integrable f := oneSided_integrable c
  have hfr : Integrable (fun z => f (reflect z)) :=
    reflect_preserving.integrable_comp_of_integrable hfi
  simp_rw [hfun]
  rw [integral_add hfi hfr, reflect_preserving.integral_comp hmeas f, two_mul]

private theorem oneSided_shift_le (c : ℝ) (hc : 0 ≤ c) (z : ℝ×ℝ) :
    oneSidedRate c (z+(c,0))*productGaussian (z+(c,0)) ≤
      Real.exp (-(c^2)/2)*(oneSidedRate 0 z*productGaussian z) := by
  have hrate : oneSidedRate c (z+(c,0)) = oneSidedRate 0 z := by simp [oneSidedRate]
  rw [hrate]
  by_cases hz : z.1 ≤ 0
  · simp [oneSidedRate, max_eq_left hz]
  have hx : 0 ≤ z.1 := (lt_of_not_ge hz).le
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_max_left _ _) (radius_nonneg _ _))
  unfold productGaussian
  rw [← Real.exp_add, Real.exp_le_exp]
  change -((z.1+c)^2+(z.2+0)^2)/2 ≤ -(c^2)/2 + -(z.1^2+z.2^2)/2
  nlinarith [mul_nonneg hc hx]

private theorem integral_oneSided_le (c : ℝ) (hc : 0 ≤ c) :
    (∫ z, oneSidedRate c z*productGaussian z) ≤
      Real.exp (-(c^2)/2)*(∫ z, oneSidedRate 0 z*productGaussian z) := by
  let f : ℝ×ℝ → ℝ := fun z => oneSidedRate c z*productGaussian z
  let a : ℝ×ℝ := (c,0)
  have hmap := measurePreserving_add_right (volume : Measure (ℝ×ℝ)) a
  have he : MeasurableEmbedding (fun z : ℝ×ℝ => z+a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  rw [← hmap.integral_comp he f, ← integral_const_mul]
  exact integral_mono ((hmap.integrable_comp_emb he).mpr (oneSided_integrable c))
    ((oneSided_integrable 0).const_mul _) (oneSided_shift_le c hc)

private theorem radial_integral :
    (∫ r : ℝ in Ioi 0, r*Real.exp (-(r^2)/2)) = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (0:ℝ)<2) (by norm_num : (-1:ℝ)<1) (by norm_num : (0:ℝ)<1/2)
  rw [show -((1:ℝ)+1)/2 = -1 by norm_num, show ((1:ℝ)+1)/2 = 1 by norm_num,
    Real.rpow_neg_one, Real.Gamma_one] at h
  norm_num at h
  convert h using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  change r*Real.exp (-(r^2)/2) = r*Real.exp (-(1/2*r^2))
  congr 2
  ring

private theorem cos_nonpos_outside {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi)
    (hout : θ ∉ Ioo (-(Real.pi/2)) (Real.pi/2)) : Real.cos θ ≤ 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hout
  rcases hout with h | h
  · rw [← Real.cos_neg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
      (by linarith [hθ.1,Real.pi_pos])
  · exact Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hθ.2,Real.pi_pos])

private theorem angular_integral :
    (∫ θ in Ioo (-Real.pi) Real.pi, max 0 (Real.cos θ)) = 2 := by
  have hs : Ioo (-(Real.pi/2)) (Real.pi/2) ⊆ Ioo (-Real.pi) Real.pi := by
    intro x hx
    exact ⟨by linarith [hx.1,Real.pi_pos], by linarith [hx.2,Real.pi_pos]⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hs
    (fun θ hθ => max_eq_left (cos_nonpos_outside hθ.1 hθ.2))]
  calc
    _ = ∫ θ in Ioo (-(Real.pi/2)) (Real.pi/2), Real.cos θ :=
      setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => max_eq_right (Real.cos_pos_of_mem_Ioo hθ).le)
    _ = ∫ θ in (-(Real.pi/2))..(Real.pi/2), Real.cos θ := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo']; simp
    _ = _ := by rw [integral_cos, Real.sin_neg, Real.sin_pi_div_two]; norm_num

private theorem zero_oneSidedRate (z : ℝ × ℝ) :
    oneSidedRate 0 z = max 0 z.1 / radius z.1 z.2 := by
  by_cases h : 0 ≤ z.1
  · simp [oneSidedRate, max_eq_right h]
  · simp [oneSidedRate, max_eq_left (le_of_not_ge h)]

private theorem integral_oneSided_zero : (∫ z, oneSidedRate 0 z*productGaussian z) = 2 := by
  calc
    _ = (∫ r : ℝ in Ioi 0, r*Real.exp (-(r^2)/2)) *
        (∫ θ in Ioo (-Real.pi) Real.pi, max 0 (Real.cos θ)) := by
      rw [← integral_comp_polarCoord_symm, polarCoord_target, ← setIntegral_prod_mul]
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro z hz
      have hr : 0 < z.1 := hz.1
      have hxy : (z.1 * Real.cos z.2)^2+(z.1 * Real.sin z.2)^2 = z.1^2 := by
        calc
          _ = z.1^2*(Real.sin z.2^2+Real.cos z.2^2) := by ring
          _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
      simp only [zero_oneSidedRate, productGaussian, polarCoord_symm_apply, radius,
        smul_eq_mul, hxy, Real.sqrt_sq hr.le]
      have hm := mul_max_of_nonneg (0 : ℝ) (Real.cos z.2) hr.le
      rw [mul_zero] at hm
      rw [← hm, mul_div_cancel_left₀ _ hr.ne']
      ring
    _ = 2 := by rw [radial_integral, angular_integral,one_mul]

theorem endpoint_rate_integral_le (c : ℝ) (hc : 0 ≤ c) :
    (∫ z, endpointRate c z*productGaussian z) ≤ 4 * Real.exp (-(c^2)/2) := by
  rw [integral_endpoint_rate_eq_twice hc]
  have h := integral_oneSided_le c hc
  rw [integral_oneSided_zero] at h
  linarith

theorem endpoint_shortening_integrable (b δ : ℝ) (hδ : 0 ≤ δ) (hδb : δ ≤ b/2) :
    Integrable (fun z => (endpointDistance (b-δ) z-endpointDistance b z)*productGaussian z) := by
  apply ((endpoint_rate_integrable (b/2)).const_mul δ).mono' (by
    unfold endpointDistance productGaussian
    fun_prop)
  apply ae_of_all
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (endpoint_shortening_nonneg b δ hδ z) (productGaussian_nonneg z)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (endpoint_shortening_pointwise b δ hδ hδb z)
    (productGaussian_nonneg z)

theorem endpoint_shortening_integral_le (b δ : ℝ) (hδ : 0 ≤ δ) (hδb : δ ≤ b/2) :
    (∫ z, (endpointDistance (b-δ) z-endpointDistance b z)*productGaussian z) ≤
      4*δ*Real.exp (-((b/2)^2)/2) := by
  calc
    _ ≤ ∫ z, δ*(endpointRate (b/2) z*productGaussian z) := by
      apply integral_mono (endpoint_shortening_integrable b δ hδ hδb)
        ((endpoint_rate_integrable (b/2)).const_mul δ)
      intro z
      simp only [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (endpoint_shortening_pointwise b δ hδ hδb z)
        (productGaussian_nonneg z)
    _ ≤ _ := by
      rw [integral_const_mul]
      have h := mul_le_mul_of_nonneg_left (endpoint_rate_integral_le (b/2) (hδ.trans hδb)) hδ
      calc
        _ ≤ δ*(4*Real.exp (-((b/2)^2)/2)) := h
        _ = _ := by ring

end

end MO510391

end

/- TentPointwise.lean -/
section

namespace MO510391

open Set

noncomputable def tentDist (b a t : ℝ) (p : ℝ × ℝ) : ℝ :=
  Metric.infDist (planePoint p.1 p.2) (tentNetwork b a t)

theorem infDist_centeredSegment_eq_endpointDistance {b : ℝ} (hb : 0 ≤ b) (p : ℝ×ℝ) :
    Metric.infDist (planePoint p.1 p.2) (OMA.S_mo_510391.centeredSegment (2*b)) =
      endpointDistance b p :=
  infDist_centeredSegment_planePoint hb

theorem tent_central_comparison {b a d M t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hproj : t*(M+t*a) < d) (p : ℝ × ℝ) :
    (tentDist b a t p + tentDist b a t (p.1,-p.2))/2 - endpointDistance b p ≤
      (tentErrorBox a t).indicator (fun _ => t*a) p -
        (goodProjectionBox a d M).indicator
          (fun r => (1-1/Real.sqrt (1+t^2))*|r.2|) p := by
  have hs : 1 ≤ Real.sqrt (1+t^2) := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ 1+t^2 by nlinarith [sq_nonneg t])
  apply comparing_symmetrized_distances hd ht hs (tentDist b a t) (endpointDistance b) _ _ _ _ p
  · intro x y hx
    unfold endpointDistance
    change Real.sqrt ((max 0 (|x|-b))^2+y^2) = |y|
    rw [max_eq_left (sub_nonpos.mpr (hx.trans hab)), zero_pow (by decide), zero_add,
      Real.sqrt_sq_eq_abs]
  · intro x y hx
    have h1 := infDist_tentNetwork_le_centered_outside (t := t) (y := y) ha hab hx.le
    have h2 := infDist_tentNetwork_le_centered_outside (t := t) (y := -y) ha hab hx.le
    rw [infDist_centeredSegment_planePoint (ha.trans hab)] at h1 h2
    simp only [neg_sq] at h2
    change tentDist b a t (x,y) ≤ endpointDistance b (x,y) at h1
    change tentDist b a t (x,-y) ≤ endpointDistance b (x,y) at h2
    linarith
  · intro x y hx
    obtain ⟨hl, hr⟩ := abs_le.mp hx
    exact infDist_tentNetwork_vertical hl hr
  · intro x y hp
    have hy : |y| ≤ M := abs_le.mpr hp.2
    have hmargin : d ≤ |x| ∧ |x| ≤ a-d := by
      rcases hp.1 with h | h
      · have hx : x ≤ 0 := by linarith [h.2]
        rw [abs_of_nonpos hx]
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      · have hx : 0 ≤ x := hd.trans h.1
        rw [abs_of_nonneg hx]
        exact h
    have htd : t*|y| ≤ d := (mul_le_mul_of_nonneg_left hy ht).trans (by
      nlinarith [mul_nonneg (sq_nonneg t) ha])
    exact infDist_tentNetwork_projection ha ht (htd.trans hmargin.1) (by linarith [hmargin.2])

end MO510391

end

/- TentParameters.lean -/
section

namespace MO510391

/-- Parameters for the central triangular perturbation of a segment of half-length b. -/
theorem tent_parameters (b : ℝ) (hb : 0 < b) :
    ∃ q a d M t : ℝ,
      0 < q ∧ q < 1 ∧ 0 < a ∧ a < b/2 ∧
      0 < d ∧ 2*d = (1-q)*a ∧ 0 < M ∧ 0 < t ∧
      q ≤ Real.exp (-(a^2)/2) ∧ q ≤ 1-Real.exp (-(M^2)/2) ∧
      t*(M+t*a) < d ∧
      Real.sqrt (1+t^2) ≤ 2 ∧
      q * Real.sqrt (1+t^2) ≤ 1 ∧
      3*a^2 < q^4 - Real.exp (-((b/2)^2)/2) := by
  let m := Real.exp (-((b/2)^2)/2)
  have hm0 : 0 < m := Real.exp_pos _
  have hm1 : m < 1 := Real.exp_lt_one_iff.mpr (by
    have hp : 0 < (b/2)^2 := by positivity
    linarith)
  let q := Real.sqrt (Real.sqrt ((m+1)/2))
  have hmavg : 0 < (m+1)/2 := by linarith
  have hq0 : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hmavg)
  have hqpow : q^4 = (m+1)/2 := by
    change (Real.sqrt (Real.sqrt ((m+1)/2)))^4 = _
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hmavg.le]
  have hq1 : q < 1 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 4
    norm_num at hh
    linarith
  have hmgap : 0 < q^4-m := by linarith
  let a := min (b/4) (min (Real.sqrt (1-q)) (Real.sqrt ((q^4-m)/6)))
  have ha0 : 0 < a := lt_min (by positivity) (lt_min
    (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by positivity)))
  have hab : a < b/2 := (min_le_left _ _).trans_lt (by linarith)
  have haq : a ≤ Real.sqrt (1-q) := (min_le_right _ _).trans (min_le_left _ _)
  have ham : a ≤ Real.sqrt ((q^4-m)/6) := (min_le_right _ _).trans (min_le_right _ _)
  have hasq_q : a^2 ≤ 1-q := by
    have hh := pow_le_pow_left₀ ha0.le haq 2
    rwa [Real.sq_sqrt (by linarith)] at hh
  have hasq_m : a^2 ≤ (q^4-m)/6 := by
    have hh := pow_le_pow_left₀ ha0.le ham 2
    rwa [Real.sq_sqrt (by positivity)] at hh
  have hexp_a : q ≤ Real.exp (-(a^2)/2) := by
    have hh := Real.add_one_le_exp (-(a^2)/2)
    linarith
  let d := (1-q)*a/2
  have hd0 : 0 < d := div_pos (mul_pos (by linarith) ha0) (by norm_num)
  let M := Real.sqrt (-2 * Real.log (1-q))
  have hlog : Real.log (1-q) < 0 := Real.log_neg (by linarith) (by linarith)
  have hM0 : 0 < M := Real.sqrt_pos.mpr (by linarith)
  have hexp_M : q ≤ 1-Real.exp (-(M^2)/2) := by
    have hh : -(M^2)/2 = Real.log (1-q) := by
      change -(Real.sqrt (-2 * Real.log (1-q)))^2/2 = _
      rw [Real.sq_sqrt (by linarith)]
      ring
    rw [hh, Real.exp_log (by linarith)]
    ring_nf
    exact le_rfl
  let t := min (1/2 : ℝ) (min (Real.sqrt (1-q)) (d/(2*(M+a))))
  have ht0 : 0 < t := lt_min (by norm_num) (lt_min
    (Real.sqrt_pos.mpr (by linarith)) (by positivity))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_d : t ≤ d/(2*(M+a)) := (min_le_right _ _).trans (min_le_right _ _)
  have hproj : t*(M+t*a) < d := by
    have hbound : t*(2*(M+a)) ≤ d :=
      (le_div_iff₀ (by positivity : 0 < 2*(M+a))).mp ht_d
    have hta : t*a ≤ a := mul_le_of_le_one_left ha0.le ht1
    have hh := mul_le_mul_of_nonneg_left (add_le_add_left hta M) ht0.le
    nlinarith
  have htsq : t^2 ≤ 1-q := by
    have htq : t ≤ Real.sqrt (1-q) := (min_le_right _ _).trans (min_le_left _ _)
    have hh := pow_le_pow_left₀ ht0.le htq 2
    rwa [Real.sq_sqrt (by linarith)] at hh
  have hsqr : Real.sqrt (1+t^2) ≤ 1+t^2 := by
    have hss := Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)
    have hnon := Real.sqrt_nonneg (1+t^2)
    nlinarith [sq_nonneg (t^2)]
  have hsq2 : Real.sqrt (1+t^2) ≤ 2 := hsqr.trans (by linarith)
  have hqs : q * Real.sqrt (1+t^2) ≤ 1 := by
    have hh : q * Real.sqrt (1+t^2) ≤ q*(2-q) :=
      mul_le_mul_of_nonneg_left (hsqr.trans (by linarith)) hq0.le
    nlinarith [sq_nonneg (1-q)]
  exact ⟨q, a, d, M, t, hq0, hq1, ha0, hab, hd0, by dsimp [d]; ring, hM0, ht0,
    hexp_a, hexp_M, hproj, hsq2, hqs, by linarith⟩

theorem tent_comparison_arithmetic {a t q m gain pen loss : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hq : 0 ≤ q)
    (hs2 : Real.sqrt (1+t^2) ≤ 2)
    (hqs : q * Real.sqrt (1+t^2) ≤ 1)
    (hgap : 3*a^2 < q^4-m)
    (hgain : 4*a*q^3 ≤ gain)
    (hpen : pen ≤ 4*t^2*a^3)
    (hloss : loss ≤ 4*a*(Real.sqrt (1+t^2)-1)*m) :
    loss + pen - (1-1/Real.sqrt (1+t^2))*gain < 0 := by
  let s := Real.sqrt (1+t^2)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hss : s^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 < s := by
    by_contra! h
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr h), sq_pos_of_pos ht]
  have hqinv : q ≤ 1/s := (le_div_iff₀ hs0).mpr hqs
  have hfactor : (s-1)*q ≤ 1-1/s := by
    calc
      (s-1)*q ≤ (s-1)*(1/s) := mul_le_mul_of_nonneg_left hqinv (sub_nonneg.mpr hs1.le)
      _ = 1-1/s := by field_simp
  have hf0 : 0 ≤ 1-1/s := sub_nonneg.mpr ((div_le_iff₀ hs0).mpr (by linarith))
  have h₁ := mul_le_mul_of_nonneg_left hgain hf0
  have h₂ := mul_le_mul_of_nonneg_right hfactor (by positivity : 0 ≤ 4*a*q^3)
  have hone : (s-1)*(s+1)=t^2 := by nlinarith
  have hpen' : pen ≤ 4*a*(s-1)*((s+1)*a^2) := by
    calc
      pen ≤ 4*t^2*a^3 := hpen
      _ = 4*a*(s-1)*((s+1)*a^2) := by rw [← hone]; ring
  have hstrict : m+(s+1)*a^2 < q^4 := by
    have hh := mul_le_mul_of_nonneg_right (show s+1 ≤ 3 by linarith) (sq_nonneg a)
    linarith
  have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < 4*a*(s-1))
    (sub_neg.mpr hstrict)
  change loss + pen - (1-1/s)*gain < 0
  linarith [show (s-1)*q*(4*a*q^3) = 4*a*(s-1)*q^4 by ring,
    show 4*a*(s-1)*(m+(s+1)*a^2-q^4) =
      4*a*(s-1)*m+4*a*(s-1)*((s+1)*a^2)-4*a*(s-1)*q^4 by ring]

end MO510391

end

/- GaussianCoordinates.lean -/
section

namespace MO510391

open MeasureTheory Set
open OMA.S_mo_510391 (Plane gaussDensity cost)

/-- Lebesgue coordinates in the Euclidean plane. -/
noncomputable def planeCoords : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))

@[simp] theorem planeCoords_apply (x : Plane) : planeCoords x = (x 0, x 1) := rfl

@[simp] theorem planeCoords_symm_apply (p : ℝ × ℝ) : planeCoords.symm p = planePoint p.1 p.2 := by
  apply planeCoords.injective
  simp

theorem planeCoords_measurePreserving : MeasurePreserving planeCoords :=
  (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

theorem planeCoords_symm_measurePreserving : MeasurePreserving planeCoords.symm :=
  planeCoords_measurePreserving.symm

/-- Unnormalized one-dimensional Gaussian weight. -/
noncomputable def gaussWeight (x : ℝ) : ℝ := Real.exp (-x^2 / 2)

theorem gaussWeight_pos (x : ℝ) : 0 < gaussWeight x := Real.exp_pos _

theorem gaussWeight_le_one (x : ℝ) : gaussWeight x ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

@[simp] theorem gaussWeight_neg (x : ℝ) : gaussWeight (-x) = gaussWeight x := by
  simp [gaussWeight]

theorem continuous_gaussWeight : Continuous gaussWeight := by
  unfold gaussWeight
  fun_prop

theorem planePoint_gaussDensity (x y : ℝ) :
    gaussDensity (planePoint x y) = (gaussWeight x * gaussWeight y) / (2 * Real.pi) := by
  rw [gaussDensity, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [planePoint_zero, planePoint_one, gaussWeight, ← Real.exp_add]
  congr 2
  ring

theorem integral_plane_coordinates (f : Plane → ℝ) :
    (∫ z, f z) = ∫ p : ℝ × ℝ, f (planePoint p.1 p.2) := by
  simpa only [planeCoords_symm_apply] using
    (planeCoords_symm_measurePreserving.integral_comp planeCoords.symm.measurableEmbedding f).symm

theorem integrable_gaussWeight : Integrable gaussWeight := by
  convert integrable_exp_neg_mul_sq (b := 1/2) (by norm_num) using 1
  funext x
  unfold gaussWeight
  congr 1
  ring

theorem integrable_abs_mul_gaussWeight : Integrable (fun x => |x| * gaussWeight x) := by
  have h : Integrable (fun x => x * gaussWeight x) := by
    convert integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) using 1
    funext x
    unfold gaussWeight
    congr 2
    ring
  simpa only [abs_mul, abs_of_pos (gaussWeight_pos _)] using h.abs

theorem integral_gaussWeight_prod (f : ℝ → ℝ → ℝ)
    (hf : Integrable (fun p : ℝ × ℝ => f p.1 p.2 * (gaussWeight p.1 * gaussWeight p.2))) :
    (∫ p : ℝ × ℝ, f p.1 p.2 * (gaussWeight p.1 * gaussWeight p.2)) =
      ∫ x : ℝ, ∫ y : ℝ, f x y * (gaussWeight x * gaussWeight y) :=
  integral_prod _ hf

/-- Weighted distances to nonempty networks are integrable, even for
noncompact networks. -/
theorem integrable_networkDistance_prod {N : Set Plane} (hN : N.Nonempty) :
    Integrable (fun p : ℝ × ℝ =>
      Metric.infDist (planePoint p.1 p.2) N * (gaussWeight p.1 * gaussWeight p.2)) := by
  obtain ⟨a, ha⟩ := hN
  have hi₁ := integrable_abs_mul_gaussWeight.mul_prod integrable_gaussWeight
  have hi₂ := integrable_gaussWeight.mul_prod integrable_abs_mul_gaussWeight
  have hi₃ := (integrable_gaussWeight.const_mul ‖a‖).mul_prod integrable_gaussWeight
  refine ((hi₁.add hi₂).add hi₃).mono' ?_ (ae_of_all _ fun p => ?_)
  · have hc : Continuous fun p : ℝ × ℝ => planePoint p.1 p.2 := by
      rw [continuous_induced_rng]
      exact continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_fst, continuous_snd⟩)
    exact (((Metric.continuous_infDist_pt N).comp hc).mul
      ((continuous_gaussWeight.comp continuous_fst).mul
        (continuous_gaussWeight.comp continuous_snd))).aestronglyMeasurable
  · have hp : ‖planePoint p.1 p.2‖ ≤ |p.1| + |p.2| := by
      have hsq : ‖planePoint p.1 p.2‖ ^ 2 = p.1^2 + p.2^2 := by
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [abs_mul p.1 p.2, abs_nonneg p.1, abs_nonneg p.2,
        mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2), sq_abs p.1, sq_abs p.2,
        norm_nonneg (planePoint p.1 p.2)]
    have hs : Metric.infDist (planePoint p.1 p.2) N ≤ |p.1| + |p.2| + ‖a‖ :=
      (Metric.infDist_le_dist_of_mem ha).trans
        (by
          have ht := dist_triangle (planePoint p.1 p.2) 0 a
          rw [dist_zero_right, dist_zero_left] at ht
          linarith)
    change ‖Metric.infDist (planePoint p.1 p.2) N * (gaussWeight p.1 * gaussWeight p.2)‖ ≤
      (|p.1| * gaussWeight p.1) * gaussWeight p.2 +
        gaussWeight p.1 * (|p.2| * gaussWeight p.2) +
        (‖a‖ * gaussWeight p.1) * gaussWeight p.2
    have hg := mul_nonneg (gaussWeight_pos p.1).le (gaussWeight_pos p.2).le
    rw [Real.norm_of_nonneg (mul_nonneg Metric.infDist_nonneg hg)]
    calc
      _ ≤ (|p.1| + |p.2| + ‖a‖) * (gaussWeight p.1 * gaussWeight p.2) :=
        mul_le_mul_of_nonneg_right hs hg
      _ = _ := by ring

theorem cost_prod (N : Set Plane) : cost N = (2 * Real.pi)⁻¹ *
    ∫ p : ℝ × ℝ, Metric.infDist (planePoint p.1 p.2) N * (gaussWeight p.1 * gaussWeight p.2) := by
  rw [cost, integral_plane_coordinates, ← integral_const_mul]
  congr 1
  funext p
  rw [planePoint_gaussDensity]
  ring

theorem cost_iterated {N : Set Plane} (hN : N.Nonempty) : cost N = (2 * Real.pi)⁻¹ *
    ∫ x : ℝ, ∫ y : ℝ, Metric.infDist (planePoint x y) N * (gaussWeight x * gaussWeight y) := by
  rw [cost_prod, integral_gaussWeight_prod (fun x y => Metric.infDist (planePoint x y) N)
    (integrable_networkDistance_prod hN)]

end MO510391

end

/- TentIntegration.lean -/
section

open Set MeasureTheory

namespace MO510391

/-- Integrate the central perturbation estimate over the symmetric product density. -/
theorem integrated_tent_comparison {a d M t s : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (D C : ℝ × ℝ → ℝ)
    (hD : Integrable fun p : ℝ × ℝ => D p * (gaussWeight p.1 * gaussWeight p.2))
    (hDneg : Integrable fun p : ℝ × ℝ => D (p.1,-p.2) * (gaussWeight p.1 * gaussWeight p.2))
    (hC : Integrable fun p : ℝ × ℝ => C p * (gaussWeight p.1 * gaussWeight p.2))
    (hreflect : (∫ p : ℝ × ℝ, D (p.1,-p.2) * (gaussWeight p.1 * gaussWeight p.2)) =
      ∫ p : ℝ × ℝ, D p * (gaussWeight p.1 * gaussWeight p.2))
    (hbound : ∀ p : ℝ × ℝ, (D p + D (p.1,-p.2))/2 - C p ≤
      (tentErrorBox a t).indicator (fun _ => t*a) p -
        (goodProjectionBox a d M).indicator (fun p : ℝ × ℝ => (1-1/s)*|p.2|) p) :
    (∫ p : ℝ × ℝ, D p * (gaussWeight p.1 * gaussWeight p.2)) -
      (∫ p : ℝ × ℝ, C p * (gaussWeight p.1 * gaussWeight p.2)) ≤
      4*t^2*a^3 - (1-1/s) *
        (∫ p in goodProjectionBox a d M, |p.2| * (tentWeight p.1 * tentWeight p.2)) := by
  let w : ℝ × ℝ → ℝ := fun p : ℝ × ℝ => gaussWeight p.1 * gaussWeight p.2
  let left : ℝ × ℝ → ℝ := fun p : ℝ × ℝ => ((D p + D (p.1,-p.2))/2 - C p) * w p
  let err : ℝ × ℝ → ℝ := (tentErrorBox a t).indicator (fun p : ℝ × ℝ => t*a*w p)
  let gain : ℝ × ℝ → ℝ :=
    (goodProjectionBox a d M).indicator (fun p : ℝ × ℝ => (1-1/s) * (|p.2| * w p))
  have hw : Integrable w := integrable_gaussWeight.mul_prod integrable_gaussWeight
  have hwall : ∀ p, 0 ≤ w p := fun p : ℝ × ℝ =>
    mul_nonneg (gaussWeight_pos p.1).le (gaussWeight_pos p.2).le
  have hleft : left = (fun p : ℝ × ℝ => (D p * w p + D (p.1,-p.2) * w p)/2 - C p*w p) := by
    ext p
    dsimp [left]
    ring
  have hsum : Integrable (fun p : ℝ × ℝ => D p * w p + D (p.1,-p.2)*w p) := hD.add hDneg
  have hleftInt : Integrable left := by
    rw [hleft]
    exact (hsum.div_const 2).sub hC
  have herrInt : Integrable err :=
    (hw.const_mul (t*a)).indicator (tentErrorBox_measurable a t)
  have hga : Integrable (fun p : ℝ × ℝ => |p.2| * w p) := by
    rw [show (fun p : ℝ × ℝ => |p.2| * w p) =
      (fun p : ℝ × ℝ => gaussWeight p.1 * (|p.2| * gaussWeight p.2)) by
        ext p
        dsimp [w]
        ring]
    exact integrable_gaussWeight.mul_prod integrable_abs_mul_gaussWeight
  have hgainInt : Integrable gain :=
    (hga.const_mul (1-1/s)).indicator (goodProjectionBox_measurable a d M)
  have hp p : left p ≤ err p - gain p := by
    have hh := mul_le_mul_of_nonneg_right (hbound p) (hwall p)
    convert hh using 1
    · rfl
    · dsimp [err, gain]
      by_cases he : p ∈ tentErrorBox a t <;> by_cases hg : p ∈ goodProjectionBox a d M <;>
        simp [he, hg] <;> ring
  have hi := integral_mono hleftInt (herrInt.sub hgainInt) hp
  have hli : (∫ p : ℝ × ℝ, left p) = (∫ p : ℝ × ℝ, D p*w p) - (∫ p : ℝ × ℝ, C p*w p) := by
    rw [hleft, integral_sub (hsum.div_const 2) hC, integral_div, integral_add hD hDneg]
    change ((∫ p : ℝ × ℝ, D p*w p)+(∫ p : ℝ × ℝ, D (p.1,-p.2)*w p))/2-(∫ p : ℝ × ℝ, C p*w p) = _
    rw [hreflect]
    ring
  have hri : (∫ p : ℝ × ℝ, err p - gain p) =
      (∫ p in tentErrorBox a t, t*a*w p) -
        (1-1/s)*(∫ p in goodProjectionBox a d M, |p.2| * w p) := by
    rw [integral_sub herrInt hgainInt]
    dsimp [err, gain]
    rw [integral_indicator (tentErrorBox_measurable a t),
      integral_indicator (goodProjectionBox_measurable a d M), integral_const_mul,
      integral_const_mul]
  change (∫ p : ℝ × ℝ, left p) ≤ (∫ p : ℝ × ℝ, err p - gain p) at hi
  rw [hli, hri] at hi
  exact hi.trans (sub_le_sub_right (tent_weight_error_rect_le ha ht) _)

end MO510391

end

/- EndpointBridge.lean -/
section

namespace MO510391

open Set MeasureTheory
open OMA.S_mo_510391 (centeredSegment)

theorem productGaussian_eq_gaussWeight (z : ℝ × ℝ) :
    productGaussian z = gaussWeight z.1*gaussWeight z.2 := by
  simp only [productGaussian,gaussWeight,← Real.exp_add]
  congr 1
  ring

theorem endpointDistance_weight_integrable {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun z => endpointDistance b z*(gaussWeight z.1*gaussWeight z.2)) := by
  have hN : (centeredSegment (2*b)).Nonempty := by
    rw [centeredSegment_two_mul]
    exact ⟨_,left_mem_segment ℝ _ _⟩
  simpa only [infDist_centeredSegment_planePoint hb, endpointDistance] using
    integrable_networkDistance_prod hN

theorem endpoint_shortening_integrals_le (b δ : ℝ) (hδ : 0 ≤ δ) (hδb : δ ≤ b/2) :
    (∫ z, endpointDistance (b-δ) z*(gaussWeight z.1*gaussWeight z.2)) -
        (∫ z, endpointDistance b z*(gaussWeight z.1*gaussWeight z.2)) ≤
      4*δ*Real.exp (-((b/2)^2)/2) := by
  have hI := endpointDistance_weight_integrable (b := b-δ) (by linarith)
  have hJ := endpointDistance_weight_integrable (b := b) (by linarith)
  rw [← integral_sub hI hJ]
  simp only [← sub_mul, ← productGaussian_eq_gaussWeight]
  exact endpoint_shortening_integral_le b δ hδ hδb

end MO510391

end

/- GaussianReflection.lean -/
section

namespace MO510391

open MeasureTheory Set
open OMA.S_mo_510391 (Plane cost)

/-- Reflection of the second coordinate preserves planar Lebesgue measure. -/
noncomputable def verticalReflection : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.refl ℝ).prodCongr (Homeomorph.neg ℝ).toMeasurableEquiv

@[simp] theorem verticalReflection_apply (p : ℝ × ℝ) : verticalReflection p = (p.1, -p.2) := rfl

theorem verticalReflection_measurePreserving : MeasurePreserving verticalReflection := by
  change MeasurePreserving (Prod.map id (fun x : ℝ => -x))
    (volume.prod volume) (volume.prod volume)
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

theorem integral_gauss_reflection (D : ℝ × ℝ → ℝ) :
    (∫ p : ℝ × ℝ, D (p.1, -p.2) * (gaussWeight p.1 * gaussWeight p.2)) =
      ∫ p : ℝ × ℝ, D p * (gaussWeight p.1 * gaussWeight p.2) := by
  simpa only [verticalReflection_apply, gaussWeight_neg] using
    verticalReflection_measurePreserving.integral_comp verticalReflection.measurableEmbedding
      (fun p => D p * (gaussWeight p.1 * gaussWeight p.2))

theorem integrable_gauss_reflection (D : ℝ × ℝ → ℝ)
    (hD : Integrable (fun p : ℝ × ℝ => D p * (gaussWeight p.1 * gaussWeight p.2))) :
    Integrable (fun p : ℝ × ℝ => D (p.1, -p.2) * (gaussWeight p.1 * gaussWeight p.2)) := by
  have hf :=
    (verticalReflection_measurePreserving.integrable_comp_emb verticalReflection.measurableEmbedding).2 hD
  change Integrable (fun p : ℝ × ℝ =>
    D (p.1, -p.2) * (gaussWeight p.1 * gaussWeight (-p.2))) at hf
  simpa only [gaussWeight_neg] using hf

theorem integrable_gauss_pair_average (D : ℝ × ℝ → ℝ)
    (hD : Integrable (fun p : ℝ × ℝ => D p * (gaussWeight p.1 * gaussWeight p.2))) :
    Integrable (fun p : ℝ × ℝ => (D p + D (p.1, -p.2)) / 2 *
      (gaussWeight p.1 * gaussWeight p.2)) := by
  have h := (hD.add (integrable_gauss_reflection D hD)).const_mul ((2 : ℝ)⁻¹)
  convert h using 1
  funext p
  simp only [Pi.add_apply]
  ring

theorem integral_gauss_pair_average (D : ℝ × ℝ → ℝ)
    (hD : Integrable (fun p : ℝ × ℝ => D p * (gaussWeight p.1 * gaussWeight p.2))) :
    (∫ p : ℝ × ℝ, (D p + D (p.1, -p.2)) / 2 * (gaussWeight p.1 * gaussWeight p.2)) =
      ∫ p : ℝ × ℝ, D p * (gaussWeight p.1 * gaussWeight p.2) := by
  calc
    _ = ∫ p : ℝ × ℝ, (2 : ℝ)⁻¹ * (D p * (gaussWeight p.1 * gaussWeight p.2) +
        D (p.1, -p.2) * (gaussWeight p.1 * gaussWeight p.2)) := by
          congr 1
          funext p
          ring
    _ = _ := by
      rw [integral_const_mul, integral_add hD (integrable_gauss_reflection D hD),
        integral_gauss_reflection D]
      ring

theorem cost_prod_reflected {N : Set Plane} (hN : N.Nonempty) : cost N = (2 * Real.pi)⁻¹ *
    ∫ p : ℝ × ℝ, (Metric.infDist (planePoint p.1 p.2) N +
      Metric.infDist (planePoint p.1 (-p.2)) N) / 2 * (gaussWeight p.1 * gaussWeight p.2) := by
  rw [cost_prod, integral_gauss_pair_average (fun p => Metric.infDist (planePoint p.1 p.2) N)
    (integrable_networkDistance_prod hN)]

end MO510391

end

/- StrictImprovement.lean -/
section

open Set MeasureTheory
open scoped ENNReal

namespace MO510391

open OMA.S_mo_510391

/-- A polygonal path of the same length strictly improves the centered segment. -/
theorem shorter_gaussian_cost (b : ℝ) (hb : 0 < b) :
    ∃ N : Set Plane, IsCompact N ∧ IsConnected N ∧
      Measure.hausdorffMeasure 1 N ≤ ENNReal.ofReal (2*b) ∧
      cost N < cost (centeredSegment (2*b)) := by
  obtain ⟨q, a, d, M, t, hq0, _, ha, hab, hd, hda, hM, ht, hqa, hqM, hproj,
    hs2, hqs, hgap⟩ := tent_parameters b hb
  let s := Real.sqrt (1+t^2)
  let δ := a*(s-1)
  let b' := b-δ
  let N := tentNetwork b' a t
  have hs1 : 1 ≤ s := by
    simpa [s] using Real.sqrt_le_sqrt (show 1 ≤ 1+t^2 by nlinarith [sq_nonneg t])
  have hδ : 0 ≤ δ := mul_nonneg ha.le (sub_nonneg.mpr hs1)
  have hδb : δ ≤ b/2 := by
    have hh : δ ≤ a := mul_le_of_le_one_right ha.le (by linarith : s-1 ≤ 1)
    exact hh.trans hab.le
  have hb'a : a ≤ b' := by dsimp [b']; linarith
  have hb' : 0 ≤ b' := ha.le.trans hb'a
  have hNc : IsConnected N := tentNetwork_connected _ _ _
  refine ⟨N, tentNetwork_compact _ _ _, hNc, ?_, ?_⟩
  · have hlen := tentNetwork_length_le (t := t) ha.le hb'a
    change Measure.hausdorffMeasure 1 N ≤ ENNReal.ofReal (2*b' + 2*a*(s-1)) at hlen
    convert hlen using 2
    dsimp [b',δ]
    ring
  have hD : Integrable (fun p : ℝ × ℝ => tentDist b' a t p *
      (gaussWeight p.1 * gaussWeight p.2)) := integrable_networkDistance_prod hNc.nonempty
  have hDneg := integrable_gauss_reflection (tentDist b' a t) hD
  have hreflect := integral_gauss_reflection (tentDist b' a t)
  have hcmp := integrated_tent_comparison ha.le ht.le (tentDist b' a t) (endpointDistance b')
    hD hDneg (endpointDistance_weight_integrable hb') hreflect
    (tent_central_comparison ha.le hb'a hd.le ht.le hproj)
  have he := endpoint_shortening_integrals_le b δ hδ hδb
  have hgain := tent_good_moment_ge ha.le hd hda hM.le hq0.le hqa hqM
  let I (D : ℝ × ℝ → ℝ) := ∫ p, D p * (gaussWeight p.1 * gaussWeight p.2)
  let G := ∫ p in goodProjectionBox a d M, |p.2| * (tentWeight p.1 * tentWeight p.2)
  have hneg := tent_comparison_arithmetic ha ht hq0.le hs2 hqs hgap
    (gain := G) (pen := 4*t^2*a^3) (loss := I (endpointDistance b')-I (endpointDistance b))
    hgain le_rfl (by
      change I (endpointDistance (b-δ))-I (endpointDistance b) ≤ _
      simpa [I, δ, s, mul_assoc, mul_left_comm, mul_comm] using he)
  change I (tentDist b' a t)-I (endpointDistance b') ≤ 4*t^2*a^3-(1-1/s)*G at hcmp
  have hik : I (tentDist b' a t) < I (endpointDistance b) := by linarith
  rw [cost_prod, cost_prod]
  simp_rw [infDist_centeredSegment_eq_endpointDistance hb.le]
  exact mul_lt_mul_of_pos_left hik (by positivity)

theorem gaussian_segment_disproof :
    ¬ (∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, 0 < L → L < L₀ →
      ∀ N : Set Plane, IsCompact N → IsConnected N →
        Measure.hausdorffMeasure 1 N ≤ ENNReal.ofReal L →
          cost (centeredSegment L) ≤ cost N) := by
  rintro ⟨L₀, hL₀, hopt⟩
  let b := L₀/4
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨N, hN₁, hN₂, hN₃, hlt⟩ := shorter_gaussian_cost b hb
  have hh := hopt (2*b) (by positivity) (by dsimp [b]; linarith) N hN₁ hN₂ hN₃
  exact (not_lt_of_ge hh) hlt

end MO510391

end

#print axioms MO510391.shorter_gaussian_cost
#print axioms MO510391.gaussian_segment_disproof
