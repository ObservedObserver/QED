import Research.PlanarGeometry
import Research.PlaneQuotient
import Research.PlanarSelection
import Research.PlaneZeroColumn

namespace Research

/-- Integer translations of the centered planar image of the quarter cube cover the plane. -/
def QuarterImage (g : Fin 4 → ℤ × ℤ) : Prop :=
  ∀ x y : ℝ, ∃ (m n : ℤ) (c : Fin 4 → ℝ),
    (∀ i, |c i| ≤ 1 / 4) ∧
    x - (m : ℝ) = ∑ i, ((g i).1 : ℝ) * c i ∧
    y - (n : ℝ) = ∑ i, ((g i).2 : ℝ) * c i

private def changeCoords (p q a b : ℤ) (g : Fin 4 → ℤ × ℤ) (i : Fin 4) : ℤ × ℤ :=
  (p * (g i).1 + q * (g i).2, a * (g i).2 - b * (g i).1)

private theorem cover_of_changeCoords (p q a b : ℤ) (g : Fin 4 → ℤ × ℤ)
    (h : p * a + q * b = 1) (hc : QuarterImage (changeCoords p q a b g)) :
    QuarterImage g := by
  intro x y
  obtain ⟨m, n, c, hr, hx, hy⟩ := hc ((p : ℝ) * x + (q : ℝ) * y)
    ((a : ℝ) * y - (b : ℝ) * x)
  refine ⟨a * m - q * n, b * m + p * n, c, hr, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, changeCoords, Int.cast_add, Int.cast_sub, Int.cast_mul] at hx hy ⊢
    have hR : (p : ℝ) * (a : ℝ) + (q : ℝ) * (b : ℝ) = 1 := by exact_mod_cast h
    linear_combination (a : ℝ) * hx - (q : ℝ) * hy -
      (x - (((g 0).1 : ℝ) * c 0 + ((g 1).1 : ℝ) * c 1 +
        ((g 2).1 : ℝ) * c 2 + ((g 3).1 : ℝ) * c 3)) * hR
  · simp only [Fin.sum_univ_four, changeCoords, Int.cast_add, Int.cast_sub, Int.cast_mul] at hx hy ⊢
    have hR : (p : ℝ) * (a : ℝ) + (q : ℝ) * (b : ℝ) = 1 := by exact_mod_cast h
    linear_combination (b : ℝ) * hx + (p : ℝ) * hy -
      (y - (((g 0).2 : ℝ) * c 0 + ((g 1).2 : ℝ) * c 1 +
        ((g 2).2 : ℝ) * c 2 + ((g 3).2 : ℝ) * c 3)) * hR

private theorem exists_horizontal (g : Fin 4 → ℤ × ℤ) (i : Fin 4) (hi : g i ≠ (0, 0)) :
    ∃ p q a b d : ℤ, p * a + q * b = 1 ∧ 0 < d ∧ d = ((g i).1.gcd (g i).2 : ℤ) ∧
      changeCoords p q a b g i = (d, 0) := by
  let x := (g i).1
  let y := (g i).2
  let d : ℤ := x.gcd y
  have hdNat : 0 < x.gcd y := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        exact hi (Prod.ext hx hy)
      exact Int.gcd_pos_of_ne_zero_right _ hy
    · exact Int.gcd_pos_of_ne_zero_left _ hx
  have hd : 0 < d := by
    change (0 : ℤ) < (x.gcd y : ℤ)
    exact_mod_cast hdNat
  let a := x / d
  let b := y / d
  let p := x.gcdA y
  let q := x.gcdB y
  have hx : d * a = x := by
    simpa only [mul_comm d] using Int.ediv_mul_cancel (Int.gcd_dvd_left x y)
  have hy : d * b = y := by
    simpa only [mul_comm d] using Int.ediv_mul_cancel (Int.gcd_dvd_right x y)
  have hbez : d = x * p + y * q := Int.gcd_eq_gcd_ab x y
  have hdet : p * a + q * b = 1 := by
    apply mul_left_cancel₀ hd.ne'
    rw [mul_add, mul_one, show d * (p * a) = p * (d * a) by ring,
      show d * (q * b) = q * (d * b) by ring, hx, hy, hbez]
    ring
  refine ⟨p, q, a, b, d, hdet, hd, rfl, ?_⟩
  apply Prod.ext
  · change p * x + q * y = d
    linear_combination -hbez
  · change a * y - b * x = 0
    linear_combination b * hx - a * hy

/-- Signed two-dimensional determinant of generators. -/
def generatorDet (g : Fin 4 → ℤ × ℤ) (i j : Fin 4) : ℤ :=
  (g i).1 * (g j).2 - (g i).2 * (g j).1

private theorem det_changeCoords (p q a b : ℤ) (g : Fin 4 → ℤ × ℤ)
    (h : p * a + q * b = 1) (i j : Fin 4) :
    generatorDet (changeCoords p q a b g) i j = generatorDet g i j := by
  simp only [generatorDet, changeCoords]
  linear_combination ((g i).1 * (g j).2 - (g i).2 * (g j).1) * h

private def orient (z : ℤ) : ℝ := if 0 ≤ z then 1 else -1

private theorem orient_abs (z : ℤ) : |orient z| = 1 := by
  unfold orient
  split <;> norm_num

private theorem orient_mul (z : ℤ) : orient z * (z : ℝ) = |(z : ℝ)| := by
  unfold orient
  split
  · rw [one_mul, abs_of_nonneg (by exact_mod_cast ‹0 ≤ z›)]
  · have h : z ≤ 0 := by omega
    rw [neg_one_mul, abs_of_nonpos (by exact_mod_cast h)]

private theorem horizontal_cover_of_minors (g : Fin 4 → ℤ × ℤ)
    (h0 : g 0 = (1, 0))
    (hA : 0 < |generatorDet g 0 1|)
    (hAB : |generatorDet g 0 1| ≤ |generatorDet g 0 2|)
    (hD : |generatorDet g 0 2| ≤ |generatorDet g 1 2|)
    (hwidth : 2 * |generatorDet g 0 1| * |generatorDet g 0 2| +
      max 0 (2 - |generatorDet g 0 3|) * |generatorDet g 1 2| ≤
      (|generatorDet g 0 1| + |generatorDet g 0 2|) * |generatorDet g 1 2|) : QuarterImage g := by
  let A : ℝ := |((g 1).2 : ℝ)|
  let B : ℝ := |((g 2).2 : ℝ)|
  let C : ℝ := |((g 3).2 : ℝ)|
  let u : ℝ := orient (g 1).2 * ((g 1).1 : ℝ)
  let v : ℝ := orient (g 2).2 * ((g 2).1 : ℝ)
  let w : ℝ := orient (g 3).2 * ((g 3).1 : ℝ)
  let D : ℝ := |u * B - v * A|
  have hD_eq :
      D = |((g 1).1 : ℝ) * ((g 2).2 : ℝ) - ((g 1).2 : ℝ) * ((g 2).1 : ℝ)| := by
    change |u * B - v * A| = _
    have heq : u * B - v * A = orient (g 1).2 * orient (g 2).2 *
        (((g 1).1 : ℝ) * ((g 2).2 : ℝ) - ((g 1).2 : ℝ) * ((g 2).1 : ℝ)) := by
      dsimp only [u, v, B, A]
      rw [← orient_mul (g 2).2, ← orient_mul (g 1).2]
      ring
    rw [heq, abs_mul, abs_mul, orient_abs, orient_abs, one_mul, one_mul]
  have hn (i : Fin 4) : generatorDet g 0 i = (g i).2 := by simp [generatorDet, h0]
  have hAr : 0 < A := by
    rw [hn] at hA
    dsimp only [A]
    exact_mod_cast hA
  have hABr : A ≤ B := by
    simp only [hn] at hAB
    dsimp only [A, B]
    exact_mod_cast hAB
  have hDr : B ≤ D := by
    rw [hD_eq]
    simp only [hn] at hD
    simp only [generatorDet] at hD
    dsimp only [B]
    exact_mod_cast hD
  have hDr_pos : 0 < D := hAr.trans_le (hABr.trans hDr)
  have hwidthR : 2 * A * B + max 0 (2 - C) * D ≤ (A + B) * D := by
    rw [hD_eq]
    simp only [hn] at hwidth
    simp only [generatorDet] at hwidth
    dsimp only [A, B, C]
    exact_mod_cast hwidth
  have hs : A * (2 * B / D) + max 0 (2 - C) ≤ A + B := by
    apply le_of_mul_le_mul_right _ hDr_pos
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hDr_pos.ne']
    linarith
  intro x y
  obtain ⟨m, n, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hx, hy⟩ :=
    horizontal_cover_of_cross_section A B C u v w hAr hABr hDr hs (4 * x) (4 * y)
  let c : Fin 4 → ℝ := ![c0 / 4, orient (g 1).2 * c1 / 4, orient (g 2).2 * c2 / 4,
    orient (g 3).2 * c3 / 4]
  refine ⟨m, n, c, fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp [c, abs_div, abs_mul, orient_abs] <;> linarith
  · simp [Fin.sum_univ_four, c, h0]
    dsimp only [u, v, w] at hx
    linarith
  · simp [Fin.sum_univ_four, c, h0]
    dsimp only [A, B, C] at hy
    rw [← orient_mul (g 1).2, ← orient_mul (g 2).2, ← orient_mul (g 3).2] at hy
    linarith

/-- The cross-section test in terms of integer determinants. -/
theorem quarterImage_of_minors (g : Fin 4 → ℤ × ℤ)
    (h0 : (g 0).1.gcd (g 0).2 = 1)
    (hA : 0 < |generatorDet g 0 1|)
    (hAB : |generatorDet g 0 1| ≤ |generatorDet g 0 2|)
    (hD : |generatorDet g 0 2| ≤ |generatorDet g 1 2|)
    (hwidth : 2 * |generatorDet g 0 1| * |generatorDet g 0 2| +
      max 0 (2 - |generatorDet g 0 3|) * |generatorDet g 1 2| ≤
      (|generatorDet g 0 1| + |generatorDet g 0 2|) * |generatorDet g 1 2|) : QuarterImage g := by
  have hn : g 0 ≠ (0, 0) := by
    intro h
    simp [h] at h0
  obtain ⟨p, q, a, b, d, hdet, _, hd, hg⟩ := exists_horizontal g 0 hn
  have hd' : d = 1 := by rw [hd, h0]; norm_num
  apply cover_of_changeCoords p q a b g hdet
  apply horizontal_cover_of_minors
  · rw [hg, hd']
  · simpa only [det_changeCoords p q a b g hdet] using hA
  · simpa only [det_changeCoords p q a b g hdet] using hAB
  · simpa only [det_changeCoords p q a b g hdet] using hD
  · simpa only [det_changeCoords p q a b g hdet] using hwidth

private def horizontalLength (g : Fin 4 → ℤ × ℤ) (i : Fin 4) : ℤ :=
  if (g i).2 = 0 then |(g i).1| else 0

private theorem round_half (x : ℝ) : ∃ z : ℤ, |x - (z : ℝ)| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [Int.floor_le (x + 1 / 2)]
  · linarith [Int.lt_floor_add_one (x + 1 / 2)]

private theorem horizontal_cover_of_lengths (g : Fin 4 → ℤ × ℤ)
    (hv : (2 : ℤ) ≤ ∑ i, |(g i).2|) (hh : (2 : ℤ) ≤ ∑ i, horizontalLength g i) :
    QuarterImage g := by
  let W : ℝ := ∑ i : Fin 4, |((g i).2 : ℝ)|
  let U : ℝ := ∑ i : Fin 4, (horizontalLength g i : ℝ)
  have hW : 2 ≤ W := by dsimp only [W]; exact_mod_cast hv
  have hU : 2 ≤ U := by dsimp only [U]; exact_mod_cast hh
  have hWp : 0 < W := by linarith
  have hUp : 0 < U := by linarith
  intro x y
  obtain ⟨n, hn⟩ := round_half y
  let y' := y - (n : ℝ)
  let r (i : Fin 4) : ℝ := if (g i).2 = 0 then 0 else orient (g i).2
  let s (i : Fin 4) : ℝ := if (g i).2 = 0 then orient (g i).1 else 0
  let x0 : ℝ := ∑ i, ((g i).1 : ℝ) * (r i * (y' / W))
  obtain ⟨m, hm⟩ := round_half (x - x0)
  let x' := x - x0 - (m : ℝ)
  have hx' : |x'| ≤ 1 / 2 := hm
  have hy' : |y'| ≤ 1 / 2 := hn
  have hx'B : |x' / U| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hUp, div_le_iff₀ hUp]
    linarith
  have hy'B : |y' / W| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hWp, div_le_iff₀ hWp]
    linarith
  let c (i : Fin 4) : ℝ := r i * (y' / W) + s i * (x' / U)
  refine ⟨m, n, c, fun i => ?_, ?_, ?_⟩
  · by_cases hi : (g i).2 = 0
    · simpa [c, r, s, hi, abs_mul, orient_abs] using hx'B
    · simpa [c, r, s, hi, abs_mul, orient_abs] using hy'B
  · have hhor (i : Fin 4) : ((g i).1 : ℝ) * s i = (horizontalLength g i : ℝ) := by
      by_cases hi : (g i).2 = 0
      · simp only [horizontalLength, s, hi, ite_true, Int.cast_abs]
        rw [mul_comm, orient_mul]
      · simp [horizontalLength, s, hi]
    dsimp only [c]
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, hhor, ← Finset.sum_mul]
    have hport : (∑ i, ((g i).1 : ℝ) * r i) * (y' / W) = x0 := by
      simp only [x0, Finset.sum_mul, mul_assoc]
    rw [hport]
    change x - (m : ℝ) = x0 + U * (x' / U)
    rw [mul_div_cancel₀ _ hUp.ne']
    dsimp only [x']
    ring
  · have hvert (i : Fin 4) : ((g i).2 : ℝ) * r i = |((g i).2 : ℝ)| := by
      by_cases hi : (g i).2 = 0
      · simp [r, hi]
      · simp only [r, hi, ite_false]
        rw [mul_comm, orient_mul]
    have hnull (i : Fin 4) : ((g i).2 : ℝ) * s i = 0 := by
      by_cases hi : (g i).2 = 0 <;> simp [s, hi]
    dsimp only [c]
    simp only [mul_add, ← mul_assoc, hvert, hnull, zero_mul, add_zero, ← Finset.sum_mul]
    change y' = W * (y' / W)
    rw [mul_div_cancel₀ _ hWp.ne']

private theorem two_le_sum {f : Fin 4 → ℤ} {i j : Fin 4} (hij : i ≠ j)
    (h : ∀ k, 0 ≤ f k) (hi : 0 < f i) (hj : 0 < f j) :
    2 ≤ ∑ k, f k := by
  calc
    2 ≤ f i + f j := by omega
    _ = ∑ k ∈ ({i, j} : Finset (Fin 4)), f k := by simp [hij]
    _ ≤ ∑ k, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => h k)

private theorem positive_vertical_length (b : Fin 4 → ℤ) (v : Fin 4 → ℕ)
    (hpos : ∀ i, 0 < v i) (hnonzero : ∃ i, b i ≠ 0)
    (hdot : (∑ i, b i * (v i : ℤ)) = 0) : 2 ≤ ∑ i, |b i| := by
  obtain ⟨i, hi⟩ := hnonzero
  have hnext : ∃ j, j ≠ i ∧ b j ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => by simp [h j hj])] at hdot
    have hv : (v i : ℤ) ≠ 0 := by exact_mod_cast (hpos i).ne'
    exact (mul_ne_zero hi hv) hdot
  obtain ⟨j, hji, hj⟩ := hnext
  exact two_le_sum hji.symm (fun _ => abs_nonneg _) (abs_pos.mpr hi) (abs_pos.mpr hj)

/-- Nonprimitive horizontal generators or two parallel generators give a unit horizontal
interval in each relevant cross section. -/
theorem quarterImage_of_wide_generator (g : Fin 4 → ℤ × ℤ) (v : Fin 4 → ℕ)
    (hpos : ∀ i, 0 < v i)
    (hsurj : ∀ p q : ℤ, ∃ z : Fin 4 → ℤ,
      (∑ i, (g i).1 * z i) = p ∧ (∑ i, (g i).2 * z i) = q)
    (horth : (∑ i, (g i).1 * (v i : ℤ)) = 0 ∧ (∑ i, (g i).2 * (v i : ℤ)) = 0)
    (i : Fin 4) (hi : g i ≠ (0, 0))
    (hwide : 2 ≤ (g i).1.gcd (g i).2 ∨
      ∃ j, i ≠ j ∧ g j ≠ (0, 0) ∧ generatorDet g i j = 0) :
    QuarterImage g := by
  obtain ⟨p, q, a, b, d, hdet, hd, hdg, hdir⟩ := exists_horizontal g i hi
  apply cover_of_changeCoords p q a b g hdet
  let f := changeCoords p q a b g
  change f i = (d, 0) at hdir
  have hlin (z : Fin 4 → ℤ) : (∑ k, (f k).2 * z k) =
      a * (∑ k, (g k).2 * z k) - b * (∑ k, (g k).1 * z k) := by
    simp only [f, changeCoords, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hV : 2 ≤ ∑ k, |(f k).2| := by
    apply positive_vertical_length (fun k => (f k).2) v hpos
    · by_contra! hz
      obtain ⟨u, hu, hu'⟩ := hsurj 0 1
      obtain ⟨w, hw, hw'⟩ := hsurj 1 0
      have h0 := hlin u
      have h1 := hlin w
      simp [hz, hu, hu'] at h0
      simp [hz, hw, hw'] at h1
      simp [← h0, h1] at hdet
    · rw [hlin, horth.1, horth.2]
      simp
  have hnonneg (k : Fin 4) : 0 ≤ horizontalLength f k := by
    unfold horizontalLength
    split <;> positivity
  have hhi : horizontalLength f i = d := by
    simp [horizontalLength, hdir, abs_of_pos hd]
  apply horizontal_cover_of_lengths f hV
  rcases hwide with hwide | ⟨j, hij, hj, hDj⟩
  · have hd' : (2 : ℤ) ≤ d := by rw [hdg]; exact_mod_cast hwide
    calc
      2 ≤ horizontalLength f i := by rwa [hhi]
      _ ≤ ∑ k, horizontalLength f k :=
        Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ i)
  · have hDz : generatorDet f i j = 0 :=
      (det_changeCoords p q a b g hdet i j).trans hDj
    have hzero : (f j).2 = 0 := by
      simp only [generatorDet, hdir, zero_mul, sub_zero] at hDz
      exact (mul_eq_zero.mp hDz).resolve_left hd.ne'
    have hfst : (f j).1 ≠ 0 := by
      intro hfst
      have hx : p * (g j).1 + q * (g j).2 = 0 := hfst
      have hy : a * (g j).2 - b * (g j).1 = 0 := hzero
      apply hj
      apply Prod.ext
      · change (g j).1 = 0
        linear_combination a * hx - q * hy - (g j).1 * hdet
      · change (g j).2 = 0
        linear_combination b * hx + p * hy - (g j).2 * hdet
    exact two_le_sum hij hnonneg (by rwa [hhi]) (by
      simp [horizontalLength, hzero, abs_pos.mpr hfst])

private theorem quarterImage_reindex (g : Fin 4 → ℤ × ℤ) (e : Fin 4 ≃ Fin 4)
    (h : QuarterImage (g ∘ e)) : QuarterImage g := by
  intro x y
  obtain ⟨m, n, c, hr, hx, hy⟩ := h x y
  refine ⟨m, n, c ∘ e.symm, fun i => hr (e.symm i), ?_, ?_⟩
  · rw [← Equiv.sum_comp e (fun i => ((g i).1 : ℝ) * (c ∘ e.symm) i)]
    simpa [Function.comp_def] using hx
  · rw [← Equiv.sum_comp e (fun i => ((g i).2 : ℝ) * (c ∘ e.symm) i)]
    simpa [Function.comp_def] using hy

private theorem quarterImage_of_nonparallel (g : Fin 4 → ℤ × ℤ)
    (hprimitive : ∀ i, (g i).1.gcd (g i).2 = 1)
    (hnonparallel : ∀ i j, i ≠ j → generatorDet g i j ≠ 0) :
    QuarterImage g := by
  obtain ⟨e, hA, hAB, hD, hw⟩ :=
    exists_planar_selection g (by simpa [planarMinor, generatorDet] using hnonparallel)
  apply quarterImage_reindex g e
  apply quarterImage_of_minors
  · exact hprimitive (e 0)
  · simpa only [planarMinor, generatorDet, Function.comp_apply] using hA
  · simpa only [planarMinor, generatorDet, Function.comp_apply] using hAB
  · simpa only [planarMinor, generatorDet, Function.comp_apply] using hD
  · simpa only [planarMinor, generatorDet, Function.comp_apply] using hw

/-- The planar quotient of a positive, pairwise distinct four-speed vector is covered
by its quarter cube and integer translations. -/
theorem planar_quarter_coverage (v : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i)
    (hinj : Function.Injective v) (a b : Fin 4 → ℤ)
    (hsurj : ∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q)
    (ha : planeDotInt a (fun i => (v i : ℤ)) = 0)
    (hb : planeDotInt b (fun i => (v i : ℤ)) = 0) :
    QuarterImage (fun i => (a i, b i)) := by
  let g : Fin 4 → ℤ × ℤ := fun i => (a i, b i)
  change QuarterImage g
  have hwide (i : Fin 4) (hi : g i ≠ (0, 0)) :
      2 ≤ (g i).1.gcd (g i).2 ∨
        (∃ j, i ≠ j ∧ g j ≠ (0, 0) ∧ generatorDet g i j = 0) → QuarterImage g := by
    exact quarterImage_of_wide_generator g v hpos hsurj ⟨ha, hb⟩ i hi
  by_cases hn : ∃ i, g i ≠ (0, 0) ∧ 2 ≤ (g i).1.gcd (g i).2
  · obtain ⟨i, hi, hgi⟩ := hn
    exact hwide i hi (Or.inl hgi)
  have hprimitive (i : Fin 4) (hi : g i ≠ (0, 0)) : (g i).1.gcd (g i).2 = 1 := by
    obtain ⟨_, _, _, _, d, _, hd, hdg, _⟩ := exists_horizontal g i hi
    have hsmall : ¬ 2 ≤ (g i).1.gcd (g i).2 := fun hh => hn ⟨i, hi, hh⟩
    have hdp : 0 < (g i).1.gcd (g i).2 := by rw [hdg] at hd; exact_mod_cast hd
    omega
  by_cases hz : ∃ l, g l = (0, 0)
  · obtain ⟨l, hl⟩ := hz
    have hal : a l = 0 := congrArg Prod.fst hl
    have hbl : b l = 0 := congrArg Prod.snd hl
    exact planar_coverage_of_zero_column a b v l hpos hinj hal hbl ha hb hsurj (by
      intro e he
      dsimp only
      intro hA hAB hBD hineq
      change QuarterImage g
      have hzero : g (e 3) = (0, 0) := he ▸ hl
      apply quarterImage_reindex g e
      apply quarterImage_of_minors
      · apply hprimitive
        intro hh
        simp [planarMinor, g, show a (e 0) = 0 from congrArg Prod.fst hh,
          show b (e 0) = 0 from congrArg Prod.snd hh] at hA
      · simpa only [planarMinor, generatorDet, Function.comp_apply, g] using hA
      · simpa only [planarMinor, generatorDet, Function.comp_apply, g] using hAB
      · simpa only [planarMinor, generatorDet, Function.comp_apply, g] using hBD
      · simpa [planarMinor, generatorDet, Function.comp_def, hzero, g, hal, hbl, he] using hineq)
  push Not at hz
  by_cases hp : ∃ i j, i ≠ j ∧ generatorDet g i j = 0
  · obtain ⟨i, j, hij, hd⟩ := hp
    exact hwide i (hz i) (Or.inr ⟨j, hij, hz j, hd⟩)
  push Not at hp
  exact quarterImage_of_nonparallel g (fun i => hprimitive i (hz i)) hp

/-- Two independent integer directions suffice for the quarter-radius bound. -/
theorem centeredPlane_four_quarter (v : Fin 4 → ℕ) (w : Fin 4 → ℤ)
    (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (htrans : ¬ ∃ t : ℝ, ∀ i, (w i : ℝ) = t * (v i : ℝ)) :
    CenteredPlane v w (1 / 4) :=
  centeredPlane_of_planar_coverage v w (1 / 4) (hpos 0) htrans
    (planar_quarter_coverage v hpos hinj)

/-- Only normalized speed vectors with all entries at most 1000 require finite checking. -/
theorem shifted_four_of_bounded
    (hbounded : ∀ v : Fin 4 → ℕ, (∀ i, 0 < v i) → Function.Injective v →
      (∀ i, v i ≤ 1000) → Centered v (3 / 10))
    (v : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)| :=
  shifted_four_of_bounded_and_plane_coverage hbounded centeredPlane_four_quarter v hpos hinj s

/-- The locked loneliness bound for primitive tuples with a speed above 1000. -/
theorem shifted_four_large_primitive (v : Fin 4 → ℕ)
    (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (c : Fin 4 → ℤ) (hbez : (∑ i, c i * (v i : ℤ)) = 1)
    (j : Fin 4) (hj : 1000 < v j) (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)| := by
  have h := centered_implies_shifted
    (centered_large_primitive_of_plane_coverage centeredPlane_four_quarter v hpos hinj c hbez j hj) s
  norm_num at h
  exact h

end Research
