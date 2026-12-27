import Ricci5.KummerSchauderScale

/-! The complete local first-derivative Schauder estimate for the
four-dimensional flat divergence equation, with a constant independent of
centre and scale. Norms of derivatives of the source do not enter. -/
noncomputable section
open Set Filter Topology Metric Function
namespace Ricci5.Kummer.Schauder

private theorem triangle_diff (a b : ℝ) : |a|≤|b|+|b-a| := by
  calc
    |a|=|b+ -(b-a)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_neg])

private theorem four_diff (a b c d : ℝ) : |a-b|≤|c-a|+|d-b|+|c-d| := by
  calc
    _ = |-(c-a)+(d-b)+(c-d)| := by congr 1; ring
    _ ≤ |-(c-a)+(d-b)|+|c-d| := abs_add_le _ _
    _ ≤ (|-(c-a)|+|d-b|)+|c-d| := add_le_add (abs_add_le _ _) le_rfl
    _ = _ := by rw [abs_neg]

private def firstC (α : ℝ) (i : I) := scaleConst α [i]/α
private def secondC (α : ℝ) (i j : I) := size (eta.jet [i,j])+scaleConst α [j,i]/(1-α)

private theorem firstC_nonneg {α : ℝ} (ha : 0<α) (i : I) : 0≤firstC α i :=
  div_nonneg (scaleConst_nonneg _ _) ha.le
private theorem secondC_nonneg {α : ℝ} (ha : α<1) (i j : I) : 0≤secondC α i j :=
  add_nonneg (size_nonneg _) (div_nonneg (scaleConst_nonneg _ _) (sub_pos.mpr ha).le)

private theorem smooth_difference {u : Field} {F : I → Field} (h : PoissonDiv u F)
    {o x y : E} (hx : x∈closedBall o 1) (hy : y∈closedBall o 1)
    {α J U : ℝ} (ha : 0<α) (ha' : α<1) (hJ : 0≤J) (hU : 0≤U)
    (H : ∀ j, HolderOn (F j) (closedBall o 3) α J) (hu : ∀ z∈closedBall o 3, |u z|≤U)
    (ht : 0<‖y-x‖) (ht' : ‖y-x‖≤1) (i : I) :
    |avg eta (u.d i) y ‖y-x‖-avg eta (u.d i) x ‖y-x‖|≤
      ((∑ j, secondC α i j)*(U+J))*‖y-x‖^α := by
  let v:=y-x
  let t:=‖v‖
  have seg {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : x+s • v∈closedBall o 1 := by
    have e : x+s • v=(1-s) • x+s • y := by dsimp [v]; rw [sub_smul,one_smul,smul_sub]; abel
    rw [e]
    exact (convex_closedBall o 1) hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have bound (s : ℝ) (hs : s∈Ico (0:ℝ) 1) :
      ‖∑ j, v j*avg eta ((u.d i).d j) (x+s • v) t‖ ≤ ((∑ j, secondC α i j)*(U+J))*t^α := by
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ∑ j, |v j*avg eta ((u.d i).d j) (x+s • v) t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, secondC α i j*(U+J)*t^α := by
        apply Finset.sum_le_sum; intro j _
        have hh := hessian_average h (seg ⟨hs.1,hs.2.le⟩) ha ha' hJ hU H hu ht ht' i j
        have hv : |v j|≤t := norm_le_pi_norm v j
        have hn := scaleConst_nonneg α [j,i]
        have hq := div_nonneg hn (sub_pos.mpr ha').le
        have hc : size (eta.jet [i,j])*U+scaleConst α [j,i]/(1-α)*J≤secondC α i j*(U+J) := by
          unfold secondC
          nlinarith [mul_nonneg (size_nonneg (eta.jet [i,j])) hJ,mul_nonneg hq hU]
        rw [abs_mul]
        calc
          _ ≤ t*((secondC α i j*(U+J))*t^(α-1)) :=
            mul_le_mul hv (hh.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le _))) (abs_nonneg _) ht.le
          _ = _ := by
            have ht0 : 0<t := ht
            rw [Real.rpow_sub ht0,Real.rpow_one]
            field_simp [ht0.ne']
      _ = _ := by simp only [Finset.sum_mul]
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (spatial_mean eta (u.d i) x v t s).hasDerivWithinAt) bound
  simpa [v,t,Real.norm_eq_abs] using hm

/-- A local C¹,α estimate on concentric boxes for Δu=div F. The sole
analytic data are an amplitude bound for u and a Hölder bound for F. -/
theorem interior_poisson {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Field) (F : I → Field) (o : E) {U J : ℝ}, 0≤U → 0≤J →
      PoissonDiv u F → (∀ z∈closedBall o 3, |u z|≤U) →
      (∀ j, HolderOn (F j) (closedBall o 3) α J) →
      ∀ i, (∀ x∈closedBall o (1/2), |u.d i x|≤C*(U+J)) ∧
        HolderOn (u.d i) (closedBall o (1/2)) α (C*(U+J)) := by
  let A (i : I) := size (eta.jet [i])+2*firstC α i+∑ j, secondC α i j
  have hn (i : I) : 0≤A i := by
    dsimp [A]
    exact add_nonneg (add_nonneg (size_nonneg _) (mul_nonneg (by norm_num) (firstC_nonneg ha _)))
      (Finset.sum_nonneg fun j _ => secondC_nonneg ha' _ _)
  let K := 1+∑ i, A i
  have hK : 0<K := by dsimp [K]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hn i)]
  have hKi (i : I) : A i≤K := by
    have := Finset.single_le_sum (s:=Finset.univ) (f:=A) (fun j _ => hn j) (Finset.mem_univ i)
    dsimp [K]; linarith
  refine ⟨K/massEta,div_pos hK massEta_pos,?_⟩
  intro u F o U J hU hJ h hu H i
  have hsmall : closedBall o (1/2:ℝ) ⊆ closedBall o 1 := closedBall_subset_closedBall (by norm_num)
  have hs : 0≤∑ j, secondC α i j := Finset.sum_nonneg fun j _ => secondC_nonneg ha' _ _
  have hf := firstC_nonneg ha i
  have hh : 2*firstC α i+∑ j, secondC α i j≤K := by
    have := hKi i; dsimp [A] at this; linarith [size_nonneg (eta.jet [i])]
  have hk : size (eta.jet [i])+firstC α i≤K := by have := hKi i; dsimp [A] at this; linarith
  have pos := massEta_pos
  constructor
  · intro x hx
    have he := gradient_approx h (hsmall hx) ha hJ H (show (1:ℝ)∈Icc 0 1 by norm_num) i
    rw [Real.one_rpow,mul_one] at he
    have hb := unit_jet_bound (hsmall hx) hu [i]
    change |avg eta (u.d i) x 1|≤size (eta.jet [i])*U at hb
    have hu' := triangle_diff (massEta*u.d i x) (avg eta (u.d i) x 1)
    rw [abs_mul,abs_of_pos pos] at hu'
    change _≤firstC α i*J at he
    have hc : massEta*|u.d i x|≤K*(U+J) := by
      nlinarith [mul_le_mul_of_nonneg_right hk (add_nonneg hU hJ),mul_nonneg (size_nonneg (eta.jet [i])) hJ,mul_nonneg hf hU]
    calc
      _ ≤ (K*(U+J))/massEta := (le_div_iff₀ pos).mpr (by simpa [mul_comm] using hc)
      _ = _ := by ring
  · intro x hx y hy
    by_cases hxy : y=x
    · subst y; simp [Real.zero_rpow ha.ne']
    let t:=‖y-x‖
    have ht : 0<t := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have ht' : t≤1 := by
      have h₁ := dist_triangle y o x
      change ‖y-x‖≤1
      rw [←dist_eq_norm]
      linarith [show dist x o≤1/2 from hx,show dist y o≤1/2 from hy,dist_comm o x]
    have htp := Real.rpow_nonneg ht.le α
    have approxAt (z : E) (hz : z∈closedBall o (1/2)) := gradient_approx h (hsmall hz) ha hJ H ⟨ht.le,ht'⟩ i
    have ex := approxAt x hx
    have ey := approxAt y hy
    change _≤firstC α i*J*t^α at ex ey
    have em := smooth_difference h (hsmall hx) (hsmall hy) ha ha' hJ hU H hu ht ht' i
    change _≤((∑ j, secondC α i j)*(U+J))*t^α at em
    have tri := four_diff (massEta*u.d i y) (massEta*u.d i x) (avg eta (u.d i) y t) (avg eta (u.d i) x t)
    rw [←mul_sub,abs_mul,abs_of_pos pos] at tri
    have hc : massEta*|u.d i y-u.d i x|≤K*(U+J)*t^α := by
      have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (add_nonneg hU hJ)) htp
      have b' := mul_nonneg (mul_nonneg hf hU) htp
      linarith [show (2*firstC α i+∑ j, secondC α i j)*(U+J)*t^α =
        2*(firstC α i*J*t^α)+((∑ j, secondC α i j)*(U+J))*t^α+2*(firstC α i*U*t^α) by ring]
    rw [abs_sub_comm,norm_sub_rev x y]
    change _≤K/massEta*(U+J)*t^α
    calc
      _ ≤ (K*(U+J)*t^α)/massEta := (le_div_iff₀ pos).mpr (by simpa only [mul_comm |u.d i y-u.d i x| massEta] using hc)
      _ = _ := by ring

end Ricci5.Kummer.Schauder
