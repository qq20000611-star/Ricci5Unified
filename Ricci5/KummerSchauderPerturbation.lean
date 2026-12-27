import Ricci5.KummerFlatSchauder
import Mathlib.Analysis.Calculus.ContDiff.RCLike

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Absorption of small C^α perturbations of the four flat principal rows.
For compactly supported smooth one-forms the global estimate has no
input involving an unknown first derivative of the one-form. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder

def JetBound (u : I → Field) (α A : ℝ) : Prop :=
  0≤A ∧ ∀ j i, (∀ x, |(u j).d i x|≤A) ∧ HolderOn ((u j).d i) univ α A

theorem small_power {d α : ℝ} (hd : 0≤d) (h : d≤1) (ha : 0<α) (ha' : α≤1) : d≤d^α := by
  rcases hd.eq_or_lt with he|he
  · simp [←he,Real.zero_rpow ha.ne']
  · calc
      d=d^(1:ℝ) := (Real.rpow_one d).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge he h ha'

theorem flat_global {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : I → Field) {U J : ℝ}, 0≤U → 0≤J →
      (∀ j x, |u j x|≤U) → (∀ k, HolderOn (hodgeRow u k) univ α J) → JetBound u α (C*(U+J)) := by
  obtain ⟨C,hC,H⟩ := interior_hodge ha ha'
  refine ⟨4*C,by positivity,fun u U J hU hJ hu hr => ⟨by positivity,fun j i => ?_⟩⟩
  let A:=C*(U+J)
  have hA : 0≤A := mul_nonneg hC.le (add_nonneg hU hJ)
  have localB (o : E) := H u o hU hJ (fun k x _ => hu k x)
    (fun k x _ y _ => hr k x (mem_univ _) y (mem_univ _)) j i
  have HB (x : E) : |(u j).d i x|≤A := (localB x).1 x (mem_closedBall_self (by norm_num))
  constructor
  · intro x
    calc
      _ ≤ A := HB x
      _ ≤ 4*C*(U+J) := by dsimp [A] at *; linarith
  · intro x _ y _
    by_cases hxy : ‖x-y‖≤1/2
    · have hy : y∈closedBall x (1/2) := by rw [mem_closedBall,dist_eq_norm,norm_sub_rev]; exact hxy
      have hv := (localB x).2 x (mem_closedBall_self (by norm_num)) y hy
      exact hv.trans (mul_le_mul_of_nonneg_right (by change C*(U+J)≤_; nlinarith [hA]) (Real.rpow_nonneg (norm_nonneg _) _))
    · have hhalf : (1/2:ℝ)≤‖x-y‖^α := (small_power (by norm_num) (by norm_num) ha ha'.le).trans
          (Real.rpow_le_rpow (by norm_num) (le_of_not_ge hxy) ha.le)
      have ht := mul_le_mul_of_nonneg_left hhalf hA
      have hh := (abs_sub _ _).trans (add_le_add (HB x) (HB y))
      change _≤4*C*(U+J)*‖x-y‖^α
      dsimp [A] at ht hh
      linarith

abbrev Coefficients := I → I → I → E → ℝ

def perturbation (a : Coefficients) (u : I → Field) (k : I) (x : E) :=
  ∑ j, ∑ i, a k j i x*(u j).d i x

def variableRow (a : Coefficients) (u : I → Field) (k : I) (x : E) :=
  hodgeRow u k x+perturbation a u k x

def SmallCoefficients (a : Coefficients) (α ε : ℝ) : Prop :=
  ∀ k j i, (∀ x, |a k j i x|≤ε) ∧ HolderOn (a k j i) univ α ε

private theorem holder_sum {f : I → E → ℝ} {α B : ℝ} (h : ∀ i, HolderOn (f i) univ α B) :
    HolderOn (fun x => ∑ i, f i x) univ α (4*B) := by
  intro x hx y hy
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |f i x-f i y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, B*‖x-y‖^α := Finset.sum_le_sum fun i _ => h i x hx y hy
    _ = _ := by simp; ring

theorem perturbation_holder {a : Coefficients} {u : I → Field} {α ε A : ℝ}
    (he : 0≤ε) (ha : SmallCoefficients a α ε) (h : JetBound u α A) (k : I) :
    HolderOn (perturbation a u k) univ α (32*ε*A) := by
  have term (j i : I) : HolderOn (fun x => a k j i x*(u j).d i x) univ α (2*ε*A) := by
    intro x hx y hy
    let f:=(u j).d i
    let b:=a k j i
    change |b x*f x-b y*f y|≤_
    rw [show b x*f x-b y*f y=b x*(f x-f y)+(b x-b y)*f y by ring]
    have e := ha k j i
    have v := h.2 j i
    calc
      _ ≤ |b x*(f x-f y)|+|(b x-b y)*f y| := abs_add_le _ _
      _ ≤ ε*(A*‖x-y‖^α)+(ε*‖x-y‖^α)*A := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul (e.1 x) (v.2 x hx y hy) (abs_nonneg _) he)
          (mul_le_mul (e.2 x hx y hy) (v.1 y) (abs_nonneg _) (mul_nonneg he (Real.rpow_nonneg (norm_nonneg _) _)))
      _ = _ := by ring
  have hh := holder_sum fun j => holder_sum (term j)
  change HolderOn (fun x => ∑ j, ∑ i, a k j i x*(u j).d i x) univ α _
  rwa [show 4*(4*(2*ε*A))=32*ε*A by ring] at hh

private theorem compact_bounds {f : Field} (hf : HasCompactSupport f) {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ A : ℝ, 0≤A ∧ (∀ x, |f x|≤A) ∧ HolderOn f univ α A := by
  obtain ⟨M,hM⟩ := hf.exists_bound_of_continuous f.smooth.continuous
  obtain ⟨L,hL⟩ := f.smooth.lipschitzWith_of_hasCompactSupport hf (by simp)
  have hM0 : 0≤M := (norm_nonneg (f 0)).trans (hM 0)
  let A:=2*M+(L:ℝ)
  have hL0 := L.coe_nonneg
  refine ⟨A,by dsimp [A]; positivity,fun x => (hM x).trans (by dsimp [A]; linarith),?_⟩
  intro x _ y _
  by_cases d : ‖x-y‖≤1
  · have hl := hL.dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at hl
    have hp := small_power (norm_nonneg _) d ha ha'.le
    exact hl.trans (mul_le_mul (by dsimp [A]; linarith) hp (norm_nonneg _) (by dsimp [A]; positivity))
  · have hp := Real.one_le_rpow (le_of_not_ge d) ha.le
    have hA : 2*M≤A := by dsimp [A]; linarith
    exact ((abs_sub _ _).trans (add_le_add (hM x) (hM y))).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hp (show 0≤A by dsimp [A]; positivity)])

private theorem compact_jet {u : I → Field} (hu : ∀ j, HasCompactSupport (u j)) {α : ℝ}
    (ha : 0<α) (ha' : α<1) : ∃ A, JetBound u α A := by
  have p (j i : I) := compact_bounds (f:=(u j).d i) ((hu j).fderiv_apply (𝕜:=ℝ) (Pi.single i 1)) ha ha'
  choose B hn hb hh using p
  let A:=∑ j, ∑ i, B j i
  have hle (j i : I) : B j i≤A := (Finset.single_le_sum (fun k _ => hn j k) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun i _ => hn k i) (Finset.mem_univ j))
  refine ⟨A,(hn 0 0).trans (hle 0 0),fun j i => ⟨fun x => (hb j i x).trans (hle j i),?_⟩⟩
  exact fun x hx y hy => (hh j i x hx y hy).trans (mul_le_mul_of_nonneg_right (hle j i) (Real.rpow_nonneg (norm_nonneg _) _))

private theorem least_jet {u : I → Field} {α : ℝ} (hu : ∃ B, JetBound u α B) :
    ∃ A, JetBound u α A ∧ ∀ B, JetBound u α B → A≤B := by
  let S : Set ℝ := {B | JetBound u α B}
  have hne : S.Nonempty := hu
  have hl : BddBelow S := ⟨0,fun _ h => h.1⟩
  let A:=sInf S
  refine ⟨A,⟨le_csInf hne (fun _ h => h.1),?_⟩,fun _ h => csInf_le hl h⟩
  intro j i
  refine ⟨fun x => le_csInf hne (fun _ h => (h.2 j i).1 x),?_⟩
  intro x hx y hy
  by_cases e : x=y
  · subst y; simp only [sub_self,abs_zero]; exact mul_nonneg (le_csInf hne (fun _ h => h.1)) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hp : 0<‖x-y‖^α := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e)) _
    apply (div_le_iff₀ hp).mp
    exact le_csInf hne (fun _ h => (div_le_iff₀ hp).mpr ((h.2 j i).2 x hx y hy))

/-- A genuine variable-coefficient a priori estimate. Only the source
seminorm and the amplitude of u occur on its right hand side. -/
theorem small_perturbation_estimate {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ (a : Coefficients) (u : I → Field) {U J : ℝ},
      SmallCoefficients a α ε → (∀ j, HasCompactSupport (u j)) → 0≤U → 0≤J →
      (∀ j x, |u j x|≤U) → (∀ k, HolderOn (variableRow a u k) univ α J) →
      JetBound u α (C*(U+J)) := by
  obtain ⟨K,hK,H⟩ := flat_global ha ha'
  let ε:=1/(64*K)
  have hε : 0<ε := by dsimp [ε]; positivity
  refine ⟨ε,2*K,hε,by positivity,?_⟩
  intro a u U J hcoef hcomp hU hJ hu hr
  obtain ⟨A,hA,hmin⟩ := least_jet (compact_jet hcomp ha ha')
  have hflat (k : I) : HolderOn (hodgeRow u k) univ α (J+32*ε*A) := by
    have hp := perturbation_holder hε.le hcoef hA k
    intro x hx y hy
    have e : hodgeRow u k x-hodgeRow u k y=(variableRow a u k x-variableRow a u k y)-
        (perturbation a u k x-perturbation a u k y) := by unfold variableRow; ring
    rw [e,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hr k x hx y hy) (hp x hx y hy))
  have minimal := hmin _ (H u (J:=J+32*ε*A) hU (by have := hA.1; positivity) hu hflat)
  have heq : K*(32*ε*A)=A/2 := by dsimp [ε]; field_simp; ring
  have hm : A≤2*K*(U+J) := by nlinarith
  exact ⟨(hA.1.trans hm),fun j i => ⟨fun x => ((hA.2 j i).1 x).trans hm,
    fun x hx y hy => ((hA.2 j i).2 x hx y hy).trans (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (norm_nonneg _) _))⟩⟩

end Ricci5.Kummer.Schauder
