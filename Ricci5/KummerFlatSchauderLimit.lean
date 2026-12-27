import Ricci5.KummerSchauderRescaling
import Ricci5.KummerChartCompactness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compactness for the actual inhomogeneous flat four-row operator.
Uniform control of the first derivatives is deduced from the equations. -/
noncomputable section
open Set Metric Filter Topology Function
namespace Ricci5.Kummer.Schauder
open ChartCompactness

def formMap (u : I → Field) : C(E,E) := ⟨fun x j => u j x,continuous_pi fun j => (u j).smooth.continuous⟩

theorem form_smooth (u : I → Field) : ContDiff ℝ (⊤ : ℕ∞) (formMap u) :=
  contDiff_pi.mpr fun i => (u i).smooth

def formDeriv (u : I → Field) : C(E,E →L[ℝ] E) :=
  ⟨fderiv ℝ (formMap u),(form_smooth u).continuous_fderiv (by simp)⟩

def basisVec (i : I) : E := Pi.single i 1

theorem form_entry (u : I → Field) (x : E) (i j : I) :
    formDeriv u x (basisVec i) j=(u j).d i x := by
  change fderiv ℝ (fun z k => u k z) x (basisVec i) j=_
  rw [fderiv_pi (fun k => (u k).diff x)]; rfl

private theorem matrix_norm (L : E →L[ℝ] E) {B : ℝ} (hn : 0≤B)
    (h : ∀ i j, |L (basisVec i) j|≤B) : ‖L‖≤4*B := by
  apply L.opNorm_le_bound (by positivity); intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg v))).mpr
  intro j
  have he : v=∑ i, v i • basisVec i := by
    funext i; simp [basisVec,Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  have hv : L v j=∑ i, v i*(L (basisVec i) j) := by
    conv_lhs => rw [he,map_sum]
    simp [Finset.sum_apply]
  rw [Real.norm_eq_abs,hv]
  calc
    _ ≤ ∑ i, |v i*L (basisVec i) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, ‖v‖*B := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (h i j) (abs_nonneg _) (norm_nonneg v)
    _ = _ := by simp; ring

/-- On each fixed chart neighborhood the input bounds may start on a
different tail of the sequence. They involve only the coefficients of the
one-forms and the Hölder seminorms of their four Hodge rows. -/
def FlatData (u : ℕ → I → Field) (α : ℝ) : Prop :=
  ∀ o, ∃ (U J : ℝ) (N : ℕ), 0≤U ∧ 0≤J ∧ ∀ n≥N,
    (∀ j x, x∈closedBall o 3 → |u n j x|≤U) ∧
    ∀ k, HolderOn (hodgeRow (u n) k) (closedBall o 3) α J

theorem local_form_bounds {u : ℕ → I → Field} {α : ℝ} (ha : 0<α) (ha' : α<1)
    (data : FlatData u α) :
    LocalHolderBounds (fun n => formMap (u n)) 1 ∧
    LocalHolderBounds (fun n => formDeriv (u n)) α := by
  obtain ⟨C,hC,H⟩ := interior_hodge ha ha'
  have hb (o : E) : ∃ (U B : ℝ) (N : ℕ), 0≤U ∧ 0≤B ∧ ∀ n≥N,
      ‖formMap (u n) o‖≤U ∧
      (∀ x∈closedBall o (1/2), ‖formDeriv (u n) x‖≤B) ∧
      ∀ x∈closedBall o (1/2), ∀ y∈closedBall o (1/2),
        ‖formDeriv (u n) x-formDeriv (u n) y‖≤B*‖x-y‖^α := by
    obtain ⟨U,J,N,hU,hJ,hd⟩ := data o
    let A:=C*(U+J)
    have hA : 0≤A := mul_nonneg hC.le (add_nonneg hU hJ)
    refine ⟨U,4*A,N,hU,by positivity,fun n hn => ?_⟩
    obtain ⟨hu,hr⟩ := hd n hn
    have hj := H (u n) o hU hJ hu hr
    refine ⟨(pi_norm_le_iff_of_nonneg hU).mpr (fun j => hu j o (mem_closedBall_self (by norm_num))),?_,?_⟩
    · intro x hx
      exact matrix_norm _ hA (fun i j => (form_entry _ _ _ _).symm ▸ (hj j i).1 x hx)
    · intro x hx y hy
      have hn' := matrix_norm (formDeriv (u n) x-formDeriv (u n) y) (mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) α))
        (fun i j => by
          change |formDeriv (u n) x (basisVec i) j-formDeriv (u n) y (basisVec i) j|≤_
          rw [form_entry,form_entry]; exact (hj j i).2 x hx y hy)
      exact hn'.trans_eq (by ring)
  constructor
  · constructor
    · intro o
      obtain ⟨U,_,N,_,_,h⟩ := hb o
      exact ⟨U,N,fun n hn => (h n hn).1⟩
    · intro o
      obtain ⟨_,B,N,_,_,h⟩ := hb o
      refine ⟨1/2,B,N,by norm_num,fun n hn y hy => ?_⟩
      have e := (convex_closedBall o (1/2:ℝ)).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => (form_smooth (u n)).differentiable (by simp) x)
        (h n hn).2.1 (mem_closedBall_self (by norm_num)) hy.le
      rw [dist_comm,dist_eq_norm,dist_eq_norm,Real.rpow_one]
      exact e
  · constructor
    · intro o
      obtain ⟨_,B,N,_,_,h⟩ := hb o
      exact ⟨B,N,fun n hn => (h n hn).2.1 o (mem_closedBall_self (by norm_num))⟩
    · intro o
      obtain ⟨_,B,N,_,_,h⟩ := hb o
      refine ⟨1/2,B,N,by norm_num,fun n hn y hy => ?_⟩
      rw [dist_eq_norm,dist_eq_norm,norm_sub_rev y o]
      exact (h n hn).2.2 o (mem_closedBall_self (by norm_num)) y hy.le

def operatorRow (r : I) (L : E →L[ℝ] E) := FlatCone.rows (fun i j => L (basisVec i) j) r

theorem operatorRow_continuous (r : I) : Continuous (operatorRow r) := by
  have e (i j : I) : Continuous (fun L : E →L[ℝ] E => L (basisVec i) j) :=
    (continuous_apply j).comp (ContinuousLinearMap.apply ℝ E (basisVec i)).continuous
  fin_cases r
  · exact (((e 0 0).add (e 1 1)).add (e 2 2)).add (e 3 3)
  · exact (((e 0 1).sub (e 1 0)).add (e 2 3)).sub (e 3 2)
  · exact (((e 0 2).sub (e 2 0)).add (e 3 1)).sub (e 1 3)
  · exact (((e 0 3).sub (e 3 0)).add (e 1 2)).sub (e 2 1)

theorem extract_flat_hodge {u : ℕ → I → Field} {α : ℝ} (ha : 0<α) (ha' : α<1)
    (data : FlatData u α) (hr : ∀ y r, Tendsto (fun n => hodgeRow (u n) r y) atTop (𝓝 0))
    {x : ℕ → E} {p : E} (hx : Tendsto x atTop (𝓝 p)) {c : ℝ} (hc : 0<c)
    (hmark : ∀ᶠ n in atTop, c≤‖formMap (u n) (x n)‖) :
    ∃ (v : C(E,E)) (D : C(E,E →L[ℝ] E)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => formMap (u (φ n))) atTop (𝓝 v) ∧
      Tendsto (fun n => formDeriv (u (φ n))) atTop (𝓝 D) ∧ v p≠0 ∧
      ∀ y, HasFDerivAt v (D y) y ∧ ∀ r, operatorRow r (D y)=0 := by
  obtain ⟨bu,bD⟩ := local_form_bounds ha ha' data
  obtain ⟨v,D,φ,hm,hv,hd,hvD⟩ := extract_first_derivatives _ _
    (fun n x => ((form_smooth (u n)).differentiable (by simp) x).hasFDerivAt)
    (bu.equicont (by norm_num)) (bD.equicont ha) bu.pointBound bD.pointBound
  have ht := hm.tendsto_atTop
  have hne : v p≠0 := marked_nonzero (u:=fun n => formMap (u (φ n))) (s:=fun _ => (1:ℝ)) hv
    (hx.comp ht) tendsto_const_nhds hc (by simpa only [one_mul] using! ht.eventually hmark)
  refine ⟨v,D,φ,hm,hv,hd,hne,fun y => ⟨hvD y,fun r => ?_⟩⟩
  have hd' : Tendsto (fun n => formDeriv (u (φ n)) y) atTop (𝓝 (D y)) :=
    (continuous_eval_const y).continuousAt.tendsto.comp hd
  apply tendsto_nhds_unique (((operatorRow_continuous r).tendsto _).comp hd')
  simpa only [Function.comp_def,operatorRow,form_entry,hodgeRow_eq] using (hr y r).comp ht

end Ricci5.Kummer.Schauder
