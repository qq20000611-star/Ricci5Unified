import Ricci5.KummerMongeVariation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Quantitative quadratic determinant residual in a physical Hermitian
orthonormal frame. The numerical Lipschitz constant is independent of the
Kummer scale and of the resolution chart. -/
noncomputable section
open Set Function
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity RealGeometry

private def whitening (H : HermitianCoframe) : C2 →ₗ[ℂ] C2 :=
  (((Real.sqrt H.A:ℝ):ℂ) • H.first).prod (((Real.sqrt H.B:ℝ):ℂ) • H.second)

private theorem whitening_pair (H : HermitianCoframe) (hp : 0≤H.A ∧ 0≤H.B) (v w : C2) :
    euclideanFrame.pair (whitening H v) (whitening H w)=H.pair v w := by
  have a : ((Real.sqrt H.A:ℂ))^2=H.A := by exact_mod_cast Real.sq_sqrt hp.1
  have b : ((Real.sqrt H.B:ℂ))^2=H.B := by exact_mod_cast Real.sq_sqrt hp.2
  simp [whitening,euclideanFrame,HermitianCoframe.pair]
  linear_combination (norm := ring_nf)
    (starRingEnd ℂ (H.first v)*H.first w)*a+(starRingEnd ℂ (H.second v)*H.second w)*b

private theorem frame_weights (P : BackgroundScale) (i : ChartIndex) (p : C2) :
    0≤(chartFrame P.a P.S i p).A ∧ 0≤(chartFrame P.a P.S i p).B := by
  cases i with
  | window => exact ⟨zero_le_one,zero_le_one⟩
  | cap b s =>
    have hq := capQ_pos P.ha P.hS p
    have hd := capD_pos P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small p
    exact ⟨(div_pos hq (sq_pos_of_pos (weight_pos p.1))).le,
      (div_pos hd (mul_pos (by norm_num) hq)).le⟩

private theorem whitening_inj (P : BackgroundScale) (i : ChartIndex) (p : C2) :
    Injective (whitening (chartFrame P.a P.S i p)) := by
  let H := chartFrame P.a P.S i p
  intro u v e
  apply sub_eq_zero.mp
  by_contra ne
  have positive := chart_positive P.ha P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small i p ne
  have ez : whitening H (u-v)=0 := by rw [map_sub,e,sub_self]
  have z := whitening_pair H (frame_weights P i p) (u-v) (u-v)
  rw [ez,H.diagonal] at z
  have zr := congrArg Complex.re z
  simp [euclideanFrame,HermitianCoframe.pair] at zr
  rw [show H.square (u-v)=i.background P.a P.S p (u-v) from chartFrame_square ..] at zr
  exact positive.ne' zr.symm

def physicalBasisMap (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) : C2 ≃ₗ[ℂ] C2 :=
  (LinearEquiv.ofBijective (whitening (chartFrame P.a P.S F.index F.parameter))
    ⟨whitening_inj P F.index F.parameter,LinearMap.injective_iff_surjective.mp (whitening_inj P F.index F.parameter)⟩).symm

theorem physicalBasis_pair (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (u v : C2) :
    (chartFrame P.a P.S F.index F.parameter).pair (physicalBasisMap P F u) (physicalBasisMap P F v)=
      euclideanFrame.pair u v := by
  rw [←whitening_pair _ (frame_weights P F.index F.parameter)]
  have cancel (w : C2) : whitening (chartFrame P.a P.S F.index F.parameter) (physicalBasisMap P F w)=w :=
    (physicalBasisMap P F).symm_apply_apply w
  rw [cancel,cancel]

abbrev FormEntries := Fin 4 → Fin 4 → ℝ

def physicalEntries (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (B : Two) : FormEntries :=
  fun i j => B ![physicalBasisMap P F (oriented i),physicalBasisMap P F (oriented j)]

def entryPf (A : FormEntries) := A 0 1*A 2 3-A 0 2*A 1 3+A 0 3*A 1 2

theorem quadratic_in_physical_basis (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {y : Resolved}
    (F : SurfaceFrame y) (ha : y∈F.index.active P.S) :
    mongeDensity P f 0 y=entryPf (physicalEntries P F (exactKahlerChart F f)) := by
  let T : C2 →L[ℝ] C2 := (physicalBasisMap P F).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have base (v w : C2) : baseForm P F ![T v,T w]=(euclideanFrame.pair v w).im := by
    rw [baseForm,fundamental_in_chart]
    exact congrArg Complex.im (physicalBasis_pair P F v w)
  have one : pf (fun v w => baseForm P F ![v,w]) (T ∘ oriented)=1 := by
    simp only [pf,comp_apply,base]
    rw [show oriented 0=(1,0) from rfl,show oriented 1=(Complex.I,0) from rfl,
      show oriented 2=(0,1) from rfl,show oriented 3=(0,Complex.I) from rfl]
    norm_num [euclideanFrame,HermitianCoframe.pair]
  rw [pf_under_map] at one
  change T.toLinearMap.det*formPf (baseForm P F)=1 at one
  have val := pf_under_map (exactKahlerChart F f) T oriented
  change entryPf (physicalEntries P F (exactKahlerChart F f))=T.toLinearMap.det*formPf (exactKahlerChart F f) at val
  have nz : formPf (baseForm P F)≠0 := by rw [baseForm_pf]; exact (Wirtinger.chart_hessian_det_pos P F.index F.parameter).ne'
  rw [mongeDensity_in_frame P hf 0 F ha,densityInFrame,zero_smul,zero_add,val,div_eq_iff nz]
  linear_combination -(formPf (exactKahlerChart F f))*one

private theorem abs_entry (A : FormEntries) (i j : Fin 4) : |A i j|≤‖A‖ :=
  (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)

theorem entryPf_difference (A B : FormEntries) :
    |entryPf A-entryPf B|≤3*(‖A‖+‖B‖)*‖A-B‖ := by
  let K := (‖A‖+‖B‖)*‖A-B‖
  have product (i j k l : Fin 4) : |A i j*A k l-B i j*B k l|≤K := by
    rw [show A i j*A k l-B i j*B k l=(A i j-B i j)*A k l+B i j*(A k l-B k l) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have dh (p q : Fin 4) : |A p q-B p q|≤‖A-B‖ := abs_entry (A-B) p q
    calc
      _ ≤ ‖A-B‖*‖A‖+‖B‖*‖A-B‖ := add_le_add
        (mul_le_mul (dh i j) (abs_entry A k l) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul (abs_entry B i j) (dh k l) (abs_nonneg _) (norm_nonneg _))
      _ = K := by dsimp [K]; ring
  have bound (x y z : ℝ) : |x-y+z|≤|x|+|y|+|z| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  rw [show entryPf A-entryPf B=(A 0 1*A 2 3-B 0 1*B 2 3)-(A 0 2*A 1 3-B 0 2*B 1 3)+(A 0 3*A 1 2-B 0 3*B 1 2) by unfold entryPf; ring]
  apply (bound ..).trans
  calc
    _ ≤ K+K+K := add_le_add (add_le_add (product 0 1 2 3) (product 0 2 1 3)) (product 0 3 1 2)
    _ = _ := by dsimp [K]; ring

theorem quadratic_difference_physical (P : BackgroundScale) {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) g)
    {y : Resolved} (F : SurfaceFrame y) (ha : y∈F.index.active P.S) :
    let A := physicalEntries P F (exactKahlerChart F f)
    let B := physicalEntries P F (exactKahlerChart F g)
    |mongeDensity P f 0 y-mongeDensity P g 0 y|≤3*(‖A‖+‖B‖)*‖A-B‖ := by
  rw [quadratic_in_physical_basis P hf F ha,quadratic_in_physical_basis P hg F ha]
  exact entryPf_difference .. 

end Ricci5.Kummer.Forms
