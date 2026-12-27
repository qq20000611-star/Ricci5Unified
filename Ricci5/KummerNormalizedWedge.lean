import Ricci5.KummerMarkedWedge
import Ricci5.KummerDensityDefect

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The determinant-one normalization of the intersection matrix of the
closed triple, its trace-free part, and the nonzero defect on each cap. -/
noncomputable section
open Function Matrix Set
open scoped Quaternion
namespace Ricci5.Kummer.Forms.Gram
open CanonicalForm CapMetric PeriodFrame

abbrev TripleMatrix := Matrix (Fin 3) (Fin 3) ℝ

def unitCoord (p : Period) (i : Fin 3) := p i/magnitude p

theorem unit_sq {p : Period} (hp : 0<magnitude p) :
    (unitCoord p 0)^2+(unitCoord p 1)^2+(unitCoord p 2)^2=1 := by
  unfold unitCoord
  field_simp [hp.ne']
  rw [magnitude_sq,horizontal_sq]

def raw (d : ℝ) (p : Period) : TripleMatrix := fun i j =>
  (if i=j then 1 else 0)+(d-1)*unitCoord p i*unitCoord p j

def tracefree (Q : TripleMatrix) : TripleMatrix := fun i j => Q i j-(if i=j then Q.trace/3 else 0)

def normalized (Q : TripleMatrix) : TripleMatrix := Q.det^(-(1/3):ℝ) • Q

theorem raw_det (d : ℝ) {p : Period} (hp : 0<magnitude p) : (raw d p).det=d := by
  calc
    _ = 1+(d-1)*((unitCoord p 0)^2+(unitCoord p 1)^2+(unitCoord p 2)^2) := by
      rw [Matrix.det_fin_three]
      simp (config := {decide:=true}) [raw]
      ring
    _ = d := by rw [unit_sq hp]; ring

theorem raw_trace (d : ℝ) {p : Period} (hp : 0<magnitude p) : (raw d p).trace=d+2 := by
  rw [Matrix.trace,Fin.sum_univ_three]
  simp only [Matrix.diag_apply,raw,if_true]
  linear_combination (d-1)*unit_sq hp

theorem normalized_det {d : ℝ} (hd : 0<d) {p : Period} (hp : 0<magnitude p) :
    (normalized (raw d p)).det=1 := by
  rw [normalized,Matrix.det_smul,raw_det d hp,Fintype.card_fin]
  rw [←Real.rpow_mul_natCast hd.le,show (-(1/3):ℝ)*(3:ℕ) = -1 from by norm_num,Real.rpow_neg_one,inv_mul_cancel₀ hd.ne']

theorem source_entry (d : ℝ) {p : Period} (hp : 0<magnitude p) (i j : Fin 3) :
    tracefree (normalized (raw d p)) i j =
      d^(-(1/3):ℝ)*(d-1)*(unitCoord p i*unitCoord p j-(if i=j then 1/3 else 0)) := by
  simp only [tracefree,normalized,raw_det d hp,Matrix.trace_smul,raw_trace d hp,
    Matrix.smul_apply,smul_eq_mul,raw]
  by_cases he : i=j <;> simp only [he,if_true,if_false] <;> ring

def fromCap (M : Marking) (b : Tip) (s : Bool) (x : C2) (A : C2 ≃L[ℝ] C2) : TripleMatrix :=
  fun i j => 4*mixedPf (fun e => M.field e (.cap b s) x) i j (A ∘ oriented)

theorem on_marked_cap (M : Marking) {p : Period} (hh : 0<horizontal p) (hM : M.rotation=PeriodFrame.lift p)
    (b : Tip) (s : Bool) (x : C2) :
    ∃ A : C2 ≃L[ℝ] C2, let Q := fromCap M b s x A
      Q=raw (capD M.scale.a M.scale.S x) p ∧ (normalized Q).det=1 ∧
      ∀ i j, tracefree (normalized Q) i j= (capD M.scale.a M.scale.S x)^(-(1/3):ℝ)*
        (capD M.scale.a M.scale.S x-1)*(unitCoord p i*unitCoord p j-(if i=j then 1/3 else 0)) := by
  have hp : 0<magnitude p := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  obtain ⟨A,h⟩ := M.wedge_matrix hh hM b s x
  have he : fromCap M b s x A=raw (capD M.scale.a M.scale.S x) p := funext fun i => funext fun j => h i j
  exact ⟨A,he,he.symm ▸ normalized_det (capD_pos M.scale.hS cutoffDerivativeBound_spec.1
    cutoffDerivativeBound_spec.2 M.scale.small x) hp,he.symm ▸ source_entry _ hp⟩

/-- The squared Hilbert-Schmidt norm of the directional trace-free matrix is
2/3. Consequently no period direction hides a nonzero radial defect. -/
theorem angular_norm_sq {p : Period} (hp : 0<magnitude p) :
    (∑ i : Fin 3, ∑ j : Fin 3, (unitCoord p i*unitCoord p j-(if i=j then (1/3:ℝ) else 0))^2)=2/3 := by
  have h := unit_sq hp
  simp only [Fin.sum_univ_three]
  simp (config := {decide:=true})
  linear_combination ((unitCoord p 0)^2+(unitCoord p 1)^2+(unitCoord p 2)^2+1/3)*h

theorem genuine_cap_defect (M : Marking) {p : Period} (hh : 0<horizontal p)
    (hM : M.rotation=PeriodFrame.lift p) (b : Tip) :
    ∃ (x : affineDomain) (A : C2 ≃L[ℝ] C2), tracefree (normalized (fromCap M b false x A)) ≠ 0 := by
  have hp : 0<magnitude p := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  obtain ⟨_,x,_,hd⟩ := M.scale.density_nonconstant_on_cap b
  rw [M.scale.relativeDensity_cap] at hd
  obtain ⟨A,_,_,H⟩ := on_marked_cap M hh hM b false x
  refine ⟨x,A,?_⟩
  intro hz
  have hpos := capD_pos M.scale.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 M.scale.small x.val
  have hc := mul_ne_zero (Real.rpow_pos_of_pos hpos (-(1/3):ℝ)).ne' (sub_ne_zero.mpr hd.ne)
  have he (i j : Fin 3) : unitCoord p i*unitCoord p j-(if i=j then (1/3:ℝ) else 0)=0 := by
    have hv := H i j
    rw [hz] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left hc
  have hh' := angular_norm_sq hp
  simp only [he,zero_pow (by decide : 2≠0),Finset.sum_const_zero] at hh'
  norm_num at hh'

end Ricci5.Kummer.Forms.Gram
