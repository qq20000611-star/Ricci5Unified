import Ricci5.KummerNegativeComplement

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual three-plane, in the standard orientation even at the bolts. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open private reference_linear from Ricci5.KummerMarkedWedge
open private pf_transform from Ricci5.KummerGlobalMongeDensity

def tripleMap (B : Fin 3 → Two) : Period →ₗ[ℝ] Two where
  toFun v := v 0 • B 0 + v 1 • B 1 + v 2 • B 2
  map_add' v w := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' c v := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_add]

def markedPlane (M : IndependentMarking) (i : ChartIndex) (x : C2) : Period →ₗ[ℝ] Two :=
  tripleMap (fun k => M.markedTest (component k) i x)

theorem plane_value (M : IndependentMarking) (i : ChartIndex) (x : C2) (v : Period) :
    M.markedPlane i x v = M.markedTest (imaginary (v 0) (v 1) (v 2)) i x := by
  let e := imaginary (v 0) (v 1) (v 2)
  let N := M.tip (index i)
  have lin (j : ChartIndex) (u w : C2) :
      N.field e j x u w = v 0 * N.field (component 0) j x u w +
        v 1 * N.field (component 1) j x u w + v 2 * N.field (component 2) j x u w := by
    cases j with
    | window t => simpa only [e,imaginary,Marking.field,star_one,one_mul,mul_one] using
        reference_linear N.scale (.window t) 1 e rfl x u w
    | cap b s =>
      obtain ⟨t,z,A,_,h⟩ := N.cap_transport b s x
      simp only [h]
      exact reference_linear N.scale (.cap b t) N.rotation e rfl z _ _
  have loc (q) : LocallyExact (M.field q i) x := N.field_exact q i x
  ext p
  have hp : p = ![p 0,p 1] := by funext k; fin_cases k <;> rfl
  rw [hp]
  change (v 0 • M.markedTest (component 0) i x + v 1 • M.markedTest (component 1) i x +
    v 2 • M.markedTest (component 2) i x) ![p 0,p 1] = _
  simp only [markedTest,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,bundled_apply (loc _)]
  exact (lin i _ _).symm

theorem positive_oriented (N : Marking) (i : ChartIndex) (x : C2) {e : ℍ}
    (he : e.re = 0) (hn : e ≠ 0) : 0 < formPf (bundled (N.field e i) x) := by
  have h (j : ChartIndex) (u w : C2) :
      bundled (N.field e j) x ![u,w] = N.field e j x u w := bundled_apply (N.field_exact e j x) u w
  cases i with
  | window t =>
    have eq : formPf (bundled (N.field e (.window t)) x) =
        pf (fun u w => dOne (referenceOne N.scale (.window t) e) x ![u,w]) oriented := by
      simp only [formPf,pf,h]
      rfl
    rw [eq,window_pf]
    have hp : 0 < Quaternion.normSq e :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hn).symm
    simpa only [Quaternion.normSq_def',he,zero_pow (by decide : 2≠0),zero_add] using hp
  | cap b s =>
    obtain ⟨t,y,A,det,_,eq⟩ := N.cap_transport_volume b s x
    have unit : N.rotation ≠ 0 := by intro hh; simpa [hh] using N.unit
    have ne := mul_ne_zero (mul_ne_zero (star_ne_zero.mpr unit) hn) unit
    have hp := cap_pf_pos N.scale b t (pure_conjugate N.rotation he) ne y
    let B := dOne (referenceOne N.scale (.cap b t) (star N.rotation * e * N.rotation)) y
    have tr (u w : C2) : bundled (N.field e (.cap b s)) x ![u,w] =
        B ![A.toContinuousLinearMap u,A.toContinuousLinearMap w] := (h _ u w).trans (eq e u w)
    rw [pf_transform tr,det,one_mul]
    exact hp

theorem markedPlane_positive (M : IndependentMarking) (i : ChartIndex) (x : C2)
    (v : Period) (hv : v ≠ 0) : 0 < formPf (M.markedPlane i x v) := by
  rw [M.plane_value]
  apply positive_oriented (M.tip (index i)) i x rfl
  intro h
  apply hv
  funext k
  fin_cases k
  · exact congrArg (fun q : ℍ => q.imI) h
  · exact congrArg (fun q : ℍ => q.imJ) h
  · exact congrArg (fun q : ℍ => q.imK) h

theorem cross_linear (B : Two) (U : Fin 3 → Two) (v : Period) :
    formPfCross B (tripleMap U v) = v 0 * formPfCross B (U 0) +
      v 1 * formPfCross B (U 1) + v 2 * formPfCross B (U 2) := by
  change formPfCross B (v 0 • U 0 + v 1 • U 1 + v 2 • U 2) = _
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
