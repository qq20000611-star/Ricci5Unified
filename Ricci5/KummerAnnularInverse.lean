import Ricci5.KummerAnnularProfiles
import Ricci5.KummerHodgeAffineSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact inverse of the radial Hermitian metric on the punctured flat
cover. The radial and transverse directions have squared Euclidean length
b. The metric, the half inverse, and the physical Kummer chart use the same
normalization. -/
noncomputable section
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric HodgeAffine Wirtinger Radial

def transverse (z : C2) : C2 := (-star z.2,star z.1)
def basis (z : C2) (i : Fin 2) : C2 := if i=0 then transverse z else z
def weights (Q D b : ℝ) (i : Fin 2) := if i=0 then 1/(2*Q) else Q/(2*D*b^2)
def halfInverse (Q D : ℝ) (z : C2) := gram (weights Q D (flatNorm z)) (basis z)

theorem perp_values (z : C2) : area z (transverse z)=(flatNorm z:ℂ) ∧
    radialLinear z (transverse z)=0 ∧ area z z=0 ∧ radialLinear z z=(flatNorm z:ℂ) := by
  simp only [transverse,area,radialLinear,flatNorm,Complex.ofReal_add,Complex.normSq_eq_conj_mul_self]
  change _=(star z.1*z.1+star z.2*z.2) ∧ _=0 ∧ _=0 ∧ _=(star z.1*z.1+star z.2*z.2)
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem split_tangent (z v : C2) :
    area z v • transverse z+radialLinear z v • z=(flatNorm z:ℂ) • v := by
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,transverse,area,radialLinear,flatNorm,Complex.ofReal_add,Complex.normSq_eq_conj_mul_self]
  all_goals change _=(star z.1*z.1+star z.2*z.2)*_; ring

def pairing (Q D : ℝ) (z u v : C2) : ℂ :=
  (Q/(flatNorm z)^2:ℝ)*star (area z u)*area z v+
    (D/Q:ℝ)*star (radialLinear z u)*radialLinear z v

theorem pairing_diagonal (Q D : ℝ) (z v : C2) : pairing Q D z v v=(flatEnergy Q D z v:ℂ) := by
  simp only [pairing,flatEnergy,Complex.ofReal_add,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
  change _=(_*(star (area z v)*area z v)+_*(star (radialLinear z v)*radialLinear z v))
  ring

def sharp (Q D : ℝ) (z w : C2) : C2 :=
  (((1/Q:ℝ):ℂ)*star (covPair w (transverse z))) • transverse z+
    (((Q/(D*(flatNorm z)^2):ℝ):ℂ)*star (covPair w z)) • z

private theorem scale_pair (w z v : C2) (c e : ℂ) :
    covPair w (c • z+e • v)=c*covPair w z+e*covPair w v := by
  simp [covPair,smul_eq_mul]; ring

private theorem area_comb (z u v : C2) (c e : ℂ) :
    area z (c • u+e • v)=c*area z u+e*area z v := by
  simp [area,smul_eq_mul]; ring

private theorem radial_comb (z u v : C2) (c e : ℂ) :
    radialLinear z (c • u+e • v)=c*radialLinear z u+e*radialLinear z v := by
  simp [radialLinear,smul_eq_mul]; ring

theorem metric_dual {Q D : ℝ} (hQ : Q≠0) (hD : D≠0) {z : C2} (hb : flatNorm z≠0) (w v : C2) :
    pairing Q D z (sharp Q D z w) v=covPair w v := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := perp_values z
  have he := congrArg (covPair w) (split_tangent z v)
  rw [scale_pair] at he
  have hs : covPair w ((flatNorm z:ℂ) • v)=(flatNorm z:ℂ)*covPair w v := by
    simp [covPair]; ring
  rw [hs] at he
  have b0 := Complex.ofReal_ne_zero.mpr hb
  have q0 := Complex.ofReal_ne_zero.mpr hQ
  have d0 := Complex.ofReal_ne_zero.mpr hD
  have conjr (x : ℝ) : star (x:ℂ)=(x:ℂ) := Complex.conj_ofReal x
  calc
    _ = (area z v*covPair w (transverse z)+radialLinear z v*covPair w z)/(flatNorm z:ℂ) := by
      simp only [pairing,sharp,area_comb,radial_comb,h₁,h₂,h₃,h₄,mul_zero,zero_add,add_zero,
        star_mul',star_star,conjr]
      push_cast
      field_simp [b0,q0,d0]
    _ = _ := (div_eq_iff b0).mpr (he.trans (mul_comm _ _))

private theorem component_smul (c : ℝ) (v : C2) (i : Fin 2) :
    component (c • v) i=(c:ℂ)*component v i := by
  fin_cases i <;> simp [component,Complex.real_smul]

theorem sharp_matrix (Q D : ℝ) (z w : C2) (i : Fin 2) :
    component (sharp Q D z w) i=2*∑ j, halfInverse Q D z i j*star (component w j) := by
  fin_cases i <;> simp [sharp,halfInverse,gram,weights,basis,Fin.sum_univ_two,component,
    covPair,star_add,star_mul',Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow] <;> ring

theorem frame_flat (z : C2) (i j : Fin 2) :
    component (transverse z) i*star (component (transverse z) j)+component z i*star (component z j)=
      if i=j then (flatNorm z:ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [component,transverse,flatNorm,Complex.normSq_eq_conj_mul_self] <;> ring

theorem inverse_flat {z : C2} (hb : 0<flatNorm z) (i j : Fin 2) :
    halfInverse (flatNorm z) 1 z i j=if i=j then (1:ℂ)/2 else 0 := by
  have b0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have base : weights (flatNorm z) 1 (flatNorm z) 1=1/(2*flatNorm z) := by
    simp [weights]; field_simp
  rw [halfInverse,gram,Fin.sum_univ_two,base]
  change _*component (transverse z) i*star (component (transverse z) j)+
    ((1/(2*flatNorm z):ℝ):ℂ)*component z i*star (component z j)=_
  rw [show ((weights (flatNorm z) 1 (flatNorm z) 0:ℝ):ℂ)=((1/(2*flatNorm z):ℝ):ℂ) from rfl]
  simp only [mul_assoc,←mul_add,frame_flat]
  split <;> push_cast <;> field_simp [b0]
  simp

theorem flatNorm_scale (r : ℝ) (z : C2) : flatNorm (r • z)=r^2*flatNorm z := by
  simp [flatNorm,Complex.real_smul,Complex.normSq_ofReal]; ring

private theorem basis_scale (r : ℝ) (z : C2) (l : Fin 2) : basis (r • z) l=r • basis z l := by
  fin_cases l <;> simp [basis,transverse,Complex.real_smul,star_mul']

def physicalInverse (a S : ℝ) (z : C2) :=
  halfInverse (momentum a S (flatNorm z)) (density a S (flatNorm z)) z

theorem inverse_scale {r S : ℝ} (hr : 0<r) (hS : 0<S) (a : ℝ) (z : C2) :
    physicalInverse a S (r • z)=halfInverse (momentumN ((a/r)^4) (r^2/S) (flatNorm z))
      (densityN ((a/r)^4) (r^2/S) (flatNorm z)) z := by
  let q:=momentumN ((a/r)^4) (r^2/S) (flatNorm z)
  let d:=densityN ((a/r)^4) (r^2/S) (flatNorm z)
  obtain ⟨hq,hd⟩ := rescale hr hS a (flatNorm z)
  have hw (l : Fin 2) : weights (r^2*q) d (r^2*flatNorm z) l*r*r=weights q d (flatNorm z) l := by
    fin_cases l <;> simp [weights,div_eq_mul_inv,mul_pow,mul_inv_rev] <;> field_simp [hr.ne']
  funext i j
  simp only [physicalInverse,halfInverse,flatNorm_scale,hq,hd,gram,basis_scale,component_smul,star_mul']
  apply Finset.sum_congr rfl
  intro l _
  change _=((weights q d (flatNorm z) l:ℝ):ℂ)*_*_
  rw [←hw l,Complex.ofReal_mul,Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]
  ring

end Ricci5.Kummer.Annular
