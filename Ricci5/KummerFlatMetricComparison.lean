import Ricci5.KummerCapCoframe
import Ricci5.KummerHolomorphicCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The Hermitian cap tensor agrees with the radial tensor on the flat cover.
All pullbacks here use Fréchet derivatives, including the differential of
squaring the normal coordinate. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer.CapMetric
open CanonicalForm

def flatNorm (u : C2) : ℝ := Complex.normSq u.1+Complex.normSq u.2
def radialLinear (u v : C2) : ℂ := star u.1*v.1+star u.2*v.2
def flatEnergy (Q D : ℝ) (u v : C2) : ℝ :=
  Q/(flatNorm u)^2*Complex.normSq (area u v)+D/Q*Complex.normSq (radialLinear u v)

private theorem norm_cast (z : ℂ) : (Complex.normSq z : ℂ)=star z*z := Complex.normSq_eq_conj_mul_self

theorem flat_lagrange_identity (u v : C2) :
    Complex.normSq (area u v)+Complex.normSq (radialLinear u v)=flatNorm u*flatNorm v := by
  apply Complex.ofReal_injective
  simp only [flatNorm,area,radialLinear,Complex.ofReal_add,Complex.ofReal_mul,norm_cast,star_mul,star_add,star_sub,star_star]
  ring

theorem flatEnergy_euclidean {u : C2} (hu : 0<flatNorm u) (v : C2) :
    flatEnergy (flatNorm u) 1 u v=flatNorm v := by
  unfold flatEnergy
  calc
    _ = (Complex.normSq (area u v)+Complex.normSq (radialLinear u v))/flatNorm u := by field_simp [hu.ne']
    _ = _ := by rw [flat_lagrange_identity]; field_simp

def coverFlat (side : Bool) : C2 → C2 := if side then southFlat else northFlat

theorem coverFlat_analytic (s : Bool) : ContDiff ℂ ⊤ (coverFlat s) := by
  cases s
  · exact contDiff_snd.prodMk (contDiff_fst.mul contDiff_snd)
  · exact (contDiff_fst.mul contDiff_snd).prodMk contDiff_snd

theorem flatNorm_cover (s : Bool) (p : C2) : flatNorm (coverFlat s p) = Complex.normSq p.2*weight p.1 := by
  cases s <;> simp [coverFlat,northFlat,southFlat,flatNorm,weight,Complex.normSq_mul] <;> ring

theorem radiusSq_cover (s : Bool) (p : C2) : radiusSq (squareCover p)=flatNorm (coverFlat s p) := by
  rw [flatNorm_cover]; simp [radiusSq,squareCover,Complex.normSq_eq_norm_sq]

def coverVertical (p v : C2) : ℂ := (weight p.1 : ℂ)*v.2+p.2*star p.1*v.1

theorem vertical_on_cover (p v : C2) : vertical (squareCover p) (fderiv ℂ squareCover p v)=2*p.2*coverVertical p v := by
  rw [squareCover_derivative]
  dsimp [vertical,squareCover,coefficient,coverVertical]
  ring

theorem radial_on_cover (s : Bool) (p v : C2) :
    radialLinear (coverFlat s p) (fderiv ℂ (coverFlat s) p v)=star p.2*coverVertical p v := by
  cases s
  · change radialLinear (northFlat p) (fderiv ℂ northFlat p v)=_
    rw [northFlat_derivative]; simp only [radialLinear,northFlat,coverVertical,complex_weight,star_mul]; ring
  · change radialLinear (southFlat p) (fderiv ℂ southFlat p v)=_
    rw [southFlat_derivative]; simp only [radialLinear,southFlat,coverVertical,complex_weight,star_mul]; ring

theorem area_on_cover (s : Bool) (p v : C2) :
    area (coverFlat s p) (fderiv ℂ (coverFlat s) p v)=(if s then -(p.2^2) else p.2^2)*v.1 := by
  cases s
  · change area (northFlat p) (fderiv ℂ northFlat p v)=_
    rw [northFlat_derivative]; dsimp [area,northFlat]; ring
  · change area (southFlat p) (fderiv ℂ southFlat p v)=_
    rw [southFlat_derivative]; dsimp [area,southFlat]; ring

theorem energy_on_cover (s : Bool) {Q : ℝ} (hQ : Q≠0) (D : ℝ) {p : C2} (hp : p.2≠0) (v : C2) :
    flatEnergy Q D (coverFlat s p) (fderiv ℂ (coverFlat s) p v) =
      energy Q D (squareCover p) (fderiv ℂ squareCover p v) := by
  rw [flatEnergy,energy,flatNorm_cover,area_on_cover,radial_on_cover,vertical_on_cover,squareCover_derivative]
  have hs : Complex.normSq (if s then -(p.2^2) else p.2^2)=Complex.normSq p.2^2 := by
    cases s <;> simp [map_pow]
  change _=Q/(weight p.1)^2*Complex.normSq v.1+D/(4*Q)*Complex.normSq (2*p.2*coverVertical p v)
  simp only [Complex.normSq_mul,hs,show Complex.normSq (star p.2)=Complex.normSq p.2 from Complex.normSq_conj _,
    show Complex.normSq 2=4 by norm_num [Complex.normSq_apply]]
  field_simp [hQ,(weight_pos p.1).ne',(Complex.normSq_pos.mpr hp).ne']

theorem area_form_on_cover (s : Bool) (p v w : C2) :
    area (fderiv ℂ (coverFlat s) p v) (fderiv ℂ (coverFlat s) p w)=
      chartForm s (fderiv ℂ squareCover p v) (fderiv ℂ squareCover p w) := by
  cases s
  · exact flat_form_north p v w
  · exact flat_form_south p v w

end Ricci5.Kummer.CapMetric
