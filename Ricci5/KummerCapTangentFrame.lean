import Ricci5.EguchiHansonAngularPair

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A real smooth complex two-component frame on the Kummer cap. The fibre
one-form and the oriented horizontal form transform by opposite phases.
Explicit matrices on the two affine charts remove both transitions. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer.CapFrame
open CanonicalForm CapMetric

def phaseFactor (s : ℂ) : ℂ := s^2/(Complex.normSq s:ℂ)

private theorem phase_star {s : ℂ} (hs : s≠0) : phaseFactor s=s/star s := by
  have h : star s≠0 := by simpa using hs
  simp only [phaseFactor,Complex.normSq_eq_conj_mul_self]
  change s^2/(star s*s)=_
  field_simp [hs,h]

def diagonal (d : ℂ) (v : C2) : C2 := (d*v.1,d⁻¹*v.2)

def raw (south : Bool) (p v : C2) : C2 :=
  (vertical p v,(if south then v.1 else -v.1)/(CapMetric.weight p.1:ℂ))

theorem raw_change (south : Bool) {p : C2} (h : p.1≠0) (v : C2) :
    raw (!south) (affineChange p) (fderiv ℂ affineChange p v)=diagonal (phaseFactor p.1) (raw south p v) := by
  have hw : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (CapMetric.weight_pos p.1).ne'
  have hn : (Complex.normSq p.1:ℂ)≠0 := by exact_mod_cast (Complex.normSq_pos.mpr h).ne'
  apply Prod.ext
  · exact vertical_change h v
  · simp only [raw,change_derivative h,affineChange,weight_inv h,Complex.ofReal_div,diagonal,phaseFactor]
    cases south <;> dsimp <;> field_simp [h,hn,hw] <;> ring

def applyGauge (south : Bool) (s : ℂ) (v : C2) : C2 :=
  let W := (CapMetric.weight s:ℂ)
  if south then ((v.1-(star s)^2*v.2)/W,(s^2*v.1+v.2)/W)
  else ((s^2*v.1-v.2)/W,(v.1+(star s)^2*v.2)/W)

theorem gauge_change (south : Bool) {s : ℂ} (hs : s≠0) (v : C2) :
    applyGauge (!south) s⁻¹ (diagonal (phaseFactor s) v)=applyGauge south s v := by
  have hb : star s≠0 := by simpa using hs
  have hw : (CapMetric.weight s:ℂ)≠0 := by exact_mod_cast (CapMetric.weight_pos s).ne'
  have hn : (Complex.normSq s:ℂ)=star s*s := by rw [Complex.normSq_eq_conj_mul_self]; rfl
  cases south <;> apply Prod.ext <;>
    simp only [applyGauge,diagonal,phase_star hs,weight_inv hs,Complex.ofReal_div,hn,star_inv₀] <;>
    dsimp <;> field_simp [hs,hb,hw] <;> ring

def components (south : Bool) (p v : C2) := applyGauge south p.1 (raw south p v)

theorem components_change (south : Bool) {p : C2} (h : p.1≠0) (v : C2) :
    components (!south) (affineChange p) (fderiv ℂ affineChange p v)=components south p v := by
  rw [components,raw_change south h]
  exact gauge_change south h (raw south p v)

def gaugeDet (s : ℂ) : ℂ := 1+(Complex.normSq s:ℂ)^2

theorem gaugeDet_pos (s : ℂ) : gaugeDet s≠0 := by
  have h : (0:ℝ)<1+(Complex.normSq s)^2 := by positivity
  unfold gaugeDet
  exact_mod_cast h.ne'

private theorem gaugeDet_factor (s : ℂ) : gaugeDet s=1+s^2*(star s)^2 := by
  simp only [gaugeDet,Complex.normSq_eq_conj_mul_self]
  change 1+(star s*s)^2=_
  ring

def unGauge (south : Bool) (s : ℂ) (v : C2) : C2 :=
  let c := (CapMetric.weight s:ℂ)/gaugeDet s
  if south then (c*(v.1+(star s)^2*v.2),c*(-s^2*v.1+v.2))
  else (c*((star s)^2*v.1+v.2),c*(-v.1+s^2*v.2))

theorem gauge_inverse (south : Bool) (s : ℂ) (v : C2) :
    unGauge south s (applyGauge south s v)=v ∧ applyGauge south s (unGauge south s v)=v := by
  have hw : (CapMetric.weight s:ℂ)≠0 := by exact_mod_cast (CapMetric.weight_pos s).ne'
  have hd := gaugeDet_pos s
  cases south <;> constructor <;> apply Prod.ext <;>
    simp only [applyGauge,unGauge,Bool.false_eq_true,ite_false,ite_true] <;>
    field_simp [hw,hd] <;> rw [gaugeDet_factor] <;> ring

def unRaw (south : Bool) (p v : C2) : C2 :=
  let x := if south then (CapMetric.weight p.1:ℂ)*v.2 else -(CapMetric.weight p.1:ℂ)*v.2
  (x,(v.1-coefficient p*x)/(CapMetric.weight p.1:ℂ))

theorem raw_inverse (south : Bool) (p v : C2) :
    unRaw south p (raw south p v)=v ∧ raw south p (unRaw south p v)=v := by
  have hw : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (CapMetric.weight_pos p.1).ne'
  cases south <;> constructor <;> apply Prod.ext <;>
    simp only [unRaw,raw,vertical,Bool.false_eq_true,ite_false,ite_true] <;> field_simp [hw] <;> ring

def chartEquiv (south : Bool) (p : C2) : C2 ≃ C2 where
  toFun := components south p
  invFun v := unRaw south p (unGauge south p.1 v)
  left_inv v := by
    change unRaw south p (unGauge south p.1 (applyGauge south p.1 (raw south p v)))=v
    rw [(gauge_inverse ..).1,(raw_inverse ..).1]
  right_inv v := by
    change applyGauge south p.1 (raw south p (unRaw south p (unGauge south p.1 v)))=v
    rw [(raw_inverse ..).2,(gauge_inverse ..).2]

end Ricci5.Kummer.CapFrame
