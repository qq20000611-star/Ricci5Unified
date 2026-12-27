import Ricci5.EguchiHansonLinkRigidity
import Ricci5.EguchiHansonPeriodForm

/-! The duality summand containing the period form. Its oriented basis
in this coframe is e⁰¹+e²³, e⁰²+e³¹, e⁰³+e¹². The sign is fixed by
the existing period form, independently of orientation terminology. -/
noncomputable section
open Set
namespace Ricci5.EguchiHanson.Link

abbrev Vec := Fin 3 → ℝ

def Rows (A B C D c : ℝ) (u b : Vec) : Prop :=
  ∃ X Y Z : ℝ, u 0=A*B*X ∧ u 1=A*C*Y+c*u 2 ∧ u 2=A*D*Z ∧
    b 0=C*D*X ∧ b 1=D*B*Y ∧ b 2=B*C*Z-c*b 1

variable {A B C D c : ℝ} {u b v d : Vec}

theorem Rows.lin (h : Rows A B C D c u b) (k : Rows A B C D c v d) (m : ℝ) :
    Rows A B C D c (fun i => u i-m*v i) (fun i => b i-m*d i) := by
  obtain ⟨X,Y,Z,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨L,M,N,k₁,k₂,k₃,k₄,k₅,k₆⟩ := k
  refine ⟨X-m*L,Y-m*M,Z-m*N,?_⟩
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,k₁,k₂,k₃,k₄,k₅,k₆]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem Rows.positive (h : Rows A B C D c u b) (ha : 0<A) (hb : 0<B)
    (hc : 0<C) (hd : 0<D) :
    0≤u 0*b 0+u 1*b 1+u 2*b 2 ∧
      (u 0*b 0+u 1*b 1+u 2*b 2=0 → ∀ i, u i=0 ∧ b i=0) := by
  obtain ⟨X,Y,Z,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have e : u 0*b 0+u 1*b 1+u 2*b 2=A*B*C*D*(X^2+Y^2+Z^2) := by
    rw [h₁,h₂,h₃,h₄,h₆,h₅]
    ring
  rw [e]
  refine ⟨by positivity,fun he i => ?_⟩
  have hz := (mul_eq_zero.mp he).resolve_left (by positivity)
  have ex : X=0 := by nlinarith
  have ey : Y=0 := by nlinarith
  have ez : Z=0 := by nlinarith
  fin_cases i <;> simp [h₁,h₂,h₃,h₄,h₅,h₆,ex,ey,ez]

def radial (a s : ℝ) := a/(1-s^2)^2
def speed (a s : ℝ) := 4*a*s/(1-s^2)^3

theorem radial_deriv (a : ℝ) {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    HasDerivAt (radial a) (speed a s) s := by
  have hz : 0<1-s^2 := by nlinarith [hs.1,hs.2]
  have h := (((hasDerivAt_id' s).pow 2).const_sub 1).pow 2
  convert! (hasDerivAt_const s a).div h (pow_ne_zero 2 hz.ne') using 1
  all_goals try rfl
  unfold speed
  norm_num
  field_simp
  <;> ring

theorem radial_gt {a s : ℝ} (ha : 0<a) (hs : s∈Ioo (0:ℝ) 1) : a<radial a s := by
  have hz : 0<1-s^2 := by nlinarith [hs.1,hs.2]
  have lt : 1-s^2<1 := by nlinarith [hs.1]
  rw [radial,lt_div_iff₀ (by positivity)]
  exact mul_lt_of_lt_one_right ha (by nlinarith)

/-- The first weight includes the radial change of variable. -/
def Duality (a : ℝ) (u b : Family) : Prop :=
  ∀ x∈inside,
    let w := weights a ![radial a x.1,x.2.1,x.2.2.1,x.2.2.2]
    Rows (speed a x.1*Real.sqrt (w 0)) (Real.sqrt (w 1)) (Real.sqrt (w 2)) (Real.sqrt (w 3))
      (Real.cos x.2.1) (fun i => u x.1 i x.2) (fun i => b x.1 i x.2)

theorem Duality.definite {a : ℝ} {u b : Family} (h : Duality a u b) (ha : 0<a) : Definite u b := by
  intro x m
  have hs : x.1∈Ioo (0:ℝ) 1 := m.1
  have sp : 0<x.1 := hs.1
  have dz : 0<1-x.1^2 := by nlinarith [hs.2]
  have r := radial_gt ha hs
  have rp := ha.trans r
  have f := profile_pos ha r
  have t := Real.sin_pos_of_mem_Ioo m.2.1
  apply (h x m).positive <;> simp [weights,angular,speed] <;> positivity

end Ricci5.EguchiHanson.Link
