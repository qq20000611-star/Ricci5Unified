import Ricci5.KummerB3TimeMotion

/-! # Exact elimination of the projected D_t w_H and D_z² w_H -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

open Set Filter Topology MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]


structure Test where
  Z : Mat
  Dz : Mat
  Dt : Mat
  Dzz : Mat

namespace Test
variable (Z : Test) (m : Slice)

def J := dualize m.b Z.Z
def Jt := raisedD m.b m.T Z.Z Z.Dt
def Jz := raisedD m.b m.S Z.Z Z.Dz
def Jzz := raisedDD m.b m.S (m.dS 0) Z.Z Z.Dz Z.Dzz
def eval (v : Mat) := contract v (Z.J m)

end Test

def phaseError (u : Point) (Z : Test) :=
  -contract (vertical u.w.h) (Z.Jt u.m) +
   u.m.c*(2*contract (vertical (u.w.d 0)) (Z.Jz u.m) +
     contract (vertical u.w.h) (Z.Jzz u.m)) +
   u.a.d₀*contract (vertical u.w.h) (Z.Jz u.m)

def forcingDensity (u : Point) (Z : Test) :=
  Z.eval u.m (Matrix.of u.error) + phaseError u Z

/-- Match the transported jets to fixed-chart components at the centre.
Only the first material time jet needs to be matched. -/
structure Matches (u : Point) (Z : Test) (z t : Curve) : Prop where
  zb : z.b 0 = u.m.b
  zS : z.S 0 = u.m.S
  zR : z.R 0 = u.m.dS 0
  zZ : z.Z 0 = Z.Z
  zV : z.V 0 = Z.Dz
  zW : z.W 0 = Z.Dzz
  zh : z.h 0 = vertical u.w.h
  zk : z.k 0 = vertical (u.w.d 0)
  zl : z.l 0 = vertical u.w.zz
  tb : t.b 0 = u.m.b
  tS : t.S 0 = u.m.T
  tZ : t.Z 0 = Z.Z
  tV : t.V 0 = Z.Dt
  th : t.h 0 = vertical u.w.h
  tk : t.k 0 = u.w.dt

theorem contract_add (v w H : Mat) : contract (v+w) H = contract v H+contract w H := by
  simp only [contract,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
theorem contract_sub (v w H : Mat) : contract (v-w) H = contract v H-contract w H := by
  simp only [contract,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
theorem contract_smul (c : ℝ) (v H : Mat) : contract (c • v) H = c*contract v H := by
  simp only [contract,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem heat_eq (m : Slice) (a : Gauge) (v : Field) :
    Matrix.of (heat m a v) = v.dt - m.c • vertical v.zz - a.d₀ • vertical (v.d 0) := rfl

theorem Matches.eliminate {u : Point} {Z : Test} {z t : Curve}
    (h : Matches u Z z t) (hz : z.density 0 = 1) (ht : t.density 0 = 1) :
    Z.eval u.m (Matrix.of (heat u.m u.a u.w)) =
      phaseError u Z + (t.φ' 0-u.m.c*z.φ'' 0-u.a.d₀*z.φ' 0) := by
  rw [heat_eq,Test.eval,contract_sub,contract_sub,contract_smul,contract_smul]
  simp only [Curve.φ',Curve.φ'',Curve.J,Curve.J',Curve.J'',Test.J,phaseError,
    Test.Jt,Test.Jz,Test.Jzz,h.zb,h.zS,h.zR,h.zZ,h.zV,h.zW,h.zh,h.zk,h.zl,h.tb,h.tS,
    h.tZ,h.tV,h.th,h.tk,hz,ht]
  ring

theorem Matches.split {u : Point} {Z : Test} {z t : Curve}
    (h : Matches u Z z t) (hz : z.density 0 = 1) (ht : t.density 0 = 1) :
    Z.eval u.m (Matrix.of u.residual) = Z.eval u.m (Matrix.of u.baseline) +
      Z.eval u.m (Matrix.of u.pure) + forcingDensity u Z +
      (t.φ' 0-u.m.c*z.φ'' 0-u.a.d₀*z.φ' 0) := by
  have e : Matrix.of u.residual = Matrix.of u.baseline + Matrix.of u.pure +
      Matrix.of u.error + Matrix.of (heat u.m u.a u.w) := by
    ext i j; exact u.horizontal_residual i j
  have add (a b : Mat) : Z.eval u.m (a+b) = Z.eval u.m a+Z.eval u.m b := contract_add _ _ _
  rw [e,add,add,add,h.eliminate hz ht,forcingDensity]
  ring

structure Phase (μ : Measure X) (u : X → Point) (Z : X → Test) where
  z : X → Curve
  t : X → Curve
  axial : Motion μ z
  time : TimeMotion μ t
  jets : ∀ x, Matches (u x) (Z x) (z x) (t x)

namespace Phase
variable {u : X → Point} {Z : X → Test} (m : Phase μ u Z)

def canceled (c d : ℝ) (x : X) := (m.t x).φ' 0-c*(m.z x).φ'' 0-d*(m.z x).φ' 0

theorem cancel (c d : ℝ) : Integrable (m.canceled c d) μ ∧
    (∫ x, m.canceled c d x ∂μ) = 0 := by
  obtain ⟨ht,ht'⟩ := m.time.first_zero
  obtain ⟨hz,hz'⟩ := m.axial.first_zero m.axial.origin
  obtain ⟨h₂,h₂'⟩ := m.axial.second_zero
  refine ⟨(ht.sub' (h₂.const_mul c)).sub (hz.const_mul d),?_⟩
  unfold canceled
  rw [integral_sub (ht.sub' (h₂.const_mul c)) (hz.const_mul d),integral_sub ht
    (h₂.const_mul c),integral_const_mul,integral_const_mul,ht',hz',h₂']
  ring

include m in
theorem projection {c d : ℝ} (hc : ∀ x, (u x).m.c = c) (hd : ∀ x, (u x).a.d₀ = d)
    (hr : Integrable (fun x => (Z x).eval (u x).m (.of (u x).residual)) μ)
    (hb : Integrable (fun x => (Z x).eval (u x).m (.of (u x).baseline)) μ)
    (hp : Integrable (fun x => (Z x).eval (u x).m (.of (u x).pure)) μ)
    (zero : (∫ x, (Z x).eval (u x).m (.of (u x).pure) ∂μ) = 0) :
    (∫ x, (Z x).eval (u x).m (.of (u x).residual) ∂μ) =
      (∫ x, (Z x).eval (u x).m (.of (u x).baseline) ∂μ) +
      ∫ x, forcingDensity (u x) (Z x) ∂μ := by
  obtain ⟨a,k⟩ := m.cancel c d
  have e (x) : forcingDensity (u x) (Z x) =
      (Z x).eval (u x).m (.of (u x).residual) -
      (Z x).eval (u x).m (.of (u x).baseline) -
      (Z x).eval (u x).m (.of (u x).pure) - m.canceled c d x := by
    rw [(m.jets x).split (m.axial.ratio x) (m.time.ratio x),hc x,hd x,canceled]
    ring
  simp_rw [e]
  rw [integral_sub ((hr.sub' hb).sub' hp) a,integral_sub (hr.sub' hb) hp,integral_sub hr hb,zero,k]
  ring

end Phase
end Ricci5.Kummer.Projection.Tensor
