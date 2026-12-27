import Ricci5.KummerA2Projection
import Ricci5.KummerA2Traces

/-! # Restriction of a parabolic extension to a lifted axial line -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def axial (v : E) (t u : ℝ) : Y := (t,axisPt u + v)

theorem axial_near {u u' t t' h : ℝ} (v : E)
    (p : |u'-u| ≤ h) (q : |t'-t| ≤ h^2) : Near (axial v t u) (axial v t' u') h :=
  ⟨by simpa only [axial,add_sub_add_right_eq_sub,←axis_sub,axis_norm] using p,q⟩

/-- Along an axis all orders appearing here can be restricted, including
the purely tangential words made of the time and axial directions. -/
structure OnLine (v : E) (V : Tower) (k : ℕ) (a M : ℝ) : Prop where
  sup : ∀ w, degree w ≤ k → ∀ t u, |V w (axial v t u)| ≤ M
  space : ∀ w, degree w + 1 ≤ k → ∀ t u,
    HasDerivAt (fun s => V w (axial v t s)) (V (some 0::w) (axial v t u)) u
  time : ∀ w, degree w + 2 ≤ k → ∀ t u,
    HasDerivAt (fun s => V w (axial v s u)) (V (none::w) (axial v t u)) t
  top : ∀ w, degree w = k → ∀ t u t' u' h : ℝ, 0 < h → |u'-u| ≤ h → |t'-t| ≤ h^2 →
    |V w (axial v t' u') - V w (axial v t u)| ≤ M*h^a
  tick : ∀ w, degree w + 1 = k → ∀ t u t' h : ℝ, 0 < h → |t'-t| ≤ h^2 →
    |V w (axial v t' u) - V w (axial v t u)| ≤ M*h^(1+a)

variable {V : Tower} {a M : ℝ} {k : ℕ}

theorem ClassicalOn.line (f : ClassicalOn univ univ V k a M) (v : E) :
    OnLine v V k a M := by
  constructor
  · exact fun w l _ _ => f.estimates.sup w l _ trivial
  · intro w l t u
    have j := (f.jets.space w l 0 t trivial).slide v u
    simpa only [axial,axisPt,add_comm v] using! j
  · intro w l t u
    exact (f.jets.time w l (axisPt u + v) t trivial).hasDerivAt univ_mem
  · exact fun w l _ _ _ _ _ d p q => f.estimates.top w l trivial trivial d (axial_near v p q)
  · intro w l t u t' h d q
    exact f.estimates.time w l trivial trivial d
      (axial_near v (u:=u) (u':=u) (by simpa using d.le) q) rfl

theorem ClassicalOn.suffix (f : ClassicalOn univ univ V k a M) (w : Word) (l : degree w ≤ k) :
    ClassicalOn univ univ (fun v => V (v++w)) (k-degree w) a M :=
  ⟨f.jets.shift w l,whole_shift f.estimates w l⟩

end Ricci5.Kummer.AxisHeat
