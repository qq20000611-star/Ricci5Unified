import Ricci5.KummerJetSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Endpoint-independent coefficient oscillation for translated complex
Monge–Ampère equations. The norms on the input are bilinear operator norms. -/
noncomputable section
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity

private theorem entry_variation (H K : RealJet) (i j : Fin 4) :
    |jetEntry H i j-jetEntry K i j|≤‖H-K‖ := by
  have onorm (d : Fin 4) : ‖oriented d‖=1 := by fin_cases d <;> simp [oriented,Prod.norm_def]
  change ‖((H-K) (oriented i)) (oriented j)‖≤_
  calc
    _ ≤ ‖(H-K) (oriented i)‖*‖oriented j‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖H-K‖ := by rw [onorm,mul_one]; simpa [onorm] using (H-K).le_opNorm (oriented i)

private theorem linear_row_bound {u u' v v' L : ℝ} (hu : |u-u'|≤L) (hv : |v-v'|≤L) :
    |(u+v)/4-(u'+v')/4|≤L/2 ∧ |(u-v)/4-(u'-v')/4|≤L/2 := by
  rw [abs_le] at hu hv
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem cofactor_entry_variation (H K : RealJet) (i j : Fin 4) :
    |cofactorReal (leviJet H) i j-cofactorReal (leviJet K) i j|≤‖H-K‖/2 := by
  have a := (linear_row_bound (entry_variation H K 1 1) (entry_variation H K 0 0)).1
  have b := (linear_row_bound (entry_variation H K 3 3) (entry_variation H K 2 2)).1
  have c := (linear_row_bound (entry_variation H K 3 1) (entry_variation H K 0 2)).1
  have d := (linear_row_bound (entry_variation H K 2 1) (entry_variation H K 0 3)).2
  have z : 0≤‖H-K‖/2 := by positivity
  fin_cases i <;> fin_cases j <;>
    simp [cofactorReal,leviJet] <;> first | assumption | (rw [abs_le] at *; constructor <;> linarith)

theorem cofactor_midpoint_entry (A B : Form) (i j : Fin 4) :
    cofactorReal (midpoint A B) i j=(cofactorReal A i j+cofactorReal B i j)/2 := by
  fin_cases i <;> fin_cases j <;> simp [cofactorReal,midpoint] <;> ring

theorem midpoint_entry_oscillation (A B C D : RealJet) (i j : Fin 4) :
    |cofactorReal (midpoint (leviJet A) (leviJet B)) i j-
     cofactorReal (midpoint (leviJet C) (leviJet D)) i j|≤(‖A-C‖+‖B-D‖)/4 := by
  rw [cofactor_midpoint_entry,cofactor_midpoint_entry]
  have e := abs_le.mp (cofactor_entry_variation A C i j)
  have f := abs_le.mp (cofactor_entry_variation B D i j)
  rw [abs_le]; constructor <;> linarith

/-- Translating both endpoints by the same vector preserves the Hölder
modulus. No constant in this estimate depends on the separation of the endpoints. -/
theorem translated_cofactor_holder {D : C2 → RealJet} {K : Set C2} {C α : ℝ}
    (hold : ∀ x∈K, ∀ y∈K, ‖D x-D y‖≤C*dist x y^α) (h x y : C2)
    (hx : x∈K) (hy : y∈K) (hx' : x+h∈K) (hy' : y+h∈K) (i j : Fin 4) :
    |cofactorReal (midpoint (leviJet (D (x+h))) (leviJet (D x))) i j-
     cofactorReal (midpoint (leviJet (D (y+h))) (leviJet (D y))) i j|≤(C/2)*dist x y^α := by
  have hi := midpoint_entry_oscillation (D (x+h)) (D x) (D (y+h)) (D y) i j
  have e := hold _ hx' _ hy'
  rw [dist_add_right] at e
  linarith [hold x hx y hy]

end Ricci5.Kummer.Forms
