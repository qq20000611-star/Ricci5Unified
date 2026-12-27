import Ricci5.EguchiHansonTensorModes
import Ricci5.EguchiHansonPeriodMass

/-! Full-volume Gram pairings of the verified Lichnerowicz modes. The
tensor contractions are taken in the actual adapted orthonormal frame. -/
noncomputable section
open Matrix Set MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms
open PeriodForm LocalMetric

def tensorPair (A B : Mat4) := ∑ i, ∑ j,A i j*B i j

theorem modeMatrix_pair (v w : Fin 3 → ℝ) :
    tensorPair (modeMatrix v) (modeMatrix w)=4*(v ⬝ᵥ w) := by
  simp [tensorPair,modeMatrix,rightQuaternion,generator,quaternionMatrix,Matrix.mul_apply,dotProduct,
    Fin.sum_univ_four,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  ring

theorem tensorPair_smul (p q : ℝ) (A B : Mat4) : tensorPair (p • A) (q • B)=(p*q)*tensorPair A B := by
  simp only [tensorPair,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem tensorMode_pair (a : ℝ) (x : Space4) (v w : Fin 3 → ℝ) :
    tensorPair (tensorMode a v x) (tensorMode a w x)=4*(modeAmplitude a (x 0))^2*(v ⬝ᵥ w) := by
  rw [tensorMode,tensorMode,tensorPair_smul,modeMatrix_pair]; ring

theorem tensorMode_shell_density {a r : ℝ} (ha : 0<a) (hr : a<r) (v w : Fin 3 → ℝ) :
    4*(modeAmplitude a r)^2*(v ⬝ᵥ w)*linkVolume a r=(v ⬝ᵥ w)*radialEnergy a r := by
  rw [linkVolume_eq ha hr]
  dsimp [modeAmplitude,radialEnergy]; norm_num [_root_.zpow_neg]; field_simp [(ha.trans hr).ne'] <;> ring

theorem tensorMode_pair_tail {a R : ℝ} (ha : 0<a) (hR : a≤R) (v w : Fin 3 → ℝ) :
    (∫ r in Ioi R, 4*(modeAmplitude a r)^2*(v ⬝ᵥ w)*linkVolume a r)=
      (v ⬝ᵥ w)*(Real.pi^2*(a/R)^4) := by
  calc
    _ = ∫ r in Ioi R,(v ⬝ᵥ w)*radialEnergy a r :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hr => tensorMode_shell_density ha (lt_of_le_of_lt hR hr) v w)
    _ = _ := by rw [integral_const_mul,radialEnergy_tail a (ha.trans_le hR)]

theorem tensorMode_pair_total {a : ℝ} (ha : 0<a) (v w : Fin 3 → ℝ) :
    (∫ r in Ioi a, 4*(modeAmplitude a r)^2*(v ⬝ᵥ w)*linkVolume a r)=(v ⬝ᵥ w)*Real.pi^2 := by
  simpa [div_self ha.ne'] using! tensorMode_pair_tail ha le_rfl v w

/-- The earlier radial moment matrix also computes the Gram matrix of
these tensor zero modes, with exactly the same test cutoff. -/
theorem tensorMode_cut_pair {a : ℝ} (ha : 0<a) (cut : ℝ → ℝ) (i j : Fin 3) :
    (∫ r in Ioi a, cut r*(4*(modeAmplitude a r)^2*
      ((Pi.single i (1:ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single j (1:ℝ))*linkVolume a r))=radialModelMatrix a cut i j := by
  change _=∫ r in Ioi a, cut r*_ 
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [tensorMode_shell_density ha hr,radial_pairing ha hr,single_dotProduct,one_mul]
  by_cases eqn : i=j
  · subst j; simp
  · simp [eqn,Pi.single_eq_of_ne eqn]

end Ricci5.EguchiHanson.AngularForms
