import Ricci5.KummerPfaffian

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Half the square of a two-form transforms by the ordinary oriented
Jacobian on four real coordinates. -/
noncomputable section
open Function
namespace Ricci5.Kummer.Forms
open CanonicalForm

private def entry (B : C2 [⋀^Fin 2]→ₗ[ℝ] ℝ) (v w : C2) := B ![v,w]

private theorem entry_skew (B : C2 [⋀^Fin 2]→ₗ[ℝ] ℝ) (u v : C2) :
    entry B v u= -entry B u v := by
  have sw : ![u,v] ∘ Equiv.swap (0:Fin 2) 1=![v,u] := by funext i; fin_cases i <;> simp
  change B ![v,u]= -B ![u,v]
  rw [←sw]; exact B.map_swap ![u,v] (by decide : (0:Fin 2)≠1)

private theorem entry_self (B : C2 [⋀^Fin 2]→ₗ[ℝ] ℝ) (u : C2) : entry B u u=0 :=
  B.map_eq_zero_of_eq ![u,u] (i:=0) (j:=1) rfl (by decide)

private theorem entry_add_left (B : C2 [⋀^Fin 2]→ₗ[ℝ] ℝ) (u v w : C2) :
    entry B (u+v) w=entry B u w+entry B v w := B.map_vecCons_add ![w] u v

private theorem entry_add_right (B : C2 [⋀^Fin 2]→ₗ[ℝ] ℝ) (u v w : C2) :
    entry B u (v+w)=entry B u v+entry B u w := by
  rw [entry_skew B (v+w) u,entry_add_left,entry_skew B u v,entry_skew B u w]; ring

private theorem entry_smul_left (B : C2 [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : ℝ) (v w : C2) :
    entry B (c • v) w=c*entry B v w := B.map_vecCons_smul ![w] c v

private theorem entry_smul_right (B : C2 [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : ℝ) (v w : C2) :
    entry B v (c • w)=c*entry B v w := by
  rw [entry_skew B (c • w) v,entry_smul_left,entry_skew B v w]; ring

/-- Bilinear evaluation of the continuous two-form on a pair of real vectors. -/
def twoEvaluation (A : C2 [⋀^Fin 2]→L[ℝ] ℝ) : C2 →ₗ[ℝ] C2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (entry A.toAlternatingMap)
    (entry_add_left A.toAlternatingMap) (entry_smul_left A.toAlternatingMap)
    (entry_add_right A.toAlternatingMap) (fun c u v => entry_smul_right A.toAlternatingMap c u v)

theorem twoEvaluation_apply (A : C2 [⋀^Fin 2]→L[ℝ] ℝ) (u v : C2) :
    twoEvaluation A u v=A ![u,v] := rfl

theorem twoEvaluation_self (A : C2 [⋀^Fin 2]→L[ℝ] ℝ) (u : C2) :
    twoEvaluation A u u=0 := entry_self _ _

theorem twoEvaluation_skew (A : C2 [⋀^Fin 2]→L[ℝ] ℝ) (u v : C2) :
    twoEvaluation A u v= -twoEvaluation A v u := entry_skew _ _ _

private abbrev frameDecidable : DecidableEq (Fin 4) := inferInstance

private def pfForm (B : C2 [⋀^Fin 2]→ₗ[ℝ] ℝ) : C2 [⋀^Fin 4]→ₗ[ℝ] ℝ where
  toFun := pf (entry B)
  map_update_add' := by
    intro inst v i x y
    have eqInst : inst=frameDecidable := Subsingleton.elim _ _
    subst inst
    fin_cases i <;> simp (disch := omega) [pf,Function.update,entry_add_left,entry_add_right] <;> ring
  map_update_smul' := by
    intro inst v i c x
    have eqInst : inst=frameDecidable := Subsingleton.elim _ _
    subst inst
    fin_cases i <;> simp (disch := omega) [pf,Function.update,entry_smul_left,entry_smul_right] <;> ring
  map_eq_zero_of_eq' v i j he hn := by
    fin_cases i <;> fin_cases j <;> first | exact (hn rfl).elim | skip
    all_goals
      dsimp at he
      simp only [pf,he,entry_self,entry_skew B (v 0) (v 1),entry_skew B (v 0) (v 2),
        entry_skew B (v 1) (v 2),entry_skew B (v 1) (v 3),
        entry_skew B (v 2) (v 3)]
      ring

theorem pf_under_map (B : C2 [⋀^Fin 2]→L[ℝ] ℝ) (F : C2 →L[ℝ] C2) (v : Fin 4 → C2) :
    pf (fun a b => B ![a,b]) (F ∘ v)=F.toLinearMap.det*pf (fun a b => B ![a,b]) v := by
  let b := RealCoordinates.tangentBasis
  let W := pfForm B.toAlternatingMap
  change W (F.toLinearMap ∘ v)=F.toLinearMap.det*W v
  rw [W.eq_smul_basis_det b]
  simp only [AlternatingMap.smul_apply,smul_eq_mul,Module.Basis.det_comp]
  ring

end Ricci5.Kummer.Forms
