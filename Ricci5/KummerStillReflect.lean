import Ricci5.KummerStillQuiet
import Ricci5.KummerMountNatural

/-! # Reflection of the unperturbed residual in the axial coordinate -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Still

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {G : Sheet W} {κ : Type*} [Fintype κ] {d : Frame (Space W) κ} {ψ : Spin × X → W}

def reflect (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Space X ≃L[ℝ] Space X :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ X)

omit [FiniteDimensional ℝ X] in
theorem self (H : Sheet X) (b : Spin) (x : X) : Mount.Fits H H id b x := by
  exact ⟨contDiffAt_id,Eventually.of_forall fun p y z => by simp,
    Eventually.of_forall fun p v => by simp⟩

omit [FiniteDimensional ℝ X] in
theorem reflect_eq (p : Space X) :
    (reflect X).toContinuousLinearMap = fderiv ℝ (Mount.map (-1) id) p := by
  apply ContinuousLinearMap.ext
  intro y
  rw [Mount.map_diff differentiableAt_id]
  simp only [fderiv_id,neg_one_mul]
  rfl

theorem base_eq (G : Input X) (a : Frame (Space X) ι) (y z : Space X) :
    G.free a y z = G.flow a 0 y z := by
  rw [Input.flow_eq,add_zero,Input.inv,add_zero]
  rfl

theorem reflected (m : H.Sound u.value x) (a : Frame (Space X) ι) (y z : Space X) :
    (H.input (Mount.turn (-1) u) x).free a y z =
      (H.input u x).free a (reflect X y) (reflect X z) := by
  let F := fun _ : Space X => (0 : Form (Space X))
  have j : ∀ p, spatial F p = 0 := by intro p; simp [F,spatial]
  have d : ContDiff ℝ 2 F := contDiff_const
  rw [base_eq,base_eq]
  have k := Mount.Fits.flow (u:=u) (U:=F) (V:=F) (self H u.value x)
    (by norm_num : (-1:ℝ)^2 = 1) (reflect_eq _) m.regular m.regular
    d.contDiffAt d.contDiffAt (by
      filter_upwards with p
      intros
      rfl) (by rw [j]; exact Ribbon.good m) (by rw [j]; exact Ribbon.good m) a y z
  simp only [j,id_eq] at k
  exact k

end Ricci5.Still
