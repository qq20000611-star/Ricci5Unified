import Ricci5.KummerB2Sheaf

/-! # The equation for one derivative in a fixed marking -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m} {u v : Ω → Param m → V}

def variation (M : Marking A Ω m) (ν : ℝ) (u : Ω → Param m → V) (l : Fin m) (j : IX) :
    Field Ω m ι :=
  fun w p i x => da (M.load ν u j) l w p i x -
    ∑ s, da (M.c j s) l w p i x * M.term ν u j s w p i x

def Linearized (M : Marking A Ω m) (U : Region Ω m) (ν : ℝ) (u : Ω → Param m → V)
    (b : Fin m → Ω → Param m → V) :=
  ∀ l j, OnRegion U A.R (M.load ν (b l) j) (M.variation ν u l j)

theorem variation_good (c : M.Coefficients U)
    (h : ∀ j, Good U A.R (n+1) (M.load ν u j))
    (a : ∀ j, Good U A.R n (M.field ν u j)) (l j) :
    Good U A.R n (M.variation ν u l j) :=
  ((h j).derivative l).sub (Good.sum
    (z:=fun s => da (M.c j s) l * M.term ν u j s)
    fun s => ((c j s).derivative l n).mul ((a _).jets _))

theorem variation_eq (M : Marking A Ω m) (ν : ℝ) (u : Ω → Param m → V)
    (w p q i j x) (hx : x ∈ ball (0:X) A.R) :
    M.W (ν+2) w i (M.image u w q - M.L w q (u w p)) x j =
    M.load ν u j w q i x - ∑ s, M.c j s w q i x * M.term ν u j s w p i x := by
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,M.rows ν w q i (u w p) x hx]
  rfl

theorem variation_section (a : M.Glue) (c : M.Coefficients U)
    (h : ∀ j, Good U A.R (n+1) (M.load ν u j))
    (b : ∀ j, Good U A.R n (M.field ν u j)) (l w p) (hp : p ∈ U.dom w) :
    ∃ v, ∀ i x, x ∈ ball (0:X) A.R →
      M.W (ν+2) w i v x = (fun j => M.variation ν u l j w p i x) := by
  apply a.differentiate w (ν+2) p l _ (fun q => M.image u w q-M.L w q (u w p))
    (fun i j _ hx => (variation_good c h b l j).values.smooth _ hp i hx)
  intro i j x hx
  simp_rw [M.variation_eq ν u w p _ i j x hx]
  have d := ((h j).second.has w hp i hx).differentiableAt
  let z := fun s => M.term ν u j s w p i x
  have k (s) := ((c j s).joint.has w hp i hx).differentiableAt
  have r (s) := (k s).mul_const (z s)
  have e := DifferentiableAt.fun_sum (u:=Finset.univ) (fun s _ => r s)
  refine ⟨d.fun_sub e,?_⟩
  rw [partial_sub d e,partial_sum (F:=fun s q => M.c j s w q i x * z s) r]
  unfold variation
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [partialDeriv,fderiv_mul_const (k s),mul_comm]
  rfl

theorem solve_variation (a : M.Glue) (c : M.Coefficients U)
    (h : ∀ j, Good U A.R (n+1) (M.load ν u j))
    (b : ∀ j, Good U A.R n (M.field ν u j))
    (sur : ∀ w p, p ∈ U.dom w → Function.Surjective (M.L w p)) :
    ∃ v, M.Linearized U ν u v := by
  have e (l w p) : ∃ s, p ∈ U.dom w → ∀ i x, x ∈ ball (0:X) A.R →
      M.W (ν+2) w i (M.L w p s) x = (fun j => M.variation ν u l j w p i x) := by
    by_cases hp : p ∈ U.dom w
    · obtain ⟨v,hv⟩ := variation_section a c h b l w p hp
      obtain ⟨s,hs⟩ := sur w p hp v
      exact ⟨s,fun _ => hs.symm ▸ hv⟩
    exact ⟨0,fun hp' => (hp hp').elim⟩
  choose v ev using e
  exact ⟨v,fun l j t x hx => congrFun (ev l t.1.w t.1.p t.1.mem t.2 x hx) j⟩

end Marking
end Ricci5.Kummer.AxialGauge
