import Ricci5.KummerScaledInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. Data for measuring weighted solution components on a real ball.
A patch fixes a lift, its scale and its center independently of the data. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder
namespace CutMetric

/-- Coordinates are already rescaled. The cone center has unit flat
length, and the outer center is on the Euclidean cover of the torus. -/
inductive SchauderPatch where
  | cap (b : Tip) (i : Bool) (z : C2)
  | cone (b : Tip) (i : Bool) (r : ℝ) (z : C2)
  | flat (x : R)

namespace SchauderPatch

def center : SchauderPatch → R
  | .cap _ _ z | .cone _ _ _ z => coord z
  | .flat x => x

def based (P : BackgroundScale) (y : Resolved) : SchauderPatch → Prop
  | .cap b i z => CapSite P y b i z
  | .cone b i r z => ConeSite y b i r z ∧ P.a ≤ r ∧ r < coreRadius
  | .flat x => FlatSite P y (wrap x)

def read (P : BackgroundScale) (ν : ℝ) (u : OneForm) : SchauderPatch → R → R
  | .cap b i _ => realCap P (-ν) u b i
  | .cone b _ r _ => Dilation.form 0 r (lifted u b) (r ^ ν)
  | .flat _ => onCover u

theorem read_smul (A : SchauderPatch) (P : BackgroundScale) (ν t : ℝ) (u : OneForm) :
    A.read P ν (t • u) = fun x => t • A.read P ν u x := by
  cases A with
  | flat x => exact cover_smul t u
  | cone b i r z =>
    funext x j
    simp only [read,lifted_smul,Dilation.form,Pi.smul_apply,smul_eq_mul]
    ring
  | cap b i z =>
    funext x
    simp only [read,realCap,asReal,capNormal,CapHodgeScale.pull,representative_smul,
      map_smul,coeff_smul]
    exact smul_comm ..

/-- A single constant controls values, both derivatives and the full
two-point Hölder seminorm of the second derivative. -/
def estimate (A : SchauderPatch) (P : BackgroundScale) (ν α δ B : ℝ) (u : OneForm) :=
  OnBall (A.read P ν u) A.center δ α B

def unitEstimate (A : SchauderPatch) (P : BackgroundScale) (ν α δ : ℝ) :=
  ∀ u f, Normalized P ν α u f → A.estimate P ν α δ δ⁻¹ u

end SchauderPatch
end CutMetric
end Physical
end Ricci5.Kummer.Concentration
