import Ricci5.KummerCollarInverse

/-! # The tensor and connection across the full affine patch -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

open Kummer.EHBolt
variable {i d : Bool}

def pull (M : Tensor) (L : C2 →L[ℝ] C2) : Tensor := Kummer.Residual.bundle
    (fun j => (M (L j)).comp L)
    (by intro y z; apply ContinuousLinearMap.ext; intro d; simp)
    (by intro r z; apply ContinuousLinearMap.ext; intro d; simp)

def cap (S : ℝ) (d : Bool) (v : Spin) (p : C2) :=
  if p.2 = 0 then affine v p
  else pull (metric S v (capLift d p.2 p)) (fderiv ℝ (capLift d p.2) p)

def capShift (S : ℝ) (d : Bool) (v : Spin) (p : C2) :=
  if p.2 = 0 then innerMap' d v p
  else (fderiv ℝ (encodeFlat d) (capLift d p.2 p)).comp (liftMap S v (capLift d p.2 p))

structure Matches (S : ℝ) (d : Bool) (v : Spin) (p x : C2) : Prop where
  tensor : ∀ i j, cap S d v p (fderiv ℝ (encodeFlat d) x i) (fderiv ℝ (encodeFlat d) x j) =
    metric S v x i j
  velocity : ∀ w, capShift S d v p w = fderiv ℝ (encodeFlat d) x (liftMap S v x w)

theorem canonical_match (S : ℝ) (v : Spin) (d : Bool) (m : p.2 ≠ 0) :
    Matches S d v p (capLift d p.2 p) := by
  constructor
  · intro i j
    simp only [cap,ite_eq_right m,pull,Kummer.Residual.bundle_apply,ContinuousLinearMap.comp_apply,lift_right d m]
  · intro w
    rw [capShift,ite_eq_right m]; rfl

theorem match_of (S : ℝ) (h : Band v) (m : lead d x ≠ 0) (e : encodeFlat d x = p) :
    Matches S d v p x := by
  have k : p.2 ≠ 0 := e ▸ normal m
  have l := canonical_match S v d k
  rcases sheets (base_lead d k) m ((encode_capLift_center d k).trans e.symm) with j|j
  · rwa [j] at l
  rw [j] at l
  constructor
  · intro a b
    have g := l.tensor (-a) (-b)
    rwa [negative_d m,negative_d m,(deck h S x).1,map_neg,map_neg,neg_apply,neg_neg] at g
  · intro w
    rw [l.velocity,(deck h S x).2,neg_apply,negative_d m]

end Ricci5.Collar
