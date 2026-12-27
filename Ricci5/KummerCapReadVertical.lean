import Ricci5.KummerCapReadCut

/-! # Reading the entire transverse block as a fixed continuous linear map -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

def embed : C2 →L[ℝ] E := flat.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ C2 ℝ)

theorem embed_eq (v : C2) : embed v = flat (v,0) := rfl

def block : Fibre →L[ℝ] Form C2 :=
  let j := HeatGauge.eu.symm.toContinuousLinearMap.comp embed
  Kummer.Residual.bundle (fun h => (build h).bilinearComp j j)
    (by
      intro f g
      apply ContinuousLinearMap.ext
      intro i
      apply ContinuousLinearMap.ext
      intro k
      change value (f+g) (embed i) (embed k) = value f (embed i) (embed k) + value g (embed i) (embed k)
      simp [value_sum,add_mul,mul_add,Finset.sum_add_distrib])
    (by
      intro r f
      apply ContinuousLinearMap.ext
      intro i
      apply ContinuousLinearMap.ext
      intro k
      change value (r • f) (embed i) (embed k) = r*value f (embed i) (embed k)
      simp only [value_sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem block_eq (h : Fibre) (i j : C2) :
    block h i j = value h (embed i) (embed j) := rfl

theorem symmetric (h : Fibre) : Mark.Symm (block h) := fun _ _ => value_sym _ _ _

theorem sum (h : Fibre) (i j : C2) :
    block h i j = ∑ c, piece c (HeatGauge.eu.symm (embed i)) (HeatGauge.eu.symm (embed j)) * h c := by
  change build h _ _ = _
  rw [←ProductAtlas.compose]
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul,mul_comm]
  rfl

end Ricci5.CapRead
