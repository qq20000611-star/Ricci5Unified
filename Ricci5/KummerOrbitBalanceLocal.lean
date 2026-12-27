import Ricci5.KummerOrbitJetFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {M : IndependentMarking} {A : Mat} {u : OrbitSeq} {a K q D H : ℝ}

theorem PointwiseSolution.mixed_pair (sol : M.PointwiseSolution A a K q D H u)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) (j k : Fin 3) :
    framePair F (orbitLimit u F j) (M.axisField A F.index F.parameter.val k) =
      framePair (M.atlas.frame y) (M.atlasLimit u y j)
        (M.axisField A (M.atlas.frame y).index (M.atlas.frame y).parameter.val k) := by
  let G := M.atlas.frame y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have n (v w : C2) : orbitLimit u F j ![v,w] = orbitLimit u G j ![T v,T w] := by
    rw [orbitLimit_change F G (sol.convergence F)]
    change orbitLimit u G j (T ∘ ![v,w]) = _
    rw [show T ∘ ![v,w] = ![T v,T w] by funext l; fin_cases l <;> rfl]
  have e := cross_transform (T:=T) n ((M.marked_regular (e:=axis (A k)) rfl).natural F G hf
    (M.atlas.frame_active y))
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  unfold axisField atlasLimit
  rw [e,area_jacobian F G]
  unfold T G
  ring

theorem PointwiseSolution.local_gauge (sol : M.PointwiseSolution A a K q D H u)
    (b : ModeSite) (act : b.active M) {x : C2} (hx : x ∈ modeBall) (j k : Fin 3) :
    let W := M.approximateTriple A b.i b.o b.r b.t x
    let X := b.correction u x
    crossRow j X W k = crossRow k X W j := by
  intro W X
  let p : b.i.domain := ⟨_,b.inside x hx⟩
  let F := b.i.atParam p
  have h : b.i.param p ∈ b.i.active M.atlas.S := by
    rw [←b.i.chart_symm_param p];exact (act hx).2
  have eq := (sol.mixed_pair F h j k).trans
    (((sol.equation _ j k).2).trans (sol.mixed_pair F h k j).symm)
  have lift (l) : X l = liftTwo b.r b.t (orbitLimit u F l) :=
    (patchLimit_frame sol.convergence b.i b.o b.r b.t x p.property).2 l
  change formPfCross (X j) (W k) = formPfCross (X k) (W j)
  unfold W approximateTriple
  rw [lift,lift,cross_liftTwo b.hr b.ht,cross_liftTwo b.hr b.ht]
  exact (div_left_inj' (area_nonzero F.index)).mp eq

def balanceRow (j : Fin 3) (W X : ChartTriple) : Period :=
  crossRow j X W + (2:ℝ)⁻¹ • (crossRow j W W + crossRow j X X)

theorem PointwiseSolution.balance_row (sol : M.PointwiseSolution A a K q D H u)
    (b : ModeSite) (act : b.active M) {x : C2} (hx : x ∈ modeBall) (j : Fin 3) :
    balanceRow j (M.approximateTriple A b.i b.o b.r b.t x) (b.correction u x) =
      fun k => (1:Mat) j k * Complex.normSq b.i.areaCoefficient := by
  let W := M.approximateTriple A b.i b.o b.r b.t x
  let X := b.correction u x
  funext k
  have g : crossRow j (W+X) (W+X) k = (1:Mat) j k * (2*Complex.normSq b.i.areaCoefficient) :=
    (div_eq_iff (area_nonzero b.i)).mp (sol.local_gram b.i b.o b.hr b.ht (act hx) j k)
  have s : crossRow j W X k = crossRow j X W k :=
    (cross_commute (W j) (X k)).trans (sol.local_gauge b act hx k j)
  simp only [map_add,_root_.add_apply,Pi.add_apply,s] at g
  change balanceRow j W X k = _
  simp only [balanceRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [g]


def balanceVariation (j : Fin 3) (W X V Y : ChartTriple) : Period :=
  crossRow j Y W + crossRow j X V + (2:ℝ)⁻¹ •
    (crossRow j V W + crossRow j W V + (crossRow j Y X + crossRow j X Y))

theorem balanceRow_remainder (j : Fin 3) (W X V Y : ChartTriple) :
    balanceRow j (W+V) (X+Y) = balanceRow j W X + balanceVariation j W X V Y +
      balanceRow j V Y := by
  simp only [balanceRow,balanceVariation,map_add,_root_.add_apply,smul_add]
  abel

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
theorem balanceRow_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ChartTriple} {z : E} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (j : Fin 3) (d : E) :
    fderiv ℝ (fun t => balanceRow j (f t) (g t)) z d =
      balanceVariation j (f z) (g z) (fderiv ℝ f z d) (fderiv ℝ g z d) := by
  have hR (x : ChartTriple) : HasFDerivAt (𝕜:=ℝ) (fun a => crossRow j a) (crossRow j) x := (crossRow j).hasFDerivAt
  have a := HasFDerivAt.comp (G:=ChartTriple →L[ℝ] Period) z (hR _) hf.hasFDerivAt
  have b := HasFDerivAt.comp (G:=ChartTriple →L[ℝ] Period) z (hR _) hg.hasFDerivAt
  have c := (b.clm_apply hf.hasFDerivAt).add
    (((a.clm_apply hf.hasFDerivAt).add (b.clm_apply hg.hasFDerivAt)).const_smul (2:ℝ)⁻¹)
  unfold balanceRow
  rw [show fderiv ℝ (fun t => crossRow j (g t) (f t) + (2:ℝ)⁻¹ •
    (crossRow j (f t) (f t) + crossRow j (g t) (g t))) z = _ from c.fderiv]
  simp only [balanceVariation,_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply]
  rw [add_comm (crossRow j (g z) _),add_comm (crossRow j (f z) _),add_comm (crossRow j (g z) _)]
end Ricci5.Kummer.Forms.IndependentMarking
