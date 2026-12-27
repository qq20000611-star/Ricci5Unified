import Ricci5.KummerOrbitNormalOrders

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

set_option synthInstance.maxHeartbeats 500000
local instance instTensorSlotsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


theorem ratioField_smooth {p : ChartTriple} (h : UnitWedge p) (j k : Fin 3) (x : C2) :
    ContDiffAt ℝ ∞ (fun z : ChartTriple => ratioField (z j) (z k) x) p := by
  have rd (i : Fin 3) (v w : C2) : ContDiffAt ℝ ∞ (fun z => z i ![v,w]) p :=
    (frameRead i v w).contDiff.contDiffAt.comp p (contDiffAt_id)
  have pfreg : ContDiffAt ℝ ∞ (fun z => formPf (z j)) p := by
    simp only [formPf,pf]
    repeat' first | apply ContDiffAt.neg | apply ContDiffAt.add | apply ContDiffAt.sub |
      apply ContDiffAt.mul | exact rd _ _ _
  have ne : formPf (p j) ≠ 0 := (h.equal j).trans_ne h.pos.ne'
  have aux (ξ : ChartDual) :
      ContDiffAt ℝ ∞ (fun z => ξ (ratioField (z j) (z k) x)) p := by
    have num : ContDiffAt ℝ ∞ (fun z => wedgeBracket (z j) ξ (twoSlot (z k) x)) p := by
      have sl (A : Two) (v w : C2) : twoSlot A v w = A ![v,w] := rfl
      simp only [wedgeBracket_eval,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
        simpleTwo_eval,sl]
      repeat' first | apply ContDiffAt.neg | apply ContDiffAt.add | apply ContDiffAt.sub |
        apply ContDiffAt.mul | exact rd _ _ _ | exact contDiffAt_const
    apply (num.div pfreg ne).congr_of_eventuallyEq
    filter_upwards [pfreg.continuousAt.eventually_ne ne] with z hz
    exact ratioField_eval hz x ξ
  let e := components.toContinuousLinearEquiv
  let f := fun z : ChartTriple => ratioField (z j) (z k) x
  have cr : ContDiffAt ℝ ∞ (fun z => e (f z)) p := by
    apply contDiffAt_pi.mpr
    intro i
    exact aux ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  exact e.symm.contDiff.contDiffAt.comp p cr


theorem quatField_smooth {p : ChartTriple} (h : UnitWedge p) (j : Fin 3) (x : C2) :
    ContDiffAt ℝ ∞ (fun z => quatField z j x) p := by
  fin_cases j
  · exact (ratioField_smooth h 1 2 x).neg
  · exact ratioField_smooth h 0 2 x
  · exact (ratioField_smooth h 0 1 x).neg

def tensorSlots (w : ChartTriple × Two) (j : Fin 3) (i k : Fin 4) :=
  w.2 ![quatField w.1 j (oriented i), oriented k]

theorem tensorSlots_smooth {w : ChartTriple × Two} (h : UnitWedge w.1) :
    ContDiffAt ℝ ∞ tensorSlots w := by
  refine contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k => ?_
  have a : ContDiffAt ℝ ∞ (fun z => insertDir (oriented k) z.2) w := (insertDir (oriented k)).contDiff.contDiffAt.comp w contDiffAt_snd
  have b := (quatField_smooth h j (oriented i)).comp w contDiffAt_fst
  apply (a.clm_apply b).neg.congr_of_eventuallyEq
  filter_upwards with z
  simp only [tensorSlots, Function.comp_apply,insertDir_apply]
  exact twoEvaluation_skew _ _ _

theorem tensorSlots_smul (c : ℝ) (B : ChartTriple) (V : Two) :
    tensorSlots (B,c • V) = c • tensorSlots (B,V) := by
  funext j i k
  rfl


theorem CompactJets.post_closed {ι E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : ι → C2 → E} {k : ℕ} (h : CompactJets B k) {g : E → F} {S : Set E}
    (cl : IsClosed S) (mem : ∀ i x, x ∈ modeBall → B i x ∈ S)
    (sm : ∀ y ∈ S, ContDiffAt ℝ ∞ g y) : CompactJets (fun i x => g (B i x)) k := by
  intro v x hx z hz
  obtain ⟨φ,m,p⟩ := h v hx z hz
  obtain ⟨y,t⟩ := p.value
  have a : y ∈ S := by
    apply cl.mem_of_tendsto t
    filter_upwards [(hz.comp m.tendsto_atTop).eventually (isOpen_ball.mem_nhds hx)] with n hn
    exact mem _ _ hn
  refine ⟨φ,m,JetCluster.comp (f:=B ∘ v ∘ φ) (p:=fun _ => g) ?_ p⟩
  exact JetCluster.fixed ((sm y a).of_le (by simp)) t

def ModeSite.tensorRead (s : ModeSite) (M : IndependentMarking) (A : Mat)
    (u : OrbitSeq) (Q : GlobalModeForm) (x : C2) :=
  tensorSlots (s.triple M A u x,s.read M (M.inAtlas Q) x)

theorem ModeSite.tensorRead_eq {s : ModeSite} {M : IndependentMarking} {A : Mat}
    {u : OrbitSeq} {a K q D H : ℝ} (act : s.active M) (sol : M.PointwiseSolution A a K q D H u)
    (Q : GlobalModeForm) {y : Resolved} (hy : y ∈ s.region) (j : Fin 3) (i k : Fin 4) :
    s.tensorRead M A u Q (s.coord y) j i k =
      M.globalModeTensor A u Q j y (s.basis hy (oriented i)) (s.basis hy (oriented k)) := by
  have hw : UnitWedge (s.triple M A u (s.coord y)) :=
    unitWedge_of_gram s.i (sol.local_gram s.i s.o s.hr s.ht (act hy.2))
  unfold tensorRead tensorSlots globalModeTensor
  rw [ModeSite.operator act sol hy hw, s.read_apply _ _ hy]
  let L := realFrame (M.atlas.frame y)
  let v := s.basis hy (quatField (s.triple M A u (s.coord y)) j (oriented i))
  let w := s.basis hy (oriented k)
  change Q y (L.symm ∘ ![L v,L w]) = Q y ![v,w]
  congr 1
  funext t
  fin_cases t <;> simp

end Ricci5.Kummer.Forms.IndependentMarking
