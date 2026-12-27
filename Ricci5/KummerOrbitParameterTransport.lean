import Ricci5.KummerOrbitParameterAE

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


namespace ModeSite

def correction (s : ModeSite) (w : OrbitSeq) :=
  patchLimit s.i s.o s.r s.t w

variable {s t : ModeSite} {a : OrbitSeq} {y : Resolved}

theorem correction_read (M : IndependentMarking) (cv : AllFrames a)
    (j : Fin 3) {x : C2} (hx : x ∈ modeBall) :
    s.correction a x j = s.read M (fun z => M.atlasLimit a z j) x := by
  let p : s.i.domain := ⟨_,s.inside x hx⟩
  have e := orbitLimit_change (s.i.atParam p) (M.atlas.frame (s.i.param p))
    (cv (s.i.atParam p)) j
  rw [correction,(patchLimit_frame cv s.i s.o s.r s.t x p.property).2 j,
    read,zoomField_frame _ p.property,e]
  rfl

theorem correction_change (M : IndependentMarking) (cv : AllFrames a)
    (hs : y ∈ s.region) (ht : y ∈ t.region) (j : Fin 3) :
    s.correction a (s.coord y) j =
      (t.correction a (t.coord y) j).compContinuousLinearMap (s.matrix t y) := by
  rw [correction_read M cv j hs.2,correction_read M cv j ht.2]
  ext w
  have eq : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
  rw [eq]
  change _ = t.read M (fun z => M.atlasLimit a z j) (t.coord y) (s.matrix t y ∘ ![w 0,w 1])
  rw [show s.matrix t y ∘ ![w 0,w 1] = ![s.matrix t y (w 0),s.matrix t y (w 1)] by
    funext i; fin_cases i <;> rfl]
  exact s.read_change t M _ hs ht _ _

theorem transport (M : IndependentMarking) {ι : Type} {l : Filter ι}
    {w : ι → OrbitSeq} {z : ι → Resolved} (cv : AllFrames a) (cw : ∀ n, AllFrames (w n))
    (hs : y ∈ s.region) (ht : y ∈ t.region) (hz : Tendsto z l (𝓝 y))
    (lim : Tendsto (fun n => t.correction (w n) (t.coord (z n))) l
      (𝓝 (t.correction a (t.coord y)))) :
    Tendsto (fun n => s.correction (w n) (s.coord (z n))) l
      (𝓝 (s.correction a (s.coord y))) := by
  have cm : ContinuousAt (fun p => (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (s.matrix t p) : Two →L[ℝ] Two)) y :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.continuousAt.comp
      (s.matrix_continuous t hs ht)
  apply tendsto_pi_nhds.mpr
  intro j
  rw [correction_change M cv hs ht j]
  have ev : Continuous (fun p : (Two →L[ℝ] Two) × Two => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  apply ((ev.tendsto _).comp ((cm.tendsto.comp hz).prodMk_nhds (tendsto_pi_nhds.mp lim j))).congr'
  filter_upwards [hz.eventually (s.open_region.mem_nhds hs),
    hz.eventually (t.open_region.mem_nhds ht)] with n sn tn
  exact (correction_change M (cw n) sn tn j).symm

theorem point_limit (M : IndependentMarking) {ι : Type} {l : Filter ι}
    {w : ι → OrbitSeq} {z : ι → C2} {x : C2} (cv : AllFrames a) (cw : ∀ n, AllFrames (w n))
    (hx : x ∈ modeBall) (ht : s.point x ∈ t.region) (hz : Tendsto z l (𝓝 x))
    (lim : Tendsto (fun n => t.correction (w n) (t.coord (s.point (z n)))) l
      (𝓝 (t.correction a (t.coord (s.point x))))) :
    Tendsto (fun n => s.correction (w n) (z n)) l (𝓝 (s.correction a x)) := by
  have h := transport M cv cw (s.mem_region hx) ht
    ((s.point_continuous.continuousAt (isOpen_ball.mem_nhds hx)).tendsto.comp hz) lim
  rw [s.coord_point hx] at h
  apply h.congr'
  filter_upwards [hz.eventually (isOpen_ball.mem_nhds hx)] with n hn
  exact congrArg (s.correction (w n)) (s.coord_point hn)

end ModeSite


theorem ModeSite.correction_continuous {M : IndependentMarking} {a : OrbitSeq}
    (cv : AllFrames a) (patches : M.OrbitPatches a) (s : ModeSite) :
    ContinuousOn (s.correction a) modeBall := by
  intro x hx
  obtain ⟨i,inst,o,r,t,D,eq,hr,ht,dom,reg⟩ := patches (s.point x)
  have sub : modeBall ⊆ M.zoomDomain i o r t :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom)
  let b : ModeSite := ⟨i,inst,o,r,t,hr,ht,fun z hz => i.chart_target ▸ (sub hz).1⟩
  have mem : s.point x ∈ b.region := by
    have e : b.point 0 = s.point x := by change i.chart.symm (zoom o r t 0) = _;simp [zoom,eq]
    exact e ▸ b.mem_region (x:=0) (mem_ball_self (by norm_num))
  have ct : ContinuousOn (b.correction a) modeBall :=
    (classical_patch (M:=M) cv i o dom reg).1.continuousOn
  apply ContinuousAt.continuousWithinAt
  apply ModeSite.point_limit (s:=s) (w:=fun _ : C2 => a) (z:=id) M cv (fun _ => cv) hx mem tendsto_id
  exact (ct.continuousAt (isOpen_ball.mem_nhds mem.2)).tendsto.comp
    ((b.coord_continuous mem).tendsto.comp
      (s.point_continuous.continuousAt (isOpen_ball.mem_nhds hx)).tendsto)

theorem ModeSite.correction_ae (M : IndependentMarking) {a : OrbitSeq} {w : ℕ → OrbitSeq}
    (cv : AllFrames a) (cw : ∀ n, AllFrames (w n))
    (ae : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => M.atlasLimit (w n) y) atTop (𝓝 (M.atlasLimit a y)))
    (s : ModeSite) : ∀ᵐ x ∂windowHaar, x ∈ modeBall →
      Tendsto (fun n => s.correction (w n) x) atTop (𝓝 (s.correction a x)) := by
  filter_upwards [zoom_ae ae s.i s.o s.hr s.ht] with x hx
  intro h
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [ModeSite.correction_read M cv j h,
    show ∀ n, s.correction (w n) x j = s.read M (fun z => M.atlasLimit (w n) z j) x from
      fun n => ModeSite.correction_read M (cw n) j h]
  exact ((M.zoomPull s.i s.o s.r s.t x).continuous.tendsto _).comp
    (tendsto_pi_nhds.mp (hx (s.target h)) j)

end Ricci5.Kummer.Forms.IndependentMarking
