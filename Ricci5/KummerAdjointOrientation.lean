import Ricci5.KummerAdjointTransport

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

open private pf_smoothAt from Ricci5.KummerGlobalMongeDensity

theorem bracket_continuous {A : C2 → Two} {x w : C2 → ChartDual} {p : C2}
    (ha : ContDiffAt ℝ ∞ A p)
    (hx : ∀ v, ContinuousAt (fun z => x z v) p)
    (hw : ∀ v, ContinuousAt (fun z => w z v) p) :
    ContinuousAt (fun z => wedgeBracket (A z) (x z) (w z)) p := by
  have c (i j : Fin 4) : ContinuousAt (fun z => A z ![oriented i,oriented j]) p :=
    ((ContinuousAlternatingMap.apply ℝ C2 ℝ ![oriented i,oriented j]).contDiff.contDiffAt.comp _ ha).continuousAt
  have b (i j : Fin 4) : ContinuousAt
      (fun z => simpleTwo (x z) (w z) ![oriented i,oriented j]) p := by
    simp only [simpleTwo_eval]
    exact ((hx _).mul (hw _)).sub ((hx _).mul (hw _))
  have f {B : C2 → Two} (e : ∀ i j, ContinuousAt (fun z => B z ![oriented i,oriented j]) p) :
      ContinuousAt (fun z => formPf (B z)) p :=
    (((e 0 1).mul (e 2 3)).sub ((e 0 2).mul (e 1 3))).add ((e 0 3).mul (e 1 2))
  exact ((f (B:=fun z => simpleTwo (x z) (w z) + A z) (fun i j => (b i j).add (c i j))).sub
    (f (B:=fun z => simpleTwo (x z) (w z)) b)).sub (f c)

theorem adjointQ_local (M : IndependentMarking) {y : Resolved} (F : SurfaceFrame y) (x : ChartDual) :
    ContinuousAt (fun z => M.adjointQ F.index z x) F.parameter.val := by
  let A := M.blockForm F.index
  have sm (k) : ContDiffAt ℝ ∞ (fun z => A z k) F.parameter.val :=
    (M.marked_regular (e:=component k) rfl).smooth F
  have t (v) : ContinuousAt (fun z => M.rowRatio F.index z 1 x v) F.parameter.val := by
    simp only [rowRatio,symRatio_apply]
    have r (w) : ContinuousAt (fun z => twoSlot (A z 0) v w) F.parameter.val :=
      ((ContinuousAlternatingMap.apply ℝ C2 ℝ ![v,w]).contDiff.contDiffAt.comp _ (sm 0)).continuousAt
    exact (bracket_continuous (x:=fun _ => x) (w:=fun z => twoSlot (A z 0) v) (sm 1)
      (fun _ => continuousAt_const) r).div (pf_smoothAt (sm 0)).continuousAt
      (M.block_pos _ _ 0).ne'
  simp only [adjointQ_alt]
  exact bracket_continuous (x:=fun z => M.rowRatio F.index z 1 x) (w:=fun _ => x) (sm 2)
    t (fun _ => continuousAt_const)

theorem adjointQ_zero (M : IndependentMarking) (i : ChartIndex) (p : C2) :
    M.adjointQ i p 0 = 0 := by simp [adjointQ,ratioEnergy]

theorem adjointQ_overlap (M : IndependentMarking) {y : Resolved} (F G : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) (hg : y ∈ G.index.active M.atlas.S)
    {x : ChartDual} (hx : x ≠ 0) :
    0 < M.adjointQ F.index F.parameter.val x ↔ 0 < M.adjointQ G.index G.parameter.val x := by
  let D := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have pos (i : ChartIndex) : 0 < Complex.normSq i.areaCoefficient :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (fun h => area_nonzero i (by rw [←h,mul_zero]))
  have dp : 0 < D.toLinearMap.det :=
    pos_of_mul_pos_left ((pos F.index).trans_eq (area_jacobian F G)) (pos G.index).le
  have e := M.adjointQ_chart F G hf hg x
  have nx : x.comp D ≠ 0 := by
    intro z
    change M.adjointQ F.index F.parameter.val (x.comp D) =
      D.toLinearMap.det * M.adjointQ G.index G.parameter.val x at e
    rw [z,M.adjointQ_zero] at e
    exact mul_ne_zero dp.ne' (M.adjointQ_ne _ _ hx) e.symm
  rw [M.adjointQ_sign F.index F.parameter.val hx nx,e,mul_pos_iff_of_pos_left dp]

theorem adjointQ_global_sign (M : IndependentMarking) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ y : Resolved, ∀ x : ChartDual, x ≠ 0 →
      let F := M.atlas.frame y
      0 < σ * M.adjointQ F.index F.parameter.val x := by
  obtain ⟨v,hv⟩ := exists_ne (0:ChartDual)
  let P (y : Resolved) := 0 < M.adjointQ (M.atlas.frame y).index (M.atlas.frame y).parameter.val v
  have loc (y : Resolved) : ∀ᶠ z in 𝓝 y, P y ↔ P z := by
    let F := M.atlas.frame y
    have ct : ContinuousAt (fun z => M.adjointQ F.index (F.chart z) v) y := by
      have h := M.adjointQ_local F v
      rw [←F.value] at h
      exact h.comp (F.chart.continuousAt F.in_source)
    have sg : ∀ᶠ z in 𝓝 y, P y ↔ 0 < M.adjointQ F.index (F.chart z) v := by
      have nz : M.adjointQ F.index (F.chart y) v ≠ 0 := by
        rw [F.value]; exact M.adjointQ_ne _ _ hv
      change ∀ᶠ z in 𝓝 y, 0 < M.adjointQ F.index F.parameter.val v ↔ _
      rw [←F.value]
      rcases nz.lt_or_gt with hn | hp
      · filter_upwards [ct.eventually_lt continuousAt_const hn] with t ht
        exact iff_of_false (not_lt.mpr hn.le) (not_lt.mpr ht.le)
      filter_upwards [continuousAt_const.eventually_lt ct hp] with t ht
      exact iff_of_true hp ht
    let : Nonempty F.index.domain := ⟨F.parameter⟩
    filter_upwards [sg,F.chart.open_source.mem_nhds F.in_source,
      (F.index.active_open _).mem_nhds (M.atlas.frame_active y)] with z hz hs ha
    obtain ⟨p,hp⟩ := F.index.source_rep hs
    let G : SurfaceFrame z := ⟨F.index,p,hp⟩
    rw [show F.chart z = G.parameter.val from G.value] at hz
    exact hz.trans (M.adjointQ_overlap G (M.atlas.frame z) ha (M.atlas.frame_active z) hv)
  obtain ⟨o⟩ := (inferInstance : Nonempty Resolved)
  have same (y : Resolved) : P o ↔ P y := isPreconnected_univ.induction₂
    (fun u w => P u ↔ P w) (fun z _ => by simpa using loc z)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_univ o) (mem_univ y)
  by_cases h : P o
  · refine ⟨1,Or.inl rfl,?_⟩
    intro y w hw F
    rw [one_mul]
    exact (M.adjointQ_sign _ _ hv hw).mp ((same y).mp h)
  refine ⟨-1,Or.inr rfl,?_⟩
  intro y w hw F
  rw [neg_one_mul,neg_pos]
  exact lt_of_le_of_ne (not_lt.mp (fun e => h ((same y).mpr
    ((M.adjointQ_sign _ _ hv hw).mpr e)))) (M.adjointQ_ne _ _ hw)
end Ricci5.Kummer.Forms.IndependentMarking
