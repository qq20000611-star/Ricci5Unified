import Ricci5.KummerOrbitExceptionalPatch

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

open QuatCalc
variable {S : Set C2} {W V' : C2 → Two}

theorem DistributionClosed.congr (h : DistributionClosed S W)
    (e : W =ᵐ[windowHaar.restrict S] V') : DistributionClosed S V' := by
  intro φ hs sub a b c
  have eq (v d f) : testRate S V' φ v d f = testRate S W φ v d f := by
    apply integral_congr_ae
    filter_upwards [e] with x hx
    simp only [alt,hx]
  rw [eq,eq,eq]
  exact h φ hs sub a b c

def cyclicRate (W : C2 → Two) (a b c x : C2) :=
  rate (alt W) x a b c - rate (alt W) x b a c + rate (alt W) x c a b

theorem DistributionClosed.cyclicRate_zero (h : DistributionClosed S W)
    (hk : IsCompact S) (sm : ∀ x ∈ S, ContDiffAt ℝ 2 W x) (a b c : C2) :
    EqOn (cyclicRate W a b c) (fun _ => 0) (interior S) := by
  have ct (v d f) : ContinuousOn (fun x => rate (alt W) x v d f) S := by
    intro x hx
    exact (((entry_regular (sm x hx) d f).fderiv_right (m:=1) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have co : ContinuousOn (cyclicRate W a b c) S := ((ct a b c).sub (ct b a c)).add (ct c a b)
  have li : LocallyIntegrableOn (cyclicRate W a b c) (interior S) windowHaar :=
    ((co.integrableOn_compact hk).mono_set interior_subset).locallyIntegrableOn
  apply Measure.eqOn_open_of_ae_eq (μ:=windowHaar) _ isOpen_interior (co.mono interior_subset) continuousOn_const
  apply (ae_restrict_iff' isOpen_interior.measurableSet).mpr
  apply isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero li
  intro φ hs _ sub
  have ss := sub.trans interior_subset
  have p := testRate_parts hk sm hs ss
  have e := h φ hs ss a b c
  rw [(p a b c).2,(p b a c).2,(p c a b).2,neg_sub_neg,←neg_sub,←neg_add,
    ←integral_sub (p a b c).1 (p b a c).1] at e
  have it : IntegrableOn (fun x => rate (alt W) x a b c * φ x - rate (alt W) x b a c * φ x)
      S windowHaar := (p a b c).1.sub (p b a c).1
  rw [←integral_add it (p c a b).1,neg_eq_zero] at e
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S) (fun x hx => by
    rw [show φ x = 0 from (notMem_tsupport_iff_eventuallyEq.mp (mt (@ss x) hx)).eq_of_nhds,zero_smul])]
  simpa only [cyclicRate,smul_eq_mul,mul_comm (φ _),sub_mul,add_mul] using e

theorem DistributionClosed.classical (h : DistributionClosed S W)
    (hk : IsCompact S) (sm : ∀ x ∈ S, ContDiffAt ℝ 2 W x) {x : C2}
    (hx : x ∈ interior S) : Mode.ClosedTwoAt W x := by
  have d := sm x (interior_subset hx)
  refine ⟨d,?_⟩
  ext z
  let a := z 0
  let b := z 1
  let c := z 2
  have u : (0:Fin 3).removeNth ![a,b,c]=![b,c] := by funext j; fin_cases j <;> rfl
  have v : (1:Fin 3).removeNth ![a,b,c]=![a,c] := by funext j; fin_cases j <;> rfl
  have w : (2:Fin 3).removeNth ![a,b,c]=![a,b] := by funext j; fin_cases j <;> rfl
  rw [show z = ![a,b,c] by funext j; fin_cases j <;> rfl,
    extDeriv_apply (d.differentiableAt (by norm_num)),Fin.sum_univ_three]
  simpa [u,v,w,sub_eq_add_neg] using! h.cyclicRate_zero hk sm a b c hx

theorem WeakPatch.kernel_of_regular {B : C2 → ChartTriple} {Γ : C2 → Connection}
    (h : WeakPatch S W) (hk : IsCompact S) (d : ∀ x ∈ S, Mode.ChartData B Γ x)
    (orth : ∀ x ∈ S, WedgeNormal (B x) (W x))
    (e : W =ᵐ[windowHaar.restrict S] V') (sm : ∀ x ∈ S, ContDiffAt ℝ 2 V' x)
    {x : C2} (hx : x ∈ interior S) : Mode.KernelAt B Γ V' x := by
  have normal (y) (hy : y ∈ interior S) : WedgeNormal (B y) (V' y) := by
    intro j
    have c : ContinuousOn (fun z => formPfCross (B z j) (V' z)) (interior S) := by
      intro z hz
      have m := interior_subset hz
      exact (cross_continuous.continuousAt.comp
        (((d z m).closed j).1.continuousAt.prodMk_nhds (sm z m).continuousAt)).continuousWithinAt
    apply Measure.eqOn_open_of_ae_eq (μ:=windowHaar) _ isOpen_interior c
      (continuousOn_const (c:=(0:ℝ))) hy
    apply ae_restrict_of_ae_restrict_of_subset interior_subset
    filter_upwards [ae_restrict_mem hk.measurableSet,e] with z hz ez
    rw [←ez]
    exact orth z hz j
  apply Mode.kernel_of_closed
  refine ⟨?_,sm x (interior_subset hx)⟩
  filter_upwards [isOpen_interior.eventually_mem hx] with z hz
  have data := d z (interior_subset hz)
  have cl := (h.2.congr e).classical hk sm hz
  exact ⟨data.patch,data.sign,normal z hz,cl.1.differentiableAt (by simp),cl.2⟩

end Ricci5.Kummer.Forms.IndependentMarking
