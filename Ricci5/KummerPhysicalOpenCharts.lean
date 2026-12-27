import Ricci5.KummerPatchQuadraticRows
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Convex

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Each admissible physical chart is genuinely one-to-one on its open
coordinate ball. In an annulus the two lifts are opposite; convexity and
the nonzero leading coordinate exclude their simultaneous occurrence. -/
noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration FibreWeight HodgeAffine

private theorem encode_eq_or_neg (s : Bool) {u v : C2} (hu : lead s u≠0) (hv : lead s v≠0)
    (eqn : encodeFlat s u=encodeFlat s v) : u=v ∨ u= -v := by
  have hs := congrArg Prod.snd eqn
  have hd := congrArg Prod.fst eqn
  change lead s u^2=lead s v^2 at hs
  change other s u/lead s u=other s v/lead s v at hd
  have cross := (div_eq_div_iff hu hv).mp hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with same|opp
  · left
    have o : other s u=other s v := by rw [same] at cross; exact mul_right_cancel₀ hv cross
    cases s <;> apply Prod.ext <;> first | exact same | exact o
  · right
    have o : other s u= -other s v := by
      rw [opp,mul_neg,←neg_mul] at cross
      exact mul_right_cancel₀ hv cross
    cases s <;> apply Prod.ext <;> first | exact opp | exact o

private theorem frame_bijective {F : Frame} (b : F.base≠0) (f : F.fibre≠0) : Bijective F.tangent := by
  constructor
  · intro v w e
    have u := congrArg Prod.fst e
    have t := congrArg Prod.snd e
    simp only [Frame.tangent_apply] at u t
    have one := mul_left_cancel₀ b u
    rw [one] at t
    exact Prod.ext one (mul_left_cancel₀ f (add_left_cancel t))
  · intro w
    let v := w.1/F.base
    refine ⟨(v,(w.2-F.shear*v)/F.fibre),?_⟩
    apply Prod.ext <;> simp [Frame.tangent_apply,v,field]

private theorem wide_bijective : Bijective wide.tangent := frame_bijective (by norm_num [wide]) (by norm_num [wide])
private theorem dil_bijective (P : BackgroundScale) : Bijective (dilationFrame P.a).tangent := by
  apply frame_bijective (by norm_num [dilationFrame])
  change ((P.a^2:ℝ):ℂ)≠0
  exact_mod_cast pow_ne_zero 2 P.ha.ne'

def physicalMap (P : BackgroundScale) (c : LocalPatch) (x : E) := patchCoordinates P c (ordinaryMap x)

theorem physical_injOn {P : BackgroundScale} {c : LocalPatch} {h : ℝ} (ok : Admissible P h c) :
    InjOn (physicalMap P c) (ball (0:E) h) := by
  intro x hx y hy eqn
  cases c with
  | window t => exact ordinaryMap.injective eqn
  | core b s p =>
    have q := (dil_bijective P).injective eqn
    have u := add_left_cancel q
    have v := congrArg (CenteredCap.back p) u
    simp only [CenteredCap.back_tangent] at v
    exact ordinaryMap.injective (wide_bijective.injective v)
  | shell b s r p =>
    let A (z : E) := r • (p+ordinaryMap z)
    have pos := (P.ha.trans_le ok.1).ne'
    have reg {z : E} (hz : z∈ball (0:E) h) : lead s (A z)≠0 := shell_lead ok (ball_subset_closedBall hz)
    rcases encode_eq_or_neg s (reg hx) (reg hy) eqn with same|opp
    · exact ordinaryMap.injective (add_left_cancel ((smul_right_injective C2 pos) same))
    · have mid : midpoint ℝ x y∈ball (0:E) h := (convex_ball (0:E) h).midpoint_mem hx hy
      have val : A (midpoint ℝ x y)=midpoint ℝ (A x) (A y) := by
        simp only [A,midpoint_eq_smul_add,map_smul,map_add]
        simp only [invOf_eq_inv]
        module
      rw [opp] at val
      have vanish : A (midpoint ℝ x y)=0 := by simpa [midpoint_eq_smul_add] using val
      have avoid := reg mid
      rw [vanish] at avoid
      cases s <;> exact (avoid rfl).elim

theorem patch_derivative_surjective {P : BackgroundScale} {c : LocalPatch} {h : ℝ}
    (ok : Admissible P h c) {x : E} (hx : x∈closedBall (0:E) h) :
    Surjective (fderiv ℂ (patchCoordinates P c) (ordinaryMap x)) := by
  cases c with
  | window t =>
    change Surjective (fderiv ℂ id (ordinaryMap x)); rw [fderiv_id]; exact surjective_id
  | core b s p =>
    rw [(core_map_deriv P b s p (ordinaryMap x)).fderiv]
    exact (dil_bijective P).surjective.comp ((RightInverse.surjective (CenteredCap.tangent_back p)).comp wide_bijective.surjective)
  | shell b s r p =>
    let u := r • (p+ordinaryMap x)
    have reg := shell_lead ok hx
    have der := ((encode_analytic s reg).differentiableAt (by simp)).hasFDerivAt.comp
      (ordinaryMap x) (scaled_add_deriv r p (ordinaryMap x))
    change HasFDerivAt (patchCoordinates P (.shell b s r p)) _ (ordinaryMap x) at der
    rw [der.fderiv]
    apply (encode_surjective s reg).comp
    have pos : (r:ℂ)≠0 := by exact_mod_cast (P.ha.trans_le ok.1).ne'
    intro v
    refine ⟨(r:ℂ)⁻¹ • v,?_⟩
    change (r:ℂ) • ((r:ℂ)⁻¹ • v)=v
    rw [smul_smul,mul_inv_cancel₀ pos,one_smul]

theorem physical_nhds {P : BackgroundScale} {h : ℝ} {c : LocalPatch} (ok : Admissible P h c)
    {x : E} (hx : x∈closedBall (0:E) h) : map (physicalMap P c) (𝓝 x)=𝓝 (physicalMap P c x) := by
  have smooth := patchCoordinates_analytic ok hx
  have strict := smooth.hasStrictFDerivAt (by norm_num)
  change map (patchCoordinates P c ∘ ordinaryMap) (𝓝 x)=_
  have nm : map ordinaryMap (𝓝 x)=𝓝 (ordinaryMap x) := ordinaryMap.toHomeomorph.map_nhds_eq x
  rw [←Filter.map_map,nm]
  exact strict.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr (patch_derivative_surjective ok hx))

private def openRestriction {A B : Type*} [Nonempty A] [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) {S : Set A} (hs : IsOpen S) (inj : InjOn f S)
    (neighborhood : ∀ x∈S, map f (𝓝 x)=𝓝 (f x)) : OpenPartialHomeomorph A B :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (inj.toPartialEquiv f S)
    (fun x hx => (show ContinuousAt f x from (neighborhood x hx).le).continuousWithinAt)
    (isOpenMap_iff_nhds_le.mpr fun x => by
      change ↥S at x
      change 𝓝 (f x.val)≤map (f ∘ ((↑) : S → A)) (𝓝 x)
      rw [←Filter.map_map,map_nhds_subtype_val,hs.nhdsWithin_eq x.property,neighborhood x x.property])
    hs

def physicalLocalChart {P : BackgroundScale} {h : ℝ} {c : LocalPatch} (ok : Admissible P h c) :
    OpenPartialHomeomorph E C2 :=
  openRestriction _ isOpen_ball (physical_injOn ok) (fun _ hx => physical_nhds ok (ball_subset_closedBall hx))

theorem physical_chart_lifts {P : BackgroundScale} {h : ℝ} {c : LocalPatch} (ok : Admissible P h c)
    (hh : 0<h) : ∃ e : OpenPartialHomeomorph E Resolved, e.source=ball (0:E) h ∧
    ∀ x∈closedBall (0:E) h, AtCoordinate P (e x) x c := by
  let i := patchIndex c
  have reps (x : E) (hx : x∈closedBall (0:E) h) :
      ∃ p : i.domain, p.val=physicalMap P c x ∧ AtCoordinate P (i.param p) x c := by
    obtain ⟨y,coord,_⟩ := scalar_row_sample P 0 (f:=fun _ => 0) contMDiff_const ok hx
    obtain ⟨p,hit,val,_⟩ := param_of_coordinate ok hx coord
    exact ⟨p,val.symm,hit.symm ▸ coord⟩
  obtain ⟨z,_,_⟩ := reps 0 (mem_closedBall_self hh.le)
  letI : Nonempty i.domain := ⟨z⟩
  let e := (physicalLocalChart ok).trans i.chart.symm
  refine ⟨e,?_,?_⟩
  · ext x
    change (x∈ball (0:E) h ∧ physicalMap P c x∈i.chart.target) ↔ _
    refine ⟨And.left,fun hx => ⟨hx,?_⟩⟩
    obtain ⟨p,hit,_⟩ := reps x (ball_subset_closedBall hx)
    rw [i.chart_target,←hit]; exact p.property
  · intro x hx
    obtain ⟨p,hit,atp⟩ := reps x hx
    change AtCoordinate P (i.chart.symm (physicalMap P c x)) x c
    rwa [←hit,i.chart_symm_param]

end Ricci5.Kummer.Variational
