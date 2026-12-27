import Ricci5.KummerTorusWeightLimit
import Ricci5.KummerWeightedPatches

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Coefficients of a genuine Kummer covector in translated flat windows.
On the oriented torus cover the change of two such coordinates is a translation. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.FibreWeight
open Hopf CanonicalForm CapMetric HodgeAffine

def torusPoint (t : Torus) (x : Source) : Torus := t+wrap x

@[simp] theorem torusPoint_zero (t : Torus) : torusPoint t 0=t := by simp [torusPoint]

theorem torusPoint_add (t : Torus) (x z : Source) :
    torusPoint (torusPoint t x) z=torusPoint t (x+z) := by
  simp [torusPoint,FlatHodge.wrap_add,add_assoc]

theorem torusPoint_continuous (t : Torus) : Continuous (torusPoint t) :=
  continuous_const.add continuous_wrap

theorem torusPoint_open (t : Torus) : IsOpenMap (torusPoint t) :=
  (isOpenMap_add_left t).comp wrap_open

theorem torusPoint_nhds (t : Torus) :
    Filter.map (torusPoint t) (𝓝 0) = 𝓝 t := by
  simpa only [torusPoint_zero] using (torusPoint_open t).map_nhds_eq
    ((torusPoint_continuous t).continuousAt (x:=0))

theorem periods_complexCoordinates (x : Source) : periods (complexCoordinates x)=wrap x := by
  change wrap (pair (first x) (second x))=wrap x
  rw [pair_first_second]

private theorem translated_param (t : Torus) (z : C2) (f : windowDomain t)
    (g : windowDomain (t+periods z)) (eq : g.val=f.val-z) :
    windowParam t f=windowParam (t+periods z) g := by
  apply eq_of_regular_blowdown (x:=windowParam t f) (y:=windowParam (t+periods z) g) (window_regular t f)
  change quotientPoint (t+periods f.val)=quotientPoint ((t+periods z)+periods g.val)
  rw [eq,map_sub]
  congr 1
  abel

/-- Both coordinate representatives evaluate the same covector against the
same tangent vector. This also identifies their germs at nonzero displacements. -/
theorem torusCoeffs_translated (u : OneForm) (t : Torus) {z : C2} (hz : z∈windowDomain t) :
    torusCoeffs u (t+periods z)=representative u (.window t) z := by
  let t' := t+periods z
  let i := ChartIndex.window t
  let j := ChartIndex.window t'
  let f : windowDomain t := ⟨z,hz⟩
  let g : windowDomain t' := ⟨0,window_origin (window_regular t f)⟩
  letI : Nonempty i.domain := ⟨f⟩
  letI : Nonempty j.domain := ⟨g⟩
  let y := windowParam t f
  have atY : windowParam t' g=y := (translated_param t z f g (by change 0=z-z; simp)).symm
  let F : SurfaceFrame y := i.atParam f
  let G : SurfaceFrame y := ⟨j,g,atY⟩
  have near : ∀ᶠ v : C2 in 𝓝 z, v-z∈j.domain :=
    (j.domain_open.preimage (continuous_id.sub continuous_const)).mem_nhds
      (show z-z∈j.domain by rw [sub_self]; exact g.property)
  have germ : (j.chart ∘ i.chart.symm) =ᶠ[𝓝 z] (fun v => v-z) := by
    filter_upwards [i.domain_open.mem_nhds f.property,near] with v hi hj
    let v₁ : i.domain := ⟨v,hi⟩
    let v₂ : j.domain := ⟨v-z,hj⟩
    have same : i.param v₁=j.param v₂ := translated_param t z v₁ v₂ rfl
    change j.chart (i.chart.symm v₁.val)=v₂.val
    rw [i.chart_symm_param,same,j.chart_param]
  have de (v : C2) : fderiv ℂ (G.chart ∘ F.chart.symm) f.val v=v := by
    rw [show fderiv ℂ (G.chart ∘ F.chart.symm) f.val=_ from germ.fderiv_eq (𝕜:=ℂ)]
    have H : HasFDerivAt (fun v : C2 => v-z) (ContinuousLinearMap.id ℂ C2) z :=
      (hasFDerivAt_id (𝕜:=ℂ) z).sub_const z
    rw [H.fderiv]; rfl
  have eqn (v : C2) : covPair (torusCoeffs u t') v=covPair (representative u i z) v := by
    have H := chart_change F G (u y) v
    rw [show F.parameter.val=f.val from rfl,de,←representative_frame u G,←representative_frame u F] at H
    exact H
  exact Prod.ext (by simpa [covPair] using eqn (1,0)) (by simpa [covPair] using eqn (0,1))

theorem windowReal_at_torusPoint (t : Torus) (u : OneForm) (j : Fin 4) (x : Source)
    (hx : complexCoordinates x∈windowDomain t) :
    windowReal t u j x=coneComponent (torusCoeffs u (torusPoint t x)) j := by
  have eq := torusCoeffs_translated u t hx
  rw [periods_complexCoordinates] at eq
  exact congrArg (fun v => coneComponent v j) eq.symm

theorem torusPoint_regular (t : Torus) {x : Source} (hx : complexCoordinates x ∈ windowDomain t) :
    torusPoint t x ∉ range halfPeriod := by
  have H := window_regular t ⟨complexCoordinates x,hx⟩
  change quotientPoint (t+periods (complexCoordinates x))∈regular at H
  rw [periods_complexCoordinates] at H
  rintro ⟨b,eq⟩
  exact H ⟨b,congrArg quotientPoint eq⟩

end Ricci5.Kummer.FibreWeight
