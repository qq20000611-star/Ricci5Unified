import Ricci5.EguchiHansonBoltExtension

/-! Boundary traces depend on the interior restriction only. A singular
Euler frame at the poles can assign spurious values on the boundary.
The smooth lift is used exclusively to compute one-sided limits. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a S : ℝ}

variable {V W : VField}

theorem Balanced.congr {l : ℝ} (hl : 0<l) {f g : ℝ → ℝ} (h : Balanced l f)
    (e : EqOn f g (Ioo 0 l)) : Balanced l g := by
  obtain ⟨c,hf,hg⟩ := h
  have u : f=ᶠ[𝓝[Ioo 0 l] 0]g := by
    filter_upwards [self_mem_nhdsWithin] with _ hx; exact e hx
  have v : f=ᶠ[𝓝[Ioo 0 l] l]g := by
    filter_upwards [self_mem_nhdsWithin] with _ hx; exact e hx
  rw [nhdsWithin_Ioo_eq_nhdsGT hl] at u
  rw [nhdsWithin_Ioo_eq_nhdsLT hl] at v
  exact ⟨c,hf.congr' u,hg.congr' v⟩

theorem BoxTrace.congr {F G : BoxField} (t : BoxTrace a F)
    (e : ∀ i, EqOn (F i) (G i) (regularBox a)) : BoxTrace a G := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y m
    apply (t.bolt y m).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact e 0 (show (r,y)∈regularBox a from ⟨hr,m⟩)
  · intro y m
    apply (t.far y m).congr'
    filter_upwards [eventually_gt_atTop a] with r hr
    exact e 0 (show (r,y)∈regularBox a from ⟨hr,m⟩)
  · intro r hr p hp q hq
    exact (t.pole r hr p hp q hq).congr Real.pi_pos
      (fun b hb => e 1 (show (r,b,p,q)∈regularBox a from ⟨hr,hb,hp,hq⟩))
  · intro r hr b hb q hq
    exact (t.phi r hr b hb q hq).congr (by positivity)
      (fun p hp => e 2 (show (r,b,p,q)∈regularBox a from ⟨hr,hb,hp,hq⟩))
  · intro r hr b hb p hp
    exact (t.psi r hr b hb p hp).congr (by positivity)
      (fun q hq => e 3 (show (r,b,p,q)∈regularBox a from ⟨hr,hb,hp,hq⟩))

structure NormalFlux (a : ℝ) (V : VField) where
  lift : VField
  diff : ∀ i, ContDiff ℝ 1 (fun z => lift z i)
  represents : AgreesOnBox a V lift
  phi : ∀ s>0, ∀ t∈Polar, ∀ q∈Az,
    angularField lift s t (2*Real.pi) q=angularField lift s t 0 q
  psi : ∀ s>0, ∀ t∈Polar, ∀ p∈Az,
    angularField lift s t p (2*Real.pi)=angularField lift s t p 0

def fromNormal (a : ℝ) (W : VField) (p : Space4) := W ![normalS a (p 0),p 1,p 2,p 3]

theorem NormalFlux.from_cont (f : NormalFlux a V) : Continuous (fromNormal a f.lift) := by
  have c : Continuous f.lift := continuous_pi (fun i => (f.diff i).continuous)
  apply c.comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [normalS] <;> fun_prop

theorem NormalFlux.raw (f : NormalFlux a V) : RawTraces a (fromNormal a f.lift) := by
  have c : Continuous (fun y : EulerShell => fromNormal a f.lift (coords y)) :=
    f.from_cont.comp coords_cont
  refine ⟨?_,?_,?_,?_⟩
  · intro z _
    let g (r : ℝ) := |fromNormal a f.lift (coords (r,z)) 0|
    have d : Continuous g := ((continuous_apply 0).comp
      (c.comp (continuous_id.prodMk continuous_const))).abs
    refine ⟨g a+1,?_⟩
    exact ((d.continuousWithinAt (s:=Ioi a) (x:=a)).tendsto.eventually (gt_mem_nhds (lt_add_one (g a)))).mono
      fun _ hx => le_of_lt hx
  · intro r _ p _ q _
    exact (c.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
  · intro r hr t ht q hq
    refine ⟨(c.comp (continuous_const.prodMk (continuous_const.prodMk
      (continuous_id.prodMk continuous_const)))).continuousOn,?_⟩
    exact f.phi _ (normalS_pos hr) t ht q hq
  · intro r hr t ht p hp
    refine ⟨(c.comp (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)))).continuousOn,?_⟩
    exact f.psi _ (normalS_pos hr) t ht p hp

end Ricci5.EguchiHanson.AngularForms.FrameJet
