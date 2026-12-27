import Ricci5.KummerOrbitClusterTransport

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


variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {B : ι → C2 → E} {Z : ι → C2 → F}

def CompactJets (B : ι → C2 → E) (k : ℕ) : Prop :=
  ∀ (v : ℕ → ι) {x : C2}, x ∈ modeBall → ∀ z : ℕ → C2, Tendsto z atTop (𝓝 x) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ JetCluster k (B ∘ v ∘ ψ) (z ∘ ψ)

theorem JetCluster.subseq {f : ℕ → E → F} {z : ℕ → E} (h : JetCluster k f z)
    {ψ : ℕ → ℕ} (m : StrictMono ψ) : JetCluster k (f ∘ ψ) (z ∘ ψ) := by
  obtain ⟨L,t⟩ := h.jets
  exact ⟨m.tendsto_atTop.eventually h.source,L,fun i hi => (t i hi).comp m.tendsto_atTop⟩

theorem CompactJets.prod (h : CompactJets B k) (a : CompactJets Z k) :
    CompactJets (fun i x => (B i x,Z i x)) k := by
  intro v x hx z hz
  obtain ⟨φ,m,p⟩ := h v hx z hz
  obtain ⟨ψ,n,q⟩ := a (v ∘ φ) hx (z ∘ φ) (hz.comp m.tendsto_atTop)
  exact ⟨φ ∘ ψ,m.comp n,(p.subseq n).prod q⟩

theorem CompactJets.post (h : CompactJets B k) {g : E → F} (sm : ContDiff ℝ ∞ g) :
    CompactJets (fun i x => g (B i x)) k := by
  intro v x hx z hz
  obtain ⟨φ,m,p⟩ := h v hx z hz
  obtain ⟨y,t⟩ := p.value
  refine ⟨φ,m,JetCluster.comp (f:=B ∘ v ∘ φ) (p:=fun _ => g) ?_ p⟩
  exact JetCluster.fixed (sm.contDiffAt.of_le (by simp)) t

theorem CompactJets.congr {Y : ι → C2 → E} (h : CompactJets B k)
    (eq : ∀ i, EqOn (Y i) (B i) modeBall) : CompactJets Y k := by
  intro v x hx z hz
  obtain ⟨φ,m,p⟩ := h v hx z hz
  refine ⟨φ,m,p.congr ?_⟩
  filter_upwards [(hz.comp m.tendsto_atTop).eventually (isOpen_ball.mem_nhds hx)] with n hn
  exact (eq _).eventuallyEq_of_mem (isOpen_ball.mem_nhds hn)

theorem CompactJets.sup (h : CompactJets B k)
    (sm : ∀ i, ContDiffOn ℝ ∞ (B i) modeBall) : UniformJetSup B k :=
  uniform_of_cluster sm h

theorem CompactJets.slice [TopologicalSpace ι] [CompactSpace ι] [FirstCountableTopology ι]
    {u : ι → E} (cu : Continuous u) {f : E × C2 → F}
    (sm : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ f (u i,x)) :
    CompactJets (fun i y => f (u i,y)) k := by
  intro v x hx z hz
  obtain ⟨i,φ,m,t⟩ := CompactSpace.tendsto_subseq v
  have hv := cu.continuousAt.tendsto.comp t
  have c : JetAlong k (fun n (_ : C2) => u (v (φ n))) (fun _ => u i) (z ∘ φ) x := by
    refine ⟨contDiffAt_const,Eventually.of_forall fun _ => contDiffAt_const,?_⟩
    intro j _
    cases j with
    | zero => exact ((continuousMultilinearCurryFin0 ℝ C2 E).symm.continuous.tendsto _).comp hv
    | succ j => simp only [iteratedFDeriv_succ_const]; exact tendsto_const_nhds
  have a := c.prod (JetAlong.fixed contDiffAt_id (hz.comp m.tendsto_atTop))
  have q := JetAlong.comp (f:=fun n y => (u (v (φ n)),y)) (g:=fun y => (u i,y))
    (JetAlong.fixed ((sm i x hx).of_le (m:=↑k) (by simp)) a.value) a
  exact ⟨φ,m,q.source,ftaylorSeries ℝ (fun y => f (u i,y)) x,q.jets⟩

set_option synthInstance.maxHeartbeats 500000
local instance instBoundedSlicesTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {W X : Labels × C2 → ChartTriple} {U : ι → Labels} {V : ι → Labels × C2}
  [TopologicalSpace ι] [CompactSpace ι] [FirstCountableTopology ι]

theorem compact_background (cu : Continuous U) (cv : Continuous V)
    (sw : ∀ i x, ContDiffAt ℝ ∞ W (U i,x)) :
    CompactJets (fun i x => W (U i,x)) k ∧ CompactJets (fun i x => fderiv ℝ W (U i,x) (V i)) k := by
  refine ⟨CompactJets.slice (f:=W) cu (fun i x _ => sw i x),?_⟩
  let g := fun p : (Labels × (Labels × C2)) × C2 => fderiv ℝ W (p.1.1,p.2) p.1.2
  apply CompactJets.slice (f:=g) (cu.prodMk cv)
  intro i x _
  have t := (sw i x).fderiv_right (m:=∞) (by simp)
  have a : ContDiffAt ℝ ∞ (fun p : (Labels × (Labels × C2)) × C2 => (p.1.1,p.2)) ((U i,V i),x) := by fun_prop
  have d : ContDiffAt ℝ ∞ (fun p : (Labels × (Labels × C2)) × C2 => p.1.2) ((U i,V i),x) := by fun_prop
  exact (t.comp ((U i,V i),x) a).clm_apply d

theorem compact_tangent_gain (cu : Continuous U) (cv : Continuous V)
    (e : ∀ i, SpatialEquation W X (U i)) (s : ∀ i, SmoothSlice X (U i))
    (weak : ∀ i, ∀ p : Labels, ∀ S : Set C2, IsCompact S → S ⊆ modeBall →
      ∀ j, WeakPatch S (fun x => fderiv ℝ X (U i,x) (p,0) j))
    (jets : SliceJets (fun i x => X (U i,x)))
    (cp : CompactJets (fun i x => X (U i,x)) k)
    (base : UniformMass (fun i x => fderiv ℝ X (U i,x) (V i)) 0) :
    UniformMass (fun i x => fderiv ℝ X (U i,x) (V i)) k := by
  let P := fun i x => coupledSymbol (W (U i,x)) (X (U i,x))
  let Y := fun i x => fderiv ℝ X (U i,x) (V i)
  obtain ⟨w,v⟩ := background_slice_jets (W:=W) cu cv (fun i => (e i).sw)
  obtain ⟨coef,_⟩ := SliceJets.coupled (Y:=Y) w jets v (fun i x hx => (e i).eq x hx (V i))
  have reg (i : ι) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (P i) x := by
    have a := ((SmoothSlice.of_smooth (F:=W) (u:=U i) (e i).sw).smooth).contDiffAt (isOpen_ball.mem_nhds hx)
    have b := (s i).smooth.contDiffAt (isOpen_ball.mem_nhds hx)
    have t := (coupledSymbol_smooth.contDiffAt (x:=(W (U i,x),X (U i,x)))).comp x (a.prodMk b)
    exact t
  have sys : InteriorSystem P Y := InteriorSystem.of_compact reg
    (fun i => (e i).closed_tangent (s i) (weak i) (V i)) (fun i => (e i).neg) coef.triple
  have ss (i : ι) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (applyTriple (P i) (Y i)) x :=
    applyTriple_reg (reg i x hx) ((sys.closed i).reg x hx)
  obtain ⟨cw,cv'⟩ := compact_background (k:=k) (W:=W) cu cv (fun i => (e i).sw)
  have pc : CompactJets P k := (cw.prod cp).post coupledSymbol_smooth
  have sc : CompactJets (fun i => applyTriple (P i) (Y i)) k :=
    (((cw.prod cp).prod cv').post tangentRhs_smooth).congr
      (fun i x hx => tangentRhs_eq ((e i).eq x hx (V i)))
  exact sys.linear base ((sc.sup (fun i x hx => (ss i x hx).contDiffWithinAt)).mass ss)
    (pc.sup (fun i x hx => (reg i x hx).contDiffWithinAt))

end Ricci5.Kummer.Forms.IndependentMarking
