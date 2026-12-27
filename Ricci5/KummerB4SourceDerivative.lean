import Ricci5.KummerB4SourceBounds
import Ricci5.KummerB4Tangent
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # A classical derivative of the regular source and its weighted Hölder estimate -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {I : Type*} {d : Grid I} {ε t : I → ℝ}

variable (a : Frame V ι) (x y : V) (f : Form V) (b : Sharp V)
    {h v : Points I → Jet V} {k : Points I → ℝ} {r s : Points I → Sharp V}
def dataVariation (v : Jet V) (r : Sharp V) : Coeff V :=
  (0,0,v.val,derivInv r v.val,0)
def sourceVariation (h v : Jet V) (k : ℝ) (r : Sharp V) :=
  tangent (sourcePart a x y) (regularData f b h k r,dataVariation v r)
    ((k-1,h),(0,v))

theorem regular_derivative {H : ℝ → Jet V} {R : ℝ → Sharp V}
    {L : Jet V} {t : ℝ} (k : ℝ) (e : HasDerivAt H L t)
    (q : ∀ᶠ s in 𝓝 t, DualAt (f+(H s).val) (R s)) :
    HasDerivAt (fun s => regularQ a f b (H s) k (R s) x y)
      (sourceVariation a x y f b (H t) L k (R t)) t := by
  have j : HasDerivAt (fun s => (H s).val) L.val t :=
    (ContinuousLinearMap.fst ℝ (Form V) (Tri V ℝ × Quad V ℝ)).hasFDerivAt.comp_hasDerivAt t e
  have p := j.const_add f
  have dr := dual_deriv q p
  have s : HasDerivAt (fun u => regularData f b (H u) k (R u))
      (dataVariation L (R t)) t :=
    (hasDerivAt_const t (Jet.const f)).prodMk
      ((hasDerivAt_const t b).prodMk (p.prodMk (dr.prodMk (hasDerivAt_const t k))))
  let u := fun i => (regularData f b (H i) k (R i),((k-1,H i) : RegArg V))
  have v : HasDerivAt u (dataVariation L (R t),((0,L) : RegArg V)) t :=
    s.prodMk ((hasDerivAt_const t (k-1)).prodMk e)
  have z := ((source_degree a x y).smooth.differentiable (by norm_num) (u t)).hasFDerivAt
  apply (z.comp_hasDerivAt (f:=u) t v).congr_of_eventuallyEq
  exact Eventually.of_forall fun _ => (source_identity _ _ _ _ _ _ _ _).symm

theorem H.clm_one {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {L : Points I → Lin F G} {T : Points I → Lin E F}
    (hl : H d 1 L) (ht : H d 1 T) : H d 1 (fun i => (L i).comp (T i)) :=
  (hl.pair ht).smooth (P:=fun z => z.1.comp z.2) (by fun_prop)

theorem variation_inverse (l : H d 1 v) (u : H d 1 r) :
    H d 1 (fun i => derivInv (r i) (v i).val) := by
  unfold derivInv Jet.val
  exact (u.clm_one (l.fst.clm_one u)).neg

theorem dataVariation_bound (l : H d ε v) (u : H d 1 r) (he : Small ε) :
    H d 1 (fun i => dataVariation (v i) (r i)) := by
  have hv := l.bounded he.le
  unfold dataVariation
  exact (H.const d (0 : Jet V)).pair ((H.const d (0 : Sharp V)).pair
    (hv.fst.pair ((variation_inverse hv u).pair (H.const d (0:ℝ)))))

theorem variation_bound (he : Small ε) (p : H d 1 k) (q : H d ε (fun i => k i-1))
    (c : H d ε h) (l : H d ε v) (u : H d 1 r) :
    H d (ε^2) (fun i => sourceVariation a x y f b (h i) (v i) (k i) (r i)) := by
  unfold sourceVariation
  apply (source_degree a x y).tangent_bound
  · exact (H.regular_data f b (c.bounded he.le) p u).pair (dataVariation_bound l u he)
  · exact (q.pair c).pair ((H.zero (E:=ℝ) d he.nonneg).pair l)

end Ricci5.Kummer.Residual
