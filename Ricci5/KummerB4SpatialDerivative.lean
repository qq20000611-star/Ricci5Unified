import Ricci5.KummerB4Bounds
import Ricci5.KummerB4FromRays
import Ricci5.KummerB4SpatialRates

/-! # Finite-strip spatial regularity in parabolic coordinates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


variable {I : Type*} {Ω : Set (Chart V)} {g : Chart V → Jet V}

/-- Test all pairs in a finite strip, with the parabolic α gap for
    spatial derivatives and the space plus time^((1+α)/2) gap for values. -/
structure COne (Ω : Set (Chart V)) (e : Points I → Chart V) (d d₁ : Grid I)
    (g : Chart V → Jet V) : Prop where
  derivative : ∀ p ∈ Ω, HasFDerivAt (fun x => (g (p.1,x)).val) (g p).d p.2
  value : H d₁ 1 (fun i => (g (e i)).val)
  gradient : H d 1 (fun i => (g (e i)).d)

omit [FiniteDimensional ℝ V] in
theorem gradient (o : IsOpen Ω) (c : Continuous g)
    (h : ∀ p ∈ Ω, ∀ x, HasDerivAt (fun l => (g (step p x l)).val) ((g p).d x) 0)
    (p : Chart V) (hp : p ∈ Ω) :
    HasFDerivAt (fun x => (g (p.1,x)).val) (g p).d p.2 := by
  have b : Continuous (fun v : V => (p.1,v)) := continuous_const.prodMk continuous_id
  apply from_rays (D:=fun v => (g (p.1,v)).d)
    ((c.comp b).snd.fst.continuousAt)
  filter_upwards [(b.tendsto p.2).eventually (o.eventually_mem (show (p.1,p.2) ∈ Ω from hp))]
    with y hy
  intro x
  simpa [step,ray,Prod.mk_add_mk] using! h (p.1,y) hy x
end Weak

end Ricci5.Kummer.Residual
