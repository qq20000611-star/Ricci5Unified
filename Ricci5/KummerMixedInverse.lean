import Ricci5.KummerRawSolver
import Ricci5.KummerExponentUnique

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The classical solution is independent of decreasing the exponent.
For data satisfying just the geometric β tests, the weighted supremum,
two derivatives, and every fixed smaller Hölder exponent have a bound
uniform in the small background. Regularity at β itself is retained. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder

variable {ν α β : ℝ}

theorem cut_mixed_inverse (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α)
    (hab : α < β) (hb : β < 1) :
    ∃ ε δ η C D : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < η ∧ 0 < C ∧ 0 < D ∧
      ∀ P : BackgroundScale, SmallScale P ε →
      ∃ (p q : Resolved → SchauderPatch) (K : ℝ), 0 < K ∧
        ∀ {f : OneForm} {F : ℝ}, TestBound P ν β F f →
        ∃ u : OneForm,
          BallSolution P p ν α δ (C*F) (D*F) u f ∧
          BallSolution P q ν β η (C*F) (K*F) u f ∧
          (∀ v, ChartSolution P p ν δ v f ↔ v = u) ∧
          (∀ v, ChartSolution P q ν η v f ↔ v = u) := by
  obtain ⟨ε,d,c,k,he,hd,_,hc,hk,H⟩ := cut_test_inverse lo hi ha (hab.trans hb)
  obtain ⟨s,t,m,n,hs,ht,_,hm,hn,J⟩ := cut_classical_inverse lo hi (ha.trans hab) hb
  refine ⟨min ε s,d,t,c*2,k*2,lt_min he hs,hd,ht,by positivity,by positivity,?_⟩
  intro P small
  obtain ⟨cov,L,sol,bound,_⟩ := H P ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  obtain ⟨G,solve⟩ := J P ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  obtain ⟨A,hA,approx⟩ := cov.bounded_approximation lo (ha.trans hab) hb
  refine ⟨L.patch,G.patch,n*A,by positivity,?_⟩
  intro f F hf
  have low := hf.lower ha hab
  have reg := cov.locallyHolder (ha.trans hab) hb hf.charts
  obtain ⟨u,hu,un⟩ := sol (TestSource.ofBound low)
  have hu' : ChartSolution P L.patch ν d u f := hu
  have a := approx hf
  obtain ⟨⟨v,hv,vn⟩,est⟩ := solve a
  have e := L.toSchauderInverse.unique_exponent G hab hd hc hk ht hm hn a hu' hv
  subst v
  have b := bound low hab hb reg hu'
  have b' := est u hv
  rw [← mul_assoc,← mul_assoc] at b
  rw [← mul_assoc n] at b'
  refine ⟨u,b,⟨b.sup,b'.valid,b'.bound,b'.equation⟩,fun z => ?_,fun z => ?_⟩
  · exact ⟨fun h => un z h,fun h => h.symm ▸ hu'⟩
  · exact ⟨fun h => vn z h,fun h => h.symm ▸ hv⟩

end Ricci5.Kummer.RealGeometry
