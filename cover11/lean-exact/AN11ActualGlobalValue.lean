import AN11OriginalAlgebraicValue
import N11CoverActualRoot
/-! No external mathematical hypotheses. This is a source candidate until
this exact dependency graph passes Lean and the independent kernel checker.
Uniqueness is that of the radius, not of every maximizing contact graph. -/
set_option autoImplicit false
noncomputable section
namespace N11IndependentRelease.FixedContact40.TinyHess
open N11IndependentRelease
open N11IndependentRelease.FixedContact40.Local40.Divided.Direct32
theorem exact_global_value :
    ∃ ρ:ℝ, Identifies ρ ∧ lower<ρ ∧ ρ<upper ∧ ExactAt ρ ∧
      sInf N11Formalization.feasibleRadii=ρ := by
  obtain ⟨ρ,hid,lo,hi⟩ := exact_fixed_root
  have board := N11CoverEvent.Cert.covered_identified hid
  have save : Identifies ρ := hid
  obtain ⟨u,he,hb,_,rp,rs⟩ := hid
  have ss : Real.sqrt (u 21)=ρ := by
    change Real.sqrt (u radiusIndex)=ρ
    rw [←rs,Real.sqrt_sq rp.le]
  have compare := same_root_value he hb (by simpa only [ss] using hi.le)
    (by simpa only [ss] using board)
  exact ⟨ρ,save,lo,hi,by simpa only [ss] using compare⟩
theorem unique_optimal_value : ∃! ρ:ℝ, ExactAt ρ := by
  obtain ⟨ρ,_,_,_,hr,_⟩ := exact_global_value
  refine ⟨ρ,hr,?_⟩
  intro v hv
  have a := (OriginalBoard.exact_iff_isLeast ρ).mp hr
  have b := (OriginalBoard.exact_iff_isLeast v).mp hv
  exact le_antisymm (b.2 a.1) (a.2 b.1)
end N11IndependentRelease.FixedContact40.TinyHess
end
#print axioms N11IndependentRelease.FixedContact40.TinyHess.exact_global_value
#print axioms N11IndependentRelease.FixedContact40.TinyHess.unique_optimal_value
