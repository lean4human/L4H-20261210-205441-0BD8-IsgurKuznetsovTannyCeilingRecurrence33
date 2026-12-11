-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation

open D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrenceRefutation

private theorem isgurCeilingFollows_iff {terms : List IsgurCeilingTerm} {constant : ℤ}
    {initial : List ℤ} {R : ℤ → ℤ} :
    Follows terms constant initial R ↔ isgurCeilingFollows terms constant initial R := by
  constructor
  · intro h
    exact ⟨h.seed, h.legal, h.step⟩
  · rintro ⟨hseed, hlegal, hstep⟩
    exact ⟨hseed, hlegal, hstep⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  apply isgur_ceiling_recurrence_refutation
  intro r q hr hq hcoprime terms constant initial hterms hlags hseeds hgen
  apply conjecture r q hr hq hcoprime terms constant initial hterms hlags hseeds
  refine ⟨isgurCeilingFollows_iff.mp hgen.1, ?_⟩
  intro S hS n hn
  exact hgen.2 S (isgurCeilingFollows_iff.mpr hS) n hn
