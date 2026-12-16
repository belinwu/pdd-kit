import «mermaid.def»
import «mermaid.spec»

set_option velvet.semantics.termination "total"

prove_correct isLabelSpace by
  velvet_vcgen [isLabelSpace] with finish

prove_correct isLabelSyntax by
  velvet_vcgen [isLabelSyntax] with finish

prove_correct labelFrom by
  velvet_vcgen [labelFrom] with finish

prove_correct mermaidLabel by
  velvet_vcgen [mermaidLabel] with (expose_names; try finish)
  all_goals (intro k hk; unfold Pure.mermaidLabel at *; simpa using Mermaid.clean_slices (Mermaid.labelFrom_clean text 0 false false) k hk)

prove_correct isDecision by
  velvet_vcgen [isDecision] with finish

prove_correct mermaidClass by
  velvet_vcgen [mermaidClass] with finish

prove_correct stationText by
  velvet_vcgen [stationText] with finish

prove_correct stationNode by
  velvet_vcgen [stationNode] with finish

prove_correct answerOf by
  velvet_vcgen [answerOf] with finish

prove_correct stepLine by
  velvet_vcgen [stepLine] with finish

prove_correct moveLine by
  velvet_vcgen [moveLine] with finish

prove_correct stepCount by
  velvet_vcgen [stepCount] with finish

prove_correct lineAt by
  velvet_vcgen [lineAt] with finish

open Mermaid in
prove_correct mermaidChart by
  velvet_vcgen [mermaidChart] with (expose_names)
  all_goals (try subst_vars)
  all_goals (try simp only [imp_and, forall_and] at *)
  all_goals (repeat' apply And.intro)
  all_goals (try intro k hk)
  all_goals (try intro hk)
  all_goals (have hsc := stepCount_cases stations.size)
  all_goals (try simp only [Array.size_push] at *)
  all_goals (try simp (disch := ((try simp only [Array.size_push]); omega)) only [push_get_lt, push_get_at])
  all_goals first
    | omega
    | assumption
    | rfl
    | simp
    | (exact invariant_4.2.2 k (by omega))
    | (exact invariant_8.2 k (by omega))
    | (exact invariant_9.2 hk)
    | (exact invariant_11.2 k (by omega))
    | (rw [lineAt_lt (by (try simp only [Array.size_push]); omega)]
       simp (disch := ((try simp only [Array.size_push]); omega)) only [push_get_lt, push_get_at]
       rw [← lineAt_lt (by omega)]
       exact invariant_11.2 k (by omega))
    | (by_cases hlt : k < «at»
       · rw [push_get_lt (by omega)]; exact invariant_4.2.2 k hlt
       · rw [push_get_at (by omega), (by omega : k = «at»)])
    | (by_cases hlt : k < j
       · rw [lineAt_lt (by simp only [Array.size_push]; omega), push_get_lt (by omega), ← lineAt_lt (by omega)]
         exact invariant_11.2 k hlt
       · rw [lineAt_lt (by simp only [Array.size_push]; omega), push_get_at (by omega), (by omega : k = j)])

prove_correct spotReviewersDiamond by
  velvet_vcgen [spotReviewersDiamond] with (expose_names; try finish)
  all_goals (simp only [Pure.spotReviewersDiamond]; chart_eval)

prove_correct spotRedoneBox by
  velvet_vcgen [spotRedoneBox] with (expose_names; try finish)
  all_goals (simp only [Pure.spotRedoneBox]; chart_eval)

prove_correct spotStoppedSecurity by
  velvet_vcgen [spotStoppedSecurity] with (expose_names; try finish)
  all_goals (simp only [Pure.spotStoppedSecurity]; chart_eval)

prove_correct spotDottedAhead by
  velvet_vcgen [spotDottedAhead] with (expose_names; try finish)
  all_goals (simp only [Pure.spotDottedAhead]; chart_eval)

prove_correct spotSolidProven by
  velvet_vcgen [spotSolidProven] with (expose_names; try finish)
  all_goals (simp only [Pure.spotSolidProven]; chart_eval)

prove_correct spotMoveBack by
  velvet_vcgen [spotMoveBack] with (expose_names; try finish)
  all_goals (simp only [Pure.spotMoveBack]; chart_eval)

prove_correct spotLabelCleaned by
  velvet_vcgen [spotLabelCleaned] with (expose_names; try finish)
  all_goals (simp only [Pure.spotLabelCleaned]; chart_eval)

prove_correct spotTwoStations by
  velvet_vcgen [spotTwoStations] with (expose_names)
  all_goals (
    have h3 := (ensures_3 0 (by decide)).2
    have h6 := ensures_6 0 (by decide)
    simp only [List.size_toArray, List.length_cons, List.length_nil, Pure.stepCount] at ensures_1 ensures_5 h3 h6
    simp +decide only [↓reduceIte] at ensures_1 ensures_5 h6
    first
      | omega
      | exact ensures_5
      | (rw [← Mermaid.lineAt_lt (by omega), h6]
         simp only [List.getElem!_toArray, List.getElem!_cons_zero]
         chart_eval)
      | (rw [h3]; simp only [List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ]; chart_eval))
