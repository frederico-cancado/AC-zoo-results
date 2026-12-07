import ClassicalPackaging

/-!
Exact guarded axiom audit.  These commands fail the build if a theorem's
axiom dependencies change.  They do not establish the unformalized field
construction or an interpretation of the statements inside an arbitrary ZF model.
-/

/-- info: 'ACZoo.RootMatching.unique_matching_label' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.RootMatching.unique_matching_label

/-- info: 'ACZoo.RootMatching.functional_relation' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.RootMatching.functional_relation

/-- info: 'ACZoo.RootMatching.matching_selectors_agree' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.RootMatching.matching_selectors_agree

/-- info: 'ACZoo.RootMatching.decodedMatch' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.RootMatching.decodedMatch

/-- info: 'ACZoo.RootMatching.selectorOfDecoders' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.RootMatching.selectorOfDecoders

/-- info: 'ACZoo.RootMatching.selectorOfDecoders_matches' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.RootMatching.selectorOfDecoders_matches

/-- info: 'ACZoo.RootMatching.ClassicalPackaging.selector' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms ACZoo.RootMatching.ClassicalPackaging.selector

/-- info: 'ACZoo.RootMatching.ClassicalPackaging.selector_matches' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms ACZoo.RootMatching.ClassicalPackaging.selector_matches

/-- info: 'ACZoo.RootMatching.ClassicalPackaging.selector_is_forced' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms ACZoo.RootMatching.ClassicalPackaging.selector_is_forced
