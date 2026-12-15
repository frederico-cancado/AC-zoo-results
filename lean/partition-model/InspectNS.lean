import InternalNSAudit

/-! Print the assumptions, first-order conclusions and metatheoretic dependencies. -/

open OAI.PartitionConsistency
open InternalNSPrinciples InternalNSEquivalence

#print SetLanguage.IsZFAxiom
#print SetLanguage.ZF
#print SetLanguage.AC
#print InternalGroupTable.GroupTable
#print InternalEvaluationHomomorphism.GroupHomomorphism
#print FreeOn
#print Free
#print InternalNSPrinciples.Subgroup
#print Normal
#print NielsenSchreier
#print NormalNielsenSchreier
#print nielsenSchreierIffAC
#print normalNielsenSchreierIffAC

#check InternalNSTree.ac_implies_ns
#check InternalNSChoice.ac_of_normal_ns
#check ns_iff_ac
#check normal_ns_iff_ac
#check derives_nielsenSchreierIffAC
#check derives_normalNielsenSchreierIffAC
#print axioms derives_nielsenSchreierIffAC
#print axioms derives_normalNielsenSchreierIffAC
