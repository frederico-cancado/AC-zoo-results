module

import NS.Solution
import Basis.Solution

/-! Check the Lean axioms used by each first-order derivability theorem. -/

/-- info: 'OAI.PartitionConsistency.InternalNSEquivalence.derives_nielsenSchreierIffAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OAI.PartitionConsistency.InternalNSEquivalence.derives_nielsenSchreierIffAC

/-- info: 'OAI.PartitionConsistency.InternalNSEquivalence.derives_normalNielsenSchreierIffAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OAI.PartitionConsistency.InternalNSEquivalence.derives_normalNielsenSchreierIffAC

/-- info: 'OAI.PartitionConsistency.InternalFixedFieldBasisEquivalence.derives_fixedFieldBasisIffAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OAI.PartitionConsistency.InternalFixedFieldBasisEquivalence.derives_fixedFieldBasisIffAC

/-- info: 'ACZoo.NS.InternalNSEquivalence.derives_nielsenSchreierIffAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ACZoo.NS.InternalNSEquivalence.derives_nielsenSchreierIffAC

/-- info: 'ACZoo.NS.InternalNSEquivalence.derives_normalNielsenSchreierIffAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ACZoo.NS.InternalNSEquivalence.derives_normalNielsenSchreierIffAC

/-- info: 'ACZoo.Basis.InternalFixedFieldBasisEquivalence.derives_fixedFieldBasisIffAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ACZoo.Basis.InternalFixedFieldBasisEquivalence.derives_fixedFieldBasisIffAC
