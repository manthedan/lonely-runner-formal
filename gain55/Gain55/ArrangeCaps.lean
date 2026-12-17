module

public import Gain55.ArrangeCertLargeA
public import Gain55.ArrangeCertLargeB
public import Gain55.ArrangeCertLargeC
public import Gain55.ArrangeCertLargeD
public import Gain55.ArrangeCertLargeE
public import Gain55.ArrangeCertLargeF
public import Gain55.ArrangeCertLargeG
public import Gain55.ArrangeCertJoint2
public import Gain55.ArrangeCertJoint3a
public import Gain55.ArrangeCertJoint3b
public import Gain55.ArrangeCertJoint5A
public import Gain55.ArrangeCertJoint5B
public import Gain55.ArrangeCertJoint7A
public import Gain55.ArrangeCertJoint7B

@[expose] public section

/-! The bounds (18) at the primes 11 to 47 and the bounds (16) of the six joint tables. -/

namespace LonelyRunner.Gain55

/-- The bounds (18). -/
theorem largeBounds : ∀ t ∈ largeTables, t.Bounds := by
  have h {t : LargeTable} (ht : t ∈ largeTables) := LargeTable.bounds_of ht
  simp only [largeTables, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨h ?_ arr_L11_u arr_L11_d, h ?_ arr_L13_u arr_L13_d, h ?_ arr_L17_u arr_L17_d,
    h ?_ arr_L19_u arr_L19_d, h ?_ arr_L23_u arr_L23_d, h ?_ arr_L29_u arr_L29_d,
    h ?_ arr_L31_u arr_L31_d, h ?_ arr_L37_u arr_L37_d, h ?_ arr_L41_u arr_L41_d,
    h ?_ arr_L43_u arr_L43_d, h ?_ arr_L47_u arr_L47_d⟩ <;> simp [largeTables]

/-- The bounds (16). -/
theorem jointBounds : ∀ t ∈ jointTables, t.Bounds := by
  have h {t : JointTable} (ht : t ∈ jointTables) := JointTable.bounds_of ht
  simp only [jointTables, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨h ?_ ⟨arr_J2a_u, arr_J2a_d, arr_J2a_wz, arr_J2a_zw, arr_J2a_oo, arr_J2a_oz, arr_J2a_zo⟩,
    h ?_ ⟨arr_J2b_u, arr_J2b_d, arr_J2b_wz, arr_J2b_zw, arr_J2b_oo, arr_J2b_oz, arr_J2b_zo⟩,
    h ?_ ⟨arr_J3a_u, arr_J3a_d, arr_J3a_wz, arr_J3a_zw, arr_J3a_oo, arr_J3a_oz, arr_J3a_zo⟩,
    h ?_ ⟨arr_J3b_u, arr_J3b_d, arr_J3b_wz, arr_J3b_zw, arr_J3b_oo, arr_J3b_oz, arr_J3b_zo⟩,
    h ?_ ⟨arr_J5b_u, arr_J5b_d, arr_J5b_wz, arr_J5b_zw, arr_J5b_oo, arr_J5b_oz, arr_J5b_zo⟩,
    h ?_ ⟨arr_J7b_u, arr_J7b_d, arr_J7b_wz, arr_J7b_zw, arr_J7b_oo, arr_J7b_oz, arr_J7b_zo⟩⟩ <;>
    simp [jointTables]

end LonelyRunner.Gain55
