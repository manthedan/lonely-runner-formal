module

public import Gain55.ScalarLocalTable

@[expose] public section

/-!
The kernel check of the comparison for the primes above P_s on the rows of boxRows4 to boxRows7.
-/

namespace LonelyRunner.Gain55.ScalarLocal

theorem rowTests4 : ∀ r ∈ boxRows4, RowTest r := by decide +kernel
theorem rowTests5 : ∀ r ∈ boxRows5, RowTest r := by decide +kernel
theorem rowTests6 : ∀ r ∈ boxRows6, RowTest r := by decide +kernel
theorem rowTests7 : ∀ r ∈ boxRows7, RowTest r := by decide +kernel

end LonelyRunner.Gain55.ScalarLocal
