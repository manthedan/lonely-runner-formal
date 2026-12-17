module

public import Gain55.ScalarLocalTable

@[expose] public section

/-!
The kernel check of the comparison for the primes above P_s on the rows of boxRows0 to boxRows3.
-/

namespace LonelyRunner.Gain55.ScalarLocal

theorem rowTests0 : ∀ r ∈ boxRows0, RowTest r := by decide +kernel
theorem rowTests1 : ∀ r ∈ boxRows1, RowTest r := by decide +kernel
theorem rowTests2 : ∀ r ∈ boxRows2, RowTest r := by decide +kernel
theorem rowTests3 : ∀ r ∈ boxRows3, RowTest r := by decide +kernel

end LonelyRunner.Gain55.ScalarLocal
