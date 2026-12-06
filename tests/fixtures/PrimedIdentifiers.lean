namespace PrimedIdentifiers

def foo'' (n : Nat) : Nat := n + 1
def bar''' (n : Nat) : Nat := n + 2
def foo' (n : Nat) : Nat := n + 3

theorem two_primes (n : Nat) : foo'' n = n + 1 := rfl
theorem three_primes (n : Nat) : bar''' n = n + 2 := rfl
theorem single_prime (n : Nat) : foo' n = n + 3 := rfl

end PrimedIdentifiers
