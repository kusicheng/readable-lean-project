namespace PublicWitness

def twice (n : Nat) : Nat := n + n
def offset (n : Nat) : Nat := n + 7

theorem choose (n : Nat) : ∃ m : Nat, m = n + n := ⟨twice n, rfl⟩

theorem explicitMotive (n : Nat) : ∃ m : Nat, n + n = m :=
  Exists.intro (p := fun m => twice n = m) (twice n) rfl

theorem constantMotive (n : Nat) : ∃ _ : Nat, True := ⟨offset n, True.intro⟩

end PublicWitness
