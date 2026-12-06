import Lean

namespace ControlledEnglish

theorem zero_addition (n : Nat) : n + 0 = n := rfl

theorem doubling_is_even (a : Nat) : 2 ∣ a + a :=
  ⟨a, (Nat.two_mul a).symm⟩

theorem ordinary_induction (a n : Nat) : 2 ∣ (a + a) * n :=
  Nat.rec (motive := fun m => 2 ∣ (a + a) * m)
    (Eq.mpr (congrArg (fun total : Nat => 2 ∣ total) (Nat.mul_zero (a + a))) (Nat.dvd_zero 2))
    (fun m ih =>
      let sum : 2 ∣ (a + a) * m + (a + a) := Nat.dvd_add ih (doubling_is_even a)
      let expansion : (a + a) * (m + 1) = (a + a) * m + (a + a) := Nat.mul_succ (a + a) m
      Eq.mpr (congrArg (fun total : Nat => 2 ∣ total) expansion) sum)
    n

theorem strong_induction (n : Nat) : n ≤ n + 1 :=
  Nat.caseStrongRecOn (motive := fun m => m ≤ m + 1) n (Nat.zero_le 1)
    (fun m ih => Nat.succ_le_succ (ih m (Nat.le_refl m)))

theorem squares_nonnegative (z : Int) : 0 ≤ z * z :=
  Int.wlog_sign (P := fun i => 0 ≤ i * i)
    (fun i => by
      change 0 ≤ i * i ↔ 0 ≤ (-i) * (-i)
      rw [Int.neg_mul_neg])
    (fun n => Int.mul_nonneg (Int.ofNat_zero_le n) (Int.ofNat_zero_le n))
    z

theorem ordinary_cases (p : Prop) : p ∨ ¬p :=
  Classical.byCases (fun h : p => Or.inl h) (fun h : ¬p => Or.inr h)

end ControlledEnglish
