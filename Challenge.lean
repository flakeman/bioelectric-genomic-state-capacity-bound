theorem bioelectric_genomic_state_capacity_bound
    (B G n m : Nat)
    (hB : B ≤ 2 ^ n)
    (hG : G ≤ 2 ^ m) :
    B * G ≤ 2 ^ (n + m) := by
  calc
    B * G ≤ (2 ^ n) * (2 ^ m) := Nat.mul_le_mul hB hG
    _ = 2 ^ (n + m) := (Nat.pow_add 2 n m).symm