import HuffmanProtoSpec

set_option autoImplicit false

/-! Work of the executable RFC 7541 integer reference reader. List cells,
tests and arithmetic are charged; exponentiation pays for the shift count,
rather than being hidden in a constant byte operation. Integer arithmetic
itself is scalar in this model. No minimal-encoding assumption is made.
-/

namespace Fictionet.Spec.Huffman.IntWork

def perByte (lim : IntLimits) : Nat := 20 + 14 * lim.maxOctets

def continuation (lim : IntLimits) (value shift count : Nat) : List Byte → Nat
  | [] => 1
  | byte :: rest =>
      let next := value + (byte.toNat % 128) * 2 ^ shift
      20 + 2 * shift +
        if lim.maxValue < next || lim.maxOctets < count + 1 then 0
        else if 128 ≤ byte.toNat then continuation lim next (shift + 7) (count + 1) rest
        else 0

theorem continuation_bound (lim : IntLimits) (value shift count : Nat) (input : List Byte)
    (counted : shift ≤ 7 * count) (bounded : shift ≤ 7 * lim.maxOctets) :
    continuation lim value shift count input ≤ input.length * perByte lim + 1 := by
  induction input generalizing value shift count with
  | nil => simp [continuation]
  | cons byte rest ih =>
      simp only [continuation]
      split
      · simp only [List.length_cons]
        have base : 20 + 2 * shift ≤ perByte lim := by unfold perByte; omega
        have monotone : perByte lim ≤ (rest.length + 1) * perByte lim :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rename_i allowed
        have countBound : count + 1 ≤ lim.maxOctets := by
          have denial : ¬ lim.maxOctets < count + 1 := by
            intro over
            exact allowed (by simp [over])
          omega
        split
        · have tail := ih (value + (byte.toNat % 128) * 2 ^ shift) (shift + 7) (count + 1) (by omega) (by omega)
          have base : 20 + 2 * shift ≤ perByte lim := by unfold perByte; omega
          change 20 + 2 * shift + continuation lim _ (shift + 7) (count + 1) rest ≤
            (rest.length + 1) * perByte lim + 1
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · simp only [List.length_cons]
          have base : 20 + 2 * shift ≤ perByte lim := by unfold perByte; omega
          have monotone : perByte lim ≤ (rest.length + 1) * perByte lim :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega

def decode (lim : IntLimits) (width : Nat) : List Byte → Nat
  | [] => 1
  | byte :: rest =>
      20 + 2 * width + if prefixOf width byte < 2 ^ width - 1 then 0
      else continuation lim (prefixOf width byte) 0 1 rest

/-- Every byte is visited at most once, including arbitrary nonminimal
zero continuations. The cost per byte depends only on configured octet
limits. Prefix masks are constant-size for the valid widths 1 through 8. -/
theorem decode_bound (lim : IntLimits) (width : Nat) (input : List Byte) :
    decode lim width input ≤ input.length * (perByte lim + 2 * width) + 1 := by
  cases input with
  | nil => simp [decode]
  | cons byte rest =>
      have tail := continuation_bound lim (prefixOf width byte) 0 1 rest (by omega) (by omega)
      have base : 20 ≤ perByte lim := by unfold perByte; omega
      have tailWidth := Nat.mul_le_mul_left rest.length (show perByte lim ≤ perByte lim + 2 * width by omega)
      simp only [decode]
      split
      · have monotone : perByte lim + 2 * width ≤ (rest.length + 1) * (perByte lim + 2 * width) :=
          Nat.le_mul_of_pos_left _ (by omega)
        simp only [List.length_cons]
        omega
      · change 20 + 2 * width + continuation lim (prefixOf width byte) 0 1 rest ≤
          (rest.length + 1) * (perByte lim + 2 * width) + 1
        rw [Nat.add_mul, Nat.one_mul]
        omega

def Transition (lim : IntLimits) (width : Nat) (input : List Byte)
    (output : Except IntError (Nat × List Byte)) (work : Nat) : Prop :=
  decodeInt lim width input = output ∧ work = decode lim width input

theorem transition_bound {lim : IntLimits} {width : Nat} {input : List Byte}
    {output : Except IntError (Nat × List Byte)} {work : Nat}
    (transition : Transition lim width input output work) :
    work ≤ input.length * (perByte lim + 2 * width) + 1 := by
  rw [transition.2]
  exact decode_bound lim width input

end Fictionet.Spec.Huffman.IntWork
