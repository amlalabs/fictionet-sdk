import Huffman.Spec.ProtoSpec
import Huffman.Spec.ProtoSpec.Strings

section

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

def decode (lim : IntLimits) (width : Nat) : List Byte → Nat
  | [] => 1
  | byte :: rest =>
      20 + 2 * width + if prefixOf width byte < 2 ^ width - 1 then 0
      else continuation lim (prefixOf width byte) 0 1 rest

def Transition (lim : IntLimits) (width : Nat) (input : List Byte)
    (output : Except IntError (Nat × List Byte)) (work : Nat) : Prop :=
  decodeInt lim width input = output ∧ work = decode lim width input

end Fictionet.Spec.Huffman.IntWork

end
