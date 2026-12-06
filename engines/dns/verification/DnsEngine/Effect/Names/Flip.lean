import FictionetEngineDns

/-! # `names::flip`, the one place proofs read it

`flip` toggles bit 5 (`0x20`) of an ASCII letter when the low bit of `bits` is
set, and leaves every other octet unchanged. `flip_eq` is the only proof that
unfolds `names.flip`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Names

/-- `octet` with its ASCII case flipped when it is a letter and the low bit of
`bits` is set. -/
def flipOctet (octet bits : U8) : U8 :=
  if (((octet >= 97#u8) && (octet <= 122#u8)) || ((octet >= 65#u8) && (octet <= 90#u8))) &&
      ((bits &&& 1#u8) = 1#u8) then
    octet ^^^ 32#u8
  else octet

/-- The effect lemma of `names::flip`. -/
theorem flip_eq (octet bits : U8) :
    names.flip octet bits = ok (flipOctet octet bits) := by
  unfold names.flip flipOctet
  simp only [lift, bind_ok]
  split <;> rfl

end DnsEffect.Names
