import DnsName.Top.FromText
import Dns.Facts.NameSuffix

open Aeneas Aeneas.Std Result fictionet_engine_dns
open Dns.NameText

set_option autoImplicit false

namespace DnsName.Text

/-- Unread text, starting at the given byte. -/
def rest (s : Slice U8) (i : Nat) : Dns.Bytes := octets (s.val.drop i)

def byte (b : U8) := UInt8.ofBitVec b.bv

@[simp] theorem byte_nat (b : U8) : (byte b).toNat = b.val := rfl

theorem rest_length (s : Slice U8) (i : Nat) : (rest s i).length = s.length - i := by
  simp [rest, octets, Slice.length]

theorem rest_cons {s : Slice U8} {i : Nat} {b : U8}
    {h : i < s.val.length} (read : b = s.val[i]) :
    rest s i = byte b :: rest s (i + 1) := by
  unfold rest octets
  rw [List.drop_eq_getElem_cons h, read]
  rfl

theorem byte_dot {b : U8} (ne : b ≠ 46#u8) : byte b ≠ 46 := by
  intro eq
  apply ne
  exact UScalar.eq_of_val_eq (congrArg UInt8.toNat eq)

/-- A successful call consumes one complete octet spelling. On error
there is no spelling of even the next octet. -/
inductive Next (s : Slice U8) (i : Nat) :
    core.result.Result (U8 × Usize) names.NameError → Prop where
  | found {b : U8} {j : Usize} (o : Octet) (ok : o.allowed = true)
      (matchText : rest s i = o.text ++ rest s j.val)
      (value : byte b = o.value) (advance : i < j.val) (bound : j.val ≤ s.length) :
      Next s i (.Ok (b, j))
  | malformed {e : names.NameError}
      (bad : ∀ (o : Octet) (t : Dns.Bytes), o.allowed = true → o.text ++ t ≠ rest s i) :
      Next s i (.Err e)

end DnsName.Text
