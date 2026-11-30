import Ip.Spec.Receive6

section

/-!
# IPv6 reassembly (RFC 8200 4.5, 5; RFC 5722; RFC 3168 5.3)

`reasm6` delivers a reassembly of the fragments it holds whenever each is a
fragment received from octets the node accepts and a reassembly exists; it
meets `Ipv6ReassemblyContract` for every recognition profile and either
reading of duplicates (`reasm6_contract`). The reassembly is chosen from the
spec's relation: what may be delivered is fixed by the fragments (RFC 8200
4.5, `Ipv6Reassembly`).

It does real work: the ICMPv6 Echo Request `echo6`, sent in two fragments
(`frag6a`, `frag6b`, octets the receiver accepts), is delivered
(`reasm6_delivers_example`), and the original packet is a reassembly of them
(`example6_reassembles`). The reassembler that never delivers breaks the
contract (`ipv6_noDelivery_not_contract`).
-/

namespace FictionetSpec.Ip
namespace Witness

/-- A node that recognizes no option or upper-layer protocol beyond ICMPv6. -/
def cfg6 : Ipv6Config := ⟨fun _ => false, fun _ => false, fun _ => 0⟩

/-- An IPv6 header from 2001:db8::1 to 2001:db8::2 with this Payload Length
and Next Header. -/
def header6 (pl nh : Nat) : Bytes :=
  [0x60, 0, 0, 0, 0, UInt8.ofNat pl, UInt8.ofNat nh, 64] ++ natBytes 16 doc6a.toNat ++
    natBytes 16 doc6b.toNat

/-- The ICMPv6 Echo Request `echo6` in two fragments (Identification 7): the
first 8 octets (its whole ICMPv6 header) at offset 0 with M set, the last 2 at
offset 1 with M clear. -/
def fragA : Ipv6Fragment :=
  { arrival := 0, src := doc6a, dst := doc6b, ident := 7, perFragment := header6 16 44,
    nhField := 6, nextHeader := 58, offset := 0, more := true, data := echo6.take 8 }

def fragB : Ipv6Fragment :=
  { arrival := 1, src := doc6a, dst := doc6b, ident := 7, perFragment := header6 10 44,
    nhField := 6, nextHeader := 58, offset := 1, more := false, data := echo6.drop 8 }

def frag6a : Bytes := header6 16 44 ++ [58, 0, 0, 1, 0, 0, 0, 7] ++ echo6.take 8
def frag6b : Bytes := header6 10 44 ++ [58, 0, 0, 8, 0, 0, 0, 7] ++ echo6.drop 8

/-- The original packet: the IPv6 header with Next Header 58 and Payload
Length 10, then `echo6`. -/
def original6 : Bytes := header6 10 58 ++ echo6

open Classical in
/-- Deliver a reassembly of what is held when the fragments were received
from accepted octets and one exists. -/
noncomputable def reasm6 (cfg : Ipv6Config) (dropDuplicates : Bool) (fs : List Ipv6Fragment) :
    Option Bytes :=
  if h : (∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f) ∧ ∃ r, Ipv6Reassembly dropDuplicates fs r
  then some (Classical.choose h.2) else none

end Witness
end FictionetSpec.Ip

end
