import Ipv6Fragment
import Ip.Facts.Reassemble6

/-! # Concrete IPv6 fragments for the acceptance entries

`frag6a` and `frag6b` (`FictionetSpec.Ip.Witness`) as slices of translated
octets, and the fragment records bound to them under `Ipv6Walk.C`, the
configuration `ipv6::decode` takes. `IpReassemble6` proves the same records
under `cfg6`; the proofs here are those proofs with the configuration
replaced. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Witness

set_option autoImplicit false

namespace IpAcceptanceFacts

/-- A slice of the given octets. -/
def sliceOf (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

/-- `frag6a` (56 octets): the IPv6 header from 2001:db8::1 to 2001:db8::2 with
Payload Length 16 and Next Header 44, then the Fragment header (Next Header 58,
offset 0, M set, Identification 7) and the first 8 octets of `echo6`. -/
def frag6aU : List U8 :=
  [96#u8, 0#u8, 0#u8, 0#u8, 0#u8, 16#u8, 44#u8, 64#u8,
   32#u8, 1#u8, 13#u8, 184#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8,
   32#u8, 1#u8, 13#u8, 184#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8,
   58#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 7#u8,
   128#u8, 0#u8, 187#u8, 218#u8, 0#u8, 1#u8, 0#u8, 1#u8]

/-- `frag6b` (50 octets): the same header with Payload Length 10, then the
Fragment header (offset 1, M clear, Identification 7) and the last 2 octets
of `echo6`. -/
def frag6bU : List U8 :=
  [96#u8, 0#u8, 0#u8, 0#u8, 0#u8, 10#u8, 44#u8, 64#u8,
   32#u8, 1#u8, 13#u8, 184#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8,
   32#u8, 1#u8, 13#u8, 184#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8,
   58#u8, 0#u8, 0#u8, 8#u8, 0#u8, 0#u8, 0#u8, 7#u8,
   104#u8, 105#u8]

def frag6aS : Slice U8 := sliceOf frag6aU

def frag6bS : Slice U8 := sliceOf frag6bU

theorem frag6aS_len : frag6aS.length = 56 := by decide

theorem frag6bS_len : frag6bS.length = 50 := by decide

theorem frag6aS_wire :
    List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) frag6aS.val = frag6a := by
  decide +kernel

theorem frag6bS_wire :
    List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) frag6bS.val = frag6b := by
  decide +kernel

theorem frag6a_valid_C : Ipv6Valid Ipv6Walk.C frag6a :=
  valid6_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem frag6b_valid_C : Ipv6Valid Ipv6Walk.C frag6b :=
  valid6_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem fragA_of_C :
    Ipv6FragmentOf ⟨fun _ => false, fun _ => true, fun _ => 0⟩
      (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) frag6aS.val) fragA := by
  rw [frag6aS_wire]
  have valid := frag6a_valid_C
  obtain ⟨q, hq⟩ := (decode6_contract Ipv6Walk.C).accepts_valid _ valid (by decide +kernel)
  have meaning := ((decode6_contract Ipv6Walk.C).accepts_with_meaning _ q hq).1
  have shape : (ipv6Meaning Ipv6Walk.C frag6a).map
      (fun p => (p.exts, p.tail, p.header.src, p.header.dst, p.body)) =
      some ([⟨40, .fragment 0 true 7, 58⟩], .fragmentData 48, doc6a, doc6b, echo6.take 8) := by
    decide +kernel
  rw [meaning] at shape
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at shape
  obtain ⟨exts, tail, src, dst, body⟩ := shape
  refine ⟨((decode6_accepts_iff Ipv6Walk.C frag6a).mp ⟨q, hq⟩).1, q, ⟨40, .fragment 0 true 7, 58⟩,
    meaning, by rw [exts]; simp, rfl, tail, src.symm, dst.symm, by decide +kernel, rfl,
    body.symm, ?_⟩
  rw [exts]
  rfl

theorem fragB_of_C :
    Ipv6FragmentOf ⟨fun _ => false, fun _ => true, fun _ => 0⟩
      (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) frag6bS.val) fragB := by
  rw [frag6bS_wire]
  have valid := frag6b_valid_C
  obtain ⟨q, hq⟩ := (decode6_contract Ipv6Walk.C).accepts_valid _ valid (by decide +kernel)
  have meaning := ((decode6_contract Ipv6Walk.C).accepts_with_meaning _ q hq).1
  have shape : (ipv6Meaning Ipv6Walk.C frag6b).map
      (fun p => (p.exts, p.tail, p.header.src, p.header.dst, p.body)) =
      some ([⟨40, .fragment 1 false 7, 58⟩], .fragmentData 48, doc6a, doc6b, echo6.drop 8) := by
    decide +kernel
  rw [meaning] at shape
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at shape
  obtain ⟨exts, tail, src, dst, body⟩ := shape
  refine ⟨((decode6_accepts_iff Ipv6Walk.C frag6b).mp ⟨q, hq⟩).1, q, ⟨40, .fragment 1 false 7, 58⟩,
    meaning, by rw [exts]; simp, rfl, tail, src.symm, dst.symm, by decide +kernel, rfl,
    body.symm, ?_⟩
  rw [exts]
  rfl

end IpAcceptanceFacts
