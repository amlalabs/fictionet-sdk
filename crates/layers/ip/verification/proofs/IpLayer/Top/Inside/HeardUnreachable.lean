import IpLayer.Top.Form.UnreachableAbout
import IpLayer.Top.Inside.Written4
import IpLayer.Top.Inside.Written6

/-! # A Destination Unreachable that a transport hears names its protocol -/

open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerWireFacts

set_option autoImplicit false

namespace IpLayerTop

variable {cfg : HostConfig} {p : List UInt8} {protocol : Nat} {e : FictionetSpec.Ip.Host.Error}

theorem heard_unreachable4 {link : LinkCast} {stamps : Bool} (plain : Simple4 p) (got : RecvIcmp4 cfg p link (.error protocol e)
    stamps)
    (type : byteAt e.control.bytes 0 = 3) : Unreachable4 protocol p := by
  obtain ⟨⟨-, icmp, -⟩, -, q, quote, names, _, -, rfl⟩ := got
  have first := plain.first (by rw [icmp]; decide)
  have data : payload4 p = p.drop 20 := by
    rw [payload4, v4Ihl, first, plain.size]; exact List.take_of_length_le (by simp)
  change byteAt (payload4 p) 0 = 3 at type
  simp only [icmp4Message, type, errorQuote4, Option.some.injEq] at quote
  subst quote
  replace names := (Option.filter_eq_some_iff.mp names).1
  rw [data, List.drop_drop] at names
  unfold quotedProtocol at names
  split at names
  · rename_i shape
    have long := shape.1
    rw [List.length_drop] at long
    rw [data, byteAt, List.getElem?_drop] at type
    exact { header := first, first := plain.whole.2, icmp, long := by rw [plain.size]; omega, type
            names := by rw [← Option.some.inj names, v4Protocol, byteAt, byteAt, List.getElem?_drop] }
  · cases names

theorem heard_unreachable6 {n : Nat} (plain : Simple6 p n) (got : RecvIcmp6 cfg p (.error protocol e))
    (type : byteAt e.control.bytes 0 = 1) : Unreachable6 protocol p := by
  obtain ⟨position, accepted, -, -, q, upper, quote, long, -, chain, -, _, -, rfl⟩ := got
  obtain ⟨rfl, rfl⟩ := plain.accepted accepted
  have data : slice p 40 (limit6 p - 40) = p.drop 40 := by rw [plain.size]; exact List.take_of_length_le (by simp)
  change byteAt (slice p 40 (limit6 p - 40)) 0 = 1 at type
  simp only [icmp6Message, type, errorQuote6, Option.some.injEq] at quote
  subst quote
  simp only [data, List.drop_drop, List.length_drop] at long chain
  rw [data, byteAt, List.getElem?_drop] at type
  exact { version := plain.formed.2.1, icmp := plain.next, type, long := by omega, names := ⟨upper, chain⟩ }

end IpLayerTop
