import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Dns.Spec.Run
import CodecMeaning.Checksum.Folding
import DnsEngine.Effect.Responder.Udp.UdpReply
import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Record.Clause.Reply

/-! # Where the responder sends a UDP reply, against `rfc/dns`

* `udp_reply_rfc`: `responder::udp::udp_reply` gives, for a query from `remote`
  to `local`, reply endpoints that meet `Dns.UdpReplyAddressing` (RFC 2181 4.1,
  4.2) with the server's own addresses as the addresses it may send from: to
  the query's source, from the address and port the query was sent to. It gives
  no reply exactly when the query's destination is not one of the server's
  addresses or the query's source is a group address (`Dns.Run.isGroupAddress`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation
open DnsEngineConfig (address_inj)
open EndpointsProofs (isGroup)

namespace DnsResponderUdp

-- The server's addresses as the spec's. A macro, so the accepted statement
-- names only the spec and the translation.
local macro "ownOf(" s:term ")" : term =>
  `((($s).val.map (fun a : Address => addrOf(a)) : List Dns.Bytes))

private theorem octet_255 (x : U8) : UInt8.ofBitVec x.bv = 255 ↔ x.val = 255 :=
  ⟨fun h => congrArg UInt8.toNat h, fun h => UInt8.toNat_inj.mp h⟩

/-- The core's group addresses, read on the number an address spells, are the spec's, read on
its octets. -/
theorem group_octets (a : Address) : isGroup a = Dns.Run.isGroupAddress addrOf(a) := by
  cases a with
  | V4 a =>
    have number := CodecMeaning.u32_from_be_bytes a
    match octets : a.val, a.property with
    | [a0, a1, a2, a3], _ =>
      rw [octets] at number
      simp only [Wire.beNat, List.foldl] at number
      apply Bool.eq_iff_iff.mpr
      simp only [isGroup, octets, List.map, Dns.Run.isGroupAddress, decide_eq_true_eq,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, octet_255]
      have first : (UInt8.ofBitVec a0.bv).toNat = a0.val := rfl
      rw [number, first]
      scalar_tac
  | V6 a =>
    have number := CodecMeaning.u128_from_be_bytes a
    match octets : a.val, a.property with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
      rw [octets] at number
      simp only [Wire.beNat, List.foldl] at number
      apply Bool.eq_iff_iff.mpr
      simp only [isGroup, octets, List.map, Dns.Run.isGroupAddress, decide_eq_true_eq,
        List.length_cons, List.length_nil, Bool.and_eq_true, beq_iff_eq, octet_255]
      rw [number]
      scalar_tac

/-- RFC 2181 4.1 and 4.2, RFC 8906 1, RFC 1122 3.2.1.3 and 3.2.2: the reply to
a UDP query from `remote` to `local` goes to `remote`, from `local`'s address
and port, when the server holds `local`'s address and `remote` is not a group
address. With the server's addresses as the addresses it may send from, the
endpoints meet `Dns.UdpReplyAddressing`. There is no reply exactly when
`local`'s address is not one of the server's or `remote`'s is a group address
(`Dns.Run.isGroupAddress`). -/
theorem udp_reply_rfc (local_ remote : Endpoint) (addresses : Slice Address) :
    ∃ res, responder.udp.udp_reply local_ remote addresses = ok res ∧
      (∀ rep, res = some rep →
        Dns.UdpReplyAddressing (fun a => a ∈ ownOf(addresses)) ownOf(addresses)
          epOf(remote) epOf(local_) epOf(rep.local) epOf(rep.remote)) ∧
      (res = none ↔ epOf(local_).addr ∉ ownOf(addresses) ∨
        Dns.Run.isGroupAddress epOf(remote).addr = true) := by
  have own : epOf(local_).addr ∈ ownOf(addresses) ↔ local_.address ∈ addresses.val := by
    simp only [List.mem_map, address_inj, exists_eq_right]
  refine ⟨_, DnsEffect.Responder.Udp.udp_reply_eq local_ remote addresses, ?_, ?_⟩
  · intro rep sent
    split at sent
    · rename_i answered
      cases sent
      exact DnsReplyFields.udpReplyAddressing_iff.mpr
        { dst := rfl, permitted_src := own.mpr answered.2, src := Or.inl rfl, port := rfl }
    · cases sent
  · rw [own, ← group_octets]
    split <;> rename_i answered <;> simp only [reduceCtorEq, true_iff, false_iff]
    · simp [answered.1, answered.2]
    · rw [Classical.not_and_iff_not_or_not, Bool.not_eq_false] at answered
      exact answered.symm

end DnsResponderUdp
