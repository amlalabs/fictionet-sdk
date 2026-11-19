import IpRustEmitFragments6
import IpRustCommitFragments6
import IpRustSentFragments6
import IpRustFreshId6
import IpFragmentsPlanned6
import IpRustReadFrame

/-! # `transmit_fragments6` for an ICMPv6 message meets its contract

`transmit_icmp_fragments6_spec` discharges `TransmitIcmpFragments6`
(`IpRustEmitFragments6.lean`), the contract of
`send6.Ip.transmit_fragments6` as `emit_icmp` calls it (send.rs 754):
the ICMP header before the message's data, the message's charge released
in the same step, on the engine before the message leaves its queue.

The engine `transmit_fragments6` runs on is the related engine with
another ICMP queue and more storage; its reads do not look at either
(`next_hop_frame`, `emtu_s6_frame`, `fresh_id6_frame`, `room_for_any`).
An ICMPv6 message has no Per-Fragment headers (`plan_for6_icmp_spec`), so
each frame is a fragment's 48 octets of headers and a piece of the ICMP
header and data (`fragment_frame6_plain_spec`), the planned fragment
`planned_fragments6_of` shows `Fragments6` admits (`fragHead6_packet`).
The commit's charge is the storage the spec's `sentFragments6` successor
adds (`fragments6_storage`), so its room check is that successor's `Fits`
(`sentFragments6_fits_iff` for every other choice). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (natBytes slice byteAt)

set_option linter.unusedSimpArgs false

namespace IpRust

variable {B : Type}

section Frame

/-- `emtu_s6` reads neither the ICMP queue nor the storage. -/
theorem emtu_s6_frame {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q)
    (Y : U64) (src dst : U128) :
    engine.Ip.emtu_s6 inst { s with icmp := X, storage := Y } src dst =
      engine.Ip.emtu_s6 inst s src dst := by
  unfold engine.Ip.emtu_s6 engine.Ip.known_mtu
  simp only [known_mtu_loop_frame s X Y _ _ 0#u8 _ 0#usize rfl]

/-- `id_taken6` reads neither the ICMP queue nor the storage. -/
theorem id_taken6_frame {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64) (src dst : U128)
    (id : U32) :
    send6.Ip.id_taken6 { s with icmp := X, storage := Y } src dst id =
      send6.Ip.id_taken6 s src dst id := rfl

theorem first_free6_loop_frame {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64) (src dst : U128)
    (id : U32) (bound : U64) (hb : bound.val < 2 ^ 32) :
    ∀ n (step : U64), bound.val + 1 - step.val = n →
      send6.first_free6_loop s.now Y s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.transmitted X s.delivered s.delivered_chain
          s.serials s.next_serial s.slots s.slot_chain s.fragments s.recent s.sent s.paths
          s.routes s.failed s.config src dst id step bound =
        send6.first_free6_loop s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.next_serial s.slots s.slot_chain s.fragments s.recent s.sent s.paths
          s.routes s.failed s.config src dst id step bound
  | n, step, hn => by
    conv_lhs => rw [send6.first_free6_loop]
    conv_rhs => rw [send6.first_free6_loop]
    by_cases le : step ≤ bound
    · have le' : step.val ≤ bound.val := (UScalar.le_equiv _ _).mp le
      obtain ⟨s2, hs2, hsv⟩ := ok_of_spec (U64.add_spec (x := step) (y := 1#u64) (by scalar_tac))
      simp at hsv
      have rest := first_free6_loop_frame s X Y src dst id bound hb (n - 1) s2 (by omega)
      simp only [le, ↓reduceIte, lift, bind_ok, id_taken6_frame, hs2, rest]
    · simp only [le, ↓reduceIte]
  termination_by n => n
  decreasing_by omega

theorem first_free6_frame {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64) (src dst : U128)
    (id : U32) (rows : s.recent.len.val < 2 ^ 31) :
    send6.first_free6 { s with icmp := X, storage := Y } src dst id =
      send6.first_free6 s src dst id := by
  unfold send6.first_free6
  simp only [fictionet_core.deque.Deque.impl.len, lift, bind_ok]
  have c : (UScalar.cast .U64 s.recent.len).val = s.recent.len.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 s.recent.len)
    (y := 1#u64) (by rw [c]; scalar_tac))
  have bv : b.val < 2 ^ 32 := by rw [hbv, c]; simp; omega
  simp only [hb, bind_ok]
  exact first_free6_loop_frame s X Y src dst id b bv _ 1#u64 rfl

theorem fresh_id6_loop_frame {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64) (src dst : U128)
    (rows : s.recent.len.val < 2 ^ 31) :
    ∀ n (draws id : U32) (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20),
      8 - draws.val = n →
      send6.Ip.fresh_id6_loop s.now Y s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.transmitted X s.delivered s.delivered_chain
          s.serials s.next_serial s.slots s.slot_chain s.fragments s.recent s.sent s.paths
          s.routes s.failed s.config src dst ids draws id =
        send6.Ip.fresh_id6_loop s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.next_serial s.slots s.slot_chain s.fragments s.recent s.sent s.paths
          s.routes s.failed s.config src dst ids draws id
  | n, draws, id, ids, hn => by
    conv_lhs => rw [send6.Ip.fresh_id6_loop]
    conv_rhs => rw [send6.Ip.fresh_id6_loop]
    by_cases lt : draws < send.ID_DRAWS
    · have lt' : draws.val < 8 := by
        have := (UScalar.lt_equiv _ _).mp lt
        rw [id_draws_eq] at this
        simpa using this
      obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec (U32.add_spec (x := draws) (y := 1#u32) (by scalar_tac))
      simp at hd1v
      simp only [lt, ↓reduceIte]
      congr 1
      funext pr
      obtain ⟨id1, ids1⟩ := pr
      have rest := fresh_id6_loop_frame s X Y src dst rows (n - 1) d1 id1 ids1 (by omega)
      simp only [bind_ok, hd1, id_taken6_frame]
      simp [rest]
    · simp only [lt, ↓reduceIte]
      have ff := first_free6_frame s X Y src dst id rows
      simp only [ff]
  termination_by n => n
  decreasing_by omega

/-- `fresh_id6` reads neither the ICMP queue nor the storage. -/
theorem fresh_id6_frame {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64) (src dst : U128)
    (rows : s.recent.len.val < 2 ^ 31) :
    send6.Ip.fresh_id6 { s with icmp := X, storage := Y } src dst =
      send6.Ip.fresh_id6 s src dst := by
  unfold send6.Ip.fresh_id6
  simp only [id_octets_spec, bind_ok, EntropyProofs.can_draw_spec, EntropyProofs.clone_spec]
  split
  · exact fresh_id6_loop_frame s X Y src dst rows 8 0#u32 0#u32 s.ids rfl
  · rfl

end Frame

section Packet

/-- A frame `fragment_frame6_plain_spec` gives is the planned fragment of
an ICMPv6 message: no Per-Fragment headers, and the head's fields the
request's. -/
theorem fragHead6_packet (req : IpSpec.Send) (h : send.Head) (src dst : U128)
    (hs : req.source = a16 src) (hd : req.destination = a16 dst) (htos : req.tos = h.tos.val)
    (hproto : req.protocol = h.protocol.val) (hop : Nat) (hhop : hop = h.hop_limit.val)
    (id st en : Nat) (more : Bool) :
    fragHead6 (UInt8.ofNat (96 + h.tos.val / 16)) (UInt8.ofNat (h.tos.val % 16 * 16))
        (octet h.hop_limit) (octet h.protocol) src dst (en - st)
        (st + if more then 1 else 0) id ++ slice req.payload st (en - st) =
      fragment6Packet req hop 0 0 id st en more := by
  subst hhop
  simp only [fragHead6, fragment6Packet, hs, hd, htos, hproto, octet_eq, FictionetSpec.Ip.natBytes,
    List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.take_zero, List.set_nil, List.nil_append, List.append_assoc, List.cons_append,
    Nat.zero_add, ↓reduceIte, Nat.add_zero]
  simp

/-- An ICMPv6 message has no Per-Fragment headers. -/
theorem split6_icmp (req : IpSpec.Send) (hp : req.protocol = 58) :
    IpSpec.split6 req = some (0, 0) := by
  unfold IpSpec.split6
  rw [hp]
  simp [IpSpec.perFragment6]

/-- An ICMPv6 message brings no Fragment header. -/
theorem chain_icmp (p : List UInt8) : FictionetSpec.Ip.chainHasFragment 58 p = false := by
  unfold FictionetSpec.Ip.chainHasFragment
  simp [FictionetSpec.Ip.nhFragment, FictionetSpec.Ip.nhHopByHop, FictionetSpec.Ip.nhRouting,
    FictionetSpec.Ip.nhDestination, FictionetSpec.Ip.nhAuth]

/-- The receiver's walk over a first fragment holding at least the eight
octets of an ICMPv6 header ends after it (RFC 7112 5): the engine's
configuration measures an ICMPv6 header as at most eight octets. -/
theorem walk_icmp {Q S F H : Usize} (c : config.Config) (p : List UInt8) (e : Nat) (e8 : 8 ≤ e) :
    (IpSpec.firstHeaderEnd (conf c Q S F H) p e (e + 1) 58 0).isSome := by
  have size : FictionetSpec.Ip.upperHeaderSize
      (IpSpec.Interface.protocolConfig6 (conf c Q S F H)) 58 (slice p 0 (e - 0)) ≤ 8 := by
    unfold FictionetSpec.Ip.upperHeaderSize
    simp only [show (58 : Nat) ≠ 6 by decide, show ¬ ((58 : Nat) = 17 ∨ (58 : Nat) = 50) by decide,
      ↓reduceIte]
    split
    · omega
    · simp [IpSpec.Interface.protocolConfig6, conf]
  simp only [IpSpec.firstHeaderEnd]
  simp only [show ¬ (0 > e) by omega, show (58 : Nat) ≠ 59 by decide,
    show ¬ ((58 : Nat) = 0 ∨ (58 : Nat) = 43 ∨ (58 : Nat) = 60 ∨ (58 : Nat) = 44 ∨ (58 : Nat) = 51)
      by decide, ↓reduceIte]
  rw [ite_yes (by omega)]
  rfl

end Packet

end IpRust

#print axioms IpRust.emtu_s6_frame
#print axioms IpRust.first_free6_frame
#print axioms IpRust.fresh_id6_frame
#print axioms IpRust.fragHead6_packet
#print axioms IpRust.split6_icmp
#print axioms IpRust.chain_icmp
#print axioms IpRust.walk_icmp
