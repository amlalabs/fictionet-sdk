import CoreProofs.Lemmas.CountedBound
import IpWork.ProtocolV4
import IpWork.Loops.QueueFront
import FictionetCoreCounted.addresses_Address_v6
import FictionetRouterCounted.header_Seen
import FictionetRouterCounted.header_read4
import FictionetRouterCounted.header_read
import FictionetRouterCounted.header_may_be_told
import FictionetRouterCounted.header_is_echo_request
import FictionetRouterCounted.header_header4
import FictionetRouterCounted.header_ipv4_header_len
import FictionetRouterCounted.header_asks_or_answers
import FictionetRouterCounted.options_quad
import FictionetRouterCounted.kinds_is_v4
import FictionetRouterCounted.kinds_is_link_local
import RouterProofs.Work.Options
import RouterProofs.Work.Header.ProtoWork

/-! # Work bounds for packet header reading and classification

Counted step bounds for all non-constant-cost functions in `router/src/header.rs`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router

set_option autoImplicit false

namespace RouterProofs.Work.Header

/-- Parameterized work bound contract for `kinds.is_unicast`. -/
def UnicastBounded (U : Nat) : Prop :=
  ∀ addr : fictionet_core.addresses.Address,
    Bounded (fictionet_router.Counted.kinds.is_unicast addr) U

theorem read6_work (bytes : Slice U8) :
    Bounded (fictionet_router.Counted.header.read6 bytes)
      (120 + 2 * fictionet_core.Counted.addresses.Address.v6.cost) := by
  have hf := fictionet_proto_ip.Counted.ipv6.fixed_uniform bytes
  unfold fictionet_router.Counted.header.read6
  bound_done_split

theorem read4_work (bytes : Slice U8) :
    Bounded (fictionet_router.Counted.header.read4 bytes)
      (650 +
        fictionet_router.Counted.header.header4.cost +
        2 * fictionet_router.Counted.options.quad.cost +
        5805 + 40 * (fictionet_router.Counted.options.once_bit.cost +
                     fictionet_router.Counted.options.end_of.cost + 9) +
        fictionet_router.Counted.options.fault_in.cost) := by
  let Ktail :=
    fictionet_router.Counted.header.header4.cost +
    2 * fictionet_router.Counted.options.quad.cost +
    (5805 + 40 * (fictionet_router.Counted.options.once_bit.cost +
                  fictionet_router.Counted.options.end_of.cost + 9) +
     fictionet_router.Counted.options.fault_in.cost)
  have htail :
      Bounded
        (counted_do
          let i ← _root_.Counted.lift (Slice.index_usize bytes 2#usize)
          let i1 ← _root_.Counted.lift (Slice.index_usize bytes 3#usize)
          let i2 ← _root_.Counted.lift (Std.lift (core.num.U16.from_be_bytes (Array.make 2#usize [i, i1])))
          let total ← _root_.Counted.lift (Std.lift (UScalar.cast .Usize i2))
          let hdr ← fictionet_router.Counted.header.header4 bytes
          let s ← _root_.Counted.lift (core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes { «end» := total })
          let a ← fictionet_router.Counted.options.quad bytes 12#usize
          let a1 ← fictionet_router.Counted.options.quad bytes 16#usize
          let i3 ← _root_.Counted.lift (Slice.index_usize bytes 8#usize)
          let i4 := Slice.len hdr
          let o ← fictionet_router.Counted.options.fault hdr
          _root_.Counted.C.pure (some
            ({ octets := s,
               source := fictionet_core.addresses.Address.V4 a,
               destination := fictionet_core.addresses.Address.V4 a1,
               hops := i3,
               is_plain := (i4 = fictionet_proto_ip.ipv4.HEADER_MIN),
               fault := o } : header.Seen)))
        Ktail := by
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
      Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
    refine (Bounded.bind
      (K₂ := 2 * fictionet_router.Counted.options.quad.cost +
        (5805 + 40 * (fictionet_router.Counted.options.once_bit.cost +
                      fictionet_router.Counted.options.end_of.cost + 9) +
         fictionet_router.Counted.options.fault_in.cost))
      (fictionet_router.Counted.header.header4.bounded bytes) fun hdr => ?_).mono
      (by dsimp only [Ktail]; omega)
    refine Bounded.bind_lift fun _ _ => ?_
    refine (Bounded.bind
      (K₂ := fictionet_router.Counted.options.quad.cost +
        (5805 + 40 * (fictionet_router.Counted.options.once_bit.cost +
                      fictionet_router.Counted.options.end_of.cost + 9) +
         fictionet_router.Counted.options.fault_in.cost))
      (fictionet_router.Counted.options.quad.bounded bytes 12#usize) fun _ => ?_).mono (by omega)
    refine (Bounded.bind
      (K₂ := 5805 + 40 * (fictionet_router.Counted.options.once_bit.cost +
                          fictionet_router.Counted.options.end_of.cost + 9) +
        fictionet_router.Counted.options.fault_in.cost)
      (fictionet_router.Counted.options.quad.bounded bytes 16#usize) fun _ => ?_).mono (by omega)
    refine Bounded.bind_lift fun _ _ => ?_
    exact (Bounded.bind (K₂ := 0) (RouterProofs.Work.Options.fault_work hdr) fun _ =>
      Bounded.pure _).mono (by omega)
  unfold fictionet_router.Counted.header.read4
  refine (Bounded.bind_tick (K := 580 + Ktail) ?_).mono (by dsimp only [Ktail]; omega)
  refine Bounded.bind (ipv4_decode_tight bytes .Receive) fun r => ?_
  cases r with
  | Ok _ => exact htail
  | Err e =>
    cases e with
    | Option => exact htail
    | Truncated | BadVersion | BadIhl | BadChecksum | BadTotalLength => exact Bounded.pure_le _ _

theorem read_work (bytes : Slice U8) :
    Bounded (fictionet_router.Counted.header.read bytes)
      (700 +
        fictionet_router.Counted.header.header4.cost +
        2 * fictionet_router.Counted.options.quad.cost +
        2 * fictionet_core.Counted.addresses.Address.v6.cost +
        5805 + 40 * (fictionet_router.Counted.options.once_bit.cost +
                     fictionet_router.Counted.options.end_of.cost + 9) +
        fictionet_router.Counted.options.fault_in.cost) := by
  have h4 := read4_work bytes
  have h6 := read6_work bytes
  unfold fictionet_router.Counted.header.read
  bound_done_split

theorem may_be_told_work {U : Nat} (hU : UnicastBounded U) (seen : header.Seen) :
    Bounded (fictionet_router.Counted.header.may_be_told seen)
      (2 * U +
        fictionet_router.Counted.kinds.is_v4.cost +
        fictionet_router.Counted.kinds.is_link_local.cost +
        fictionet_router.Counted.header.ipv4_header_len.cost +
        fictionet_router.Counted.header.asks_or_answers.cost +
        2 * seen.octets.length + 70) := by
  have hu1 := hU seen.source
  have hu2 := hU seen.destination
  have hc := ipv6_carries_icmp6_error_or_redirect_work seen.octets
  unfold fictionet_router.Counted.header.may_be_told
  bound_done_split

theorem is_echo_request_work (seen : header.Seen) :
    Bounded (fictionet_router.Counted.header.is_echo_request seen)
      (fictionet_proto_ip.Counted.icmp.read.cost + 180 + seen.octets.length) := by
  have h4 := icmp_read_v4_work
  have h6 := icmp_read_v6_work
  unfold fictionet_router.Counted.header.is_echo_request
  bound_done_split

end RouterProofs.Work.Header
