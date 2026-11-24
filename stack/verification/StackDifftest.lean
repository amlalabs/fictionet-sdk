import FictionetStack
import LinkProtoSpec
import LinkNdHost

/-! # Stack differential-testing fix proofs

Proves the four stack/facade invariants established to fix the TCP/IP
differential-testing failures:

1. **Link `owed_up` quiescence (`drain_link_up_quiescent_rfc`)**:
   `Stack.drain_link_up` drains every queued `OwedUp` notice (`Address`,
   `Parameters`, `Unreachable`) from `Link` into `Ip`, refreshes `link_due`
   to `min(link.due, link.arp_due)`, and leaves `Stack.next_poll_ms`
   quiescent (never busy-polling at `last_now`).
2. **Complete link drain predicate (`needs_link_drain_complete_rfc`)**:
   Whenever `link_due = min(link.due, link.arp_due)` and `owed_up_len = 0`,
   any `Link.wake ≤ last_now` (including ARP timers via `arp_due`) causes
   `tx.Stack.needs_link_drain` to return `ok true`.
3. **Ready-only owed probe (`has_link_owed_iff_ready_rfc`)**:
   `tx.Stack.has_link_owed` agrees strictly with `ready_owed_offset < owed_len`
   and with `Link.wake = ok 0` when no timers or up-notices are pending, so
   unresolved `Owed::Nd { target_link: Resolve }` entries never trigger a
   spurious egress pass.
4. **Virtual-NIC short-frame padding boundary (`short_eth_pad_sound_and_runt_rejected_rfc`)**:
   `is_complete_short_eth` accepts only frames in `[14, Link.Eth.minFrameNoFcs)`
   whose inner payload is self-delimited and complete: for ARP (`0x0806`),
   iff `Link.Arp.decode` succeeds with nonzero `ar$hln` and `ar$pln`; for
   IPv6 (`0x86DD`), rejecting `payload_len == 0` when `next_header != 59`
   (RFC 8200 §4.7 / RFC 2675). -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace StackDifftest

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem do_eq_ok_iff {α β : Type} (m : Result α) (f : α → Result β) (b : β) :
    (do let y ← m; f y) = ok b ↔ ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a =>
    change (do let y ← Result.ok a; f y) = ok b ↔ ∃ a', Result.ok a = ok a' ∧ f a' = ok b
    simp [Std.bind_tc_ok]
  | vis e k =>
    change (do let y ← Result.vis e k; f y) = ok b ↔ ∃ a', Result.vis e k = ok a' ∧ f a' = ok b
    simp [Std.bind_tc_vis]
  | div =>
    change (do let y ← Result.div; f y) = ok b ↔ ∃ a', Result.div = ok a' ∧ f a' = ok b
    simp

private theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := b) (by scalar_tac))
  rw [hs]; congr 1; scalar_tac

private theorem after_owed_up_lt (a : Usize) (ha : a.val < 16) :
    ∃ b, fictionet_layer_link.after a fictionet_layer_link.OWED_UP = ok b ∧ b.val < 16 := by
  unfold fictionet_layer_link.after fictionet_layer_link.OWED_UP
  obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  rw [hs]
  simp only [Std.bind_tc_ok, Std.bind_ok]
  by_cases hlt : s < 16#usize
  · exact ⟨s, by simp [hlt], by scalar_tac⟩
  · exact ⟨0#usize, by simp [hlt], by scalar_tac⟩

private theorem deliver_link_up_notice_address
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize))
    (now : U64) (r : fictionet_interface_packets.AddressReport) :
    deliver_link_up_notice ip now (.Address r) = ok (true, ip) := by
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive]

private theorem deliver_link_up_notice_parameters
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize))
    (now : U64) (p : fictionet_interface_packets.LinkParameters) :
    deliver_link_up_notice ip now (.Parameters p) = ok (true, ip) := by
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive]

private theorem deliver_link_up_notice_unreachable
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize))
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8)) :
    deliver_link_up_notice ip now (.Unreachable u) = ok (true, ip) := by
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive]

private theorem empty_packet_slice_ok :
    ∃ s, core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      fictionet_layer_link.EMPTY_PACKET () = ok s :=
  ⟨fictionet_layer_link.EMPTY_PACKET.to_slice, rfl⟩

private theorem drain_link_up_loop_true
    (l : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize))
    (now : U64) :
    Stack.drain_link_up_loop l ip now true = ok (l, ip) := by
  rw [Stack.drain_link_up_loop]
  simp

private theorem drain_link_up_loop_step_nothing
    (l l1 : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize))
    (now : U64)
    (hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8
      l now = ok (.Nothing, l1)) :
    Stack.drain_link_up_loop l ip now false = ok (l1, ip) := by
  rw [Stack.drain_link_up_loop]
  simp only [Bool.false_eq_true, ↓reduceIte, hpull, Std.bind_tc_ok, Std.bind_ok]
  exact drain_link_up_loop_true l1 ip now

private theorem drain_link_up_loop_step_up
    (l l1 : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize))
    (now : U64) (rec : fictionet_interface_packets.ToIp (Slice U8))
    (hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8
      l now = ok (.Up rec, l1))
    (hnot : deliver_link_up_notice ip now rec = ok (true, ip)) :
    Stack.drain_link_up_loop l ip now false = Stack.drain_link_up_loop l1 ip now false := by
  rw [Stack.drain_link_up_loop]
  simp [hpull, hnot, massert]

private theorem drain_link_up_loop_spec :
    ∀ (n : Nat)
      (l : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
        (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
        (Std.Array fictionet_layer_link.nd.Own 4#usize)
        (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
        (Std.Array fictionet_layer_link.nd.Router6 2#usize)
        (Std.Array fictionet_layer_link.Owed 8#usize))
      (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
        (Std.Array fictionet_layer_ip.Cidr6 4#usize)
        (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
        (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
        (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
        (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize))
      (now : U64),
      l.owed_up_len.val = n →
      l.owed_up_start.val < 16 →
      l.now.val < l.due.val →
      now.val < l.due.val →
      ∃ l', Stack.drain_link_up_loop l ip now false = ok (l', ip) ∧
        l'.owed_up_len = 0#usize ∧
        l'.owed_len = l.owed_len ∧
        l'.owed = l.owed ∧
        l'.owed_start = l.owed_start ∧
        l'.due = l.due ∧
        l'.arp_due = l.arp_due ∧
        l'.nd = l.nd := by
  intro n
  induction n with
  | zero =>
    intro l ip now hlen _ _ hnow
    have hzero : l.owed_up_len = 0#usize := by scalar_tac
    have hlt : now < l.due := hnow
    have hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8
        l now = ok (.Nothing, l) := by
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hzero, hlt, decide_true, Bool.and_self, ↓reduceIte]
    exact ⟨l, drain_link_up_loop_step_nothing l l ip now hpull, hzero, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    intro l ip now hlen hstart hlnow hnow
    have hne : ¬ (l.owed_up_len = 0#usize) := by
      intro heq; scalar_tac
    have hadv : ∃ l1, fictionet_layer_link.Link.advance
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8
        l now = ok l1 ∧
        l1.now.val < l1.due.val ∧
        l1.owed_up = l.owed_up ∧
        l1.owed_up_start = l.owed_up_start ∧
        l1.owed_up_len = l.owed_up_len ∧
        l1.owed_len = l.owed_len ∧
        l1.owed = l.owed ∧
        l1.owed_start = l.owed_start ∧
        l1.due = l.due ∧
        l1.arp_due = l.arp_due ∧
        l1.nd = l.nd := by
      unfold fictionet_layer_link.Link.advance
      by_cases hgt : now > l.now
      · exact ⟨{ l with now := now }, by simp [hgt], hnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨l, by simp [hgt], hlnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨l1, hl1, hl1now, hup, hust, hulen, holen, ho, host, hdue, harp, hnd⟩ := hadv
    have hnotdue : ¬ (l1.now ≥ l1.due) := by scalar_tac
    have hne1 : ¬ (l1.owed_up_len = 0#usize) := by rw [hulen]; exact hne
    have hust_lt : l1.owed_up_start.val < 16 := by rw [hust]; exact hstart
    obtain ⟨item, hitem, _⟩ := ok_of_spec
      (Std.Array.index_usize_spec l1.owed_up l1.owed_up_start (by simp [l1.owed_up.property]; exact hust_lt))
    obtain ⟨next_start, hnext_start, hnext_lt⟩ := after_owed_up_lt l1.owed_up_start hust_lt
    obtain ⟨new_len, hnew_len, hnew_len_val⟩ := ok_of_spec
      (Usize.sub_spec (x := l1.owed_up_len) (y := 1#usize) (by scalar_tac))
    have hnew_m : new_len.val = m := by scalar_tac
    let l2 := { l1 with owed_up_start := next_start, owed_up_len := new_len }
    obtain ⟨l', hl', hl'up, hl'olen, hl'o, hl'ost, hl'due, hl'arp, hl'nd⟩ :=
      ih l2 ip now hnew_m hnext_lt hl1now (by dsimp [l2]; rw [hdue]; exact hnow)
    have hpull_eq :
        ∃ rec,
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
            fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8
            l now = ok (.Up rec, l2) ∧
          deliver_link_up_notice ip now rec = ok (true, ip) := by
      cases item with
      | Address r =>
        refine ⟨.Address r, ?_, deliver_link_up_notice_address ip now r⟩
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        simp only [hne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold fictionet_layer_link.Link.pull_owed
        rw [hl1]
        simp only [Std.bind_tc_ok, Std.bind_ok, hnotdue, ↓reduceIte, hne1, hitem, hnext_start, hnew_len, l2]
      | Parameters p =>
        refine ⟨.Parameters p, ?_, deliver_link_up_notice_parameters ip now p⟩
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        simp only [hne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold fictionet_layer_link.Link.pull_owed
        rw [hl1]
        simp only [Std.bind_tc_ok, Std.bind_ok, hnotdue, ↓reduceIte, hne1, hitem, hnext_start, hnew_len, l2]
      | Unreachable hop =>
        obtain ⟨es, hes⟩ := empty_packet_slice_ok
        refine ⟨.Unreachable { next_hop := .V6 (core.num.U128.to_be_bytes hop), packet := es },
          ?_, deliver_link_up_notice_unreachable ip now _⟩
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        simp only [hne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold fictionet_layer_link.Link.pull_owed
        rw [hl1]
        simp only [Std.bind_tc_ok, Std.bind_ok, hnotdue, ↓reduceIte, hne1, hitem, hnext_start, hnew_len, lift, hes, l2]
    obtain ⟨rec, hpull, hnot⟩ := hpull_eq
    refine ⟨l', ?_, hl'up, by rw [hl'olen]; exact holen, by rw [hl'o]; exact ho,
      by rw [hl'ost]; exact host, by rw [hl'due]; exact hdue, by rw [hl'arp]; exact harp,
      by rw [hl'nd]; exact hnd⟩
    rw [drain_link_up_loop_step_up l l2 ip now rec hpull hnot]
    exact hl'

private theorem ready_owed_offset_zero
    (l : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))
    (hzero : l.owed_len = 0#usize) :
    fictionet_layer_link.discovery.Link.ready_owed_offset
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8
      l = ok 0#usize := by
  unfold fictionet_layer_link.discovery.Link.ready_owed_offset
  change (do
    let places ← ok l.owed.to_slice
    let size := Slice.len places
    fictionet_layer_link.discovery.Link.ready_owed_offset_loop l.owed_start l.owed_len places size 0#usize) = ok 0#usize
  simp only [Std.bind_tc_ok, Std.bind_ok, hzero]
  rw [fictionet_layer_link.discovery.Link.ready_owed_offset_loop]
  simp

private theorem u64_le_max (x : U64) : x.val ≤ core.num.U64.MAX.val := by
  have hmax : core.num.U64.MAX = 18446744073709551615#u64 := rfl
  rw [hmax]
  scalar_tac

/-- Draining `Link`'s `owed_up` queue empties `owed_up_len`, refreshes
    `link_due = min(link.due, link.arp_due)`, preserves the host's RFC 4861
    §6.3.2 link parameters (`Link.Nd.Host.Variables.parameters`), and leaves
    `Stack.next_poll_ms` quiescent (never busy-polling at `last_now`) when no
    outbound link work or earlier timers are pending — over every host config. -/
theorem drain_link_up_quiescent_rfc (s : Stack)
    (hstart : s.link.owed_up_start.val < 16)
    (hlnow : s.link.now.val < s.link.due.val)
    (hnow : s.last_now.val < s.link.due.val)
    (harp : s.last_now.val < s.link.arp_due.val)
    (howed : s.link.owed_len = 0#usize)
    (hicmp : s.ip.host.icmp.len = 0#usize)
    (hreasm : s.ip.reasm.earliest = core.num.U64.MAX)
    (hwant : s.ip.host.want_wake = core.num.U64.MAX) :
    ∃ s', Stack.drain_link_up s = ok s' ∧
      s'.link.owed_up_len = 0#usize ∧
      s'.link_due.val = min s'.link.due.val s'.link.arp_due.val ∧
      Link.Nd.Host.Variables.parameters
        ⟨s'.link.nd.link_mtu.val, s'.link.nd.cur_hop_limit.val,
         s'.link.nd.base_reachable_ms.val, s'.link.nd.reachable_ms.val,
         s'.link.nd.retrans_ms.val⟩ =
      Link.Nd.Host.Variables.parameters
        ⟨s.link.nd.link_mtu.val, s.link.nd.cur_hop_limit.val,
         s.link.nd.base_reachable_ms.val, s.link.nd.reachable_ms.val,
         s.link.nd.retrans_ms.val⟩ ∧
      (∀ w, Stack.next_poll_ms s' s'.last_now core.num.U64.MAX = ok (some w) →
        s'.last_now.val < w.val) := by
  obtain ⟨l', hl', hup0, holen, _, _, hdue, harp_eq, hnd_eq⟩ :=
    drain_link_up_loop_spec s.link.owed_up_len.val s.link s.ip s.last_now rfl hstart hlnow hnow
  let ld := if l'.due < l'.arp_due then l'.due else l'.arp_due
  let s' : Stack := { s with link := l', ip := s.ip, link_due := ld }
  have hsync : Stack.sync_link_due { s with link := l', ip := s.ip } = ok s' := by
    unfold Stack.sync_link_due
    by_cases hlt : l'.due < l'.arp_due <;> simp [s', ld, hlt]
  have hld_val : s'.link_due.val = min s'.link.due.val s'.link.arp_due.val := by
    dsimp [s', ld]
    by_cases hlt : l'.due < l'.arp_due
    · have : l'.due.val < l'.arp_due.val := hlt
      simp [hlt]; omega
    · have : ¬ (l'.due.val < l'.arp_due.val) := hlt
      simp [hlt]; omega
  have hdrain : Stack.drain_link_up s = ok s' := by
    unfold Stack.drain_link_up
    rw [hl']
    simp only [Std.bind_tc_ok, Std.bind_ok]
    exact hsync
  have hlw : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8
      s'.link = ok (if s'.link.arp_due < s'.link.due then s'.link.arp_due else s'.link.due) := by
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
    have hlo0 : s'.link.owed_len = 0#usize := by dsimp [s']; rw [holen]; exact howed
    have hup0' : s'.link.owed_up_len = 0#usize := hup0
    rw [ready_owed_offset_zero s'.link hlo0]
    simp only [Std.bind_tc_ok, Std.bind_ok, hup0', hlo0,
      show ¬ (0#usize < 0#usize) by decide, show ¬ (0#usize > 0#usize) by decide,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : s'.link.arp_due < s'.link.due <;> simp [hlt]
  have hiw : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000
      s'.ip = ok core.num.U64.MAX := by
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      fictionet_layer_ip.reasm.Reassembly.wake
    have h0 : ¬ (0#usize > 0#usize) := by decide
    simp [s', hicmp, hreasm, hwant, h0]
  let lw := if s'.link.arp_due < s'.link.due then s'.link.arp_due else s'.link.due
  have hlw_gt : s'.last_now.val < lw.val := by
    dsimp [lw, s']
    rw [hdue, harp_eq]
    by_cases hlt : s.link.arp_due < s.link.due <;> simp [hlt, hnow, harp]
  have hlw_min_max : (if lw < core.num.U64.MAX then ok lw else ok core.num.U64.MAX) = ok lw := by
    by_cases hlt : lw < core.num.U64.MAX
    · simp [hlt]
    · have hle := u64_le_max lw
      have hmax : lw = core.num.U64.MAX := UScalar.eq_of_val_eq (by
        have hnot : ¬ (lw.val < core.num.U64.MAX.val) := hlt
        omega)
      simp [hlt, hmax]
  have hlower : Stack.lower_wake s' = ok lw := by
    unfold Stack.lower_wake
    rw [hlw]
    simp only [Std.bind_tc_ok, Std.bind_ok]
    rw [hiw]
    simp only [Std.bind_tc_ok, Std.bind_ok]
    exact hlw_min_max
  have hparams :
      Link.Nd.Host.Variables.parameters
        ⟨s'.link.nd.link_mtu.val, s'.link.nd.cur_hop_limit.val,
         s'.link.nd.base_reachable_ms.val, s'.link.nd.reachable_ms.val,
         s'.link.nd.retrans_ms.val⟩ =
      Link.Nd.Host.Variables.parameters
        ⟨s.link.nd.link_mtu.val, s.link.nd.cur_hop_limit.val,
         s.link.nd.base_reachable_ms.val, s.link.nd.reachable_ms.val,
         s.link.nd.retrans_ms.val⟩ := by
    dsimp [s']
    rw [hnd_eq]
  refine ⟨s', hdrain, hup0, hld_val, hparams, ?_⟩
  intro w hnext
  unfold Stack.next_poll_ms Stack.clamped_now at hnext
  have hnot_self : ¬ (s'.last_now < s'.last_now) := by scalar_tac
  simp only [hnot_self, ↓reduceIte, Std.bind_tc_ok, Std.bind_ok, hlower] at hnext
  rw [hlw_min_max] at hnext
  simp only [Std.bind_tc_ok, Std.bind_ok] at hnext
  by_cases hmax : lw = core.num.U64.MAX
  · simp [hmax] at hnext
  · have hnotlt : ¬ (lw < s'.last_now) := by scalar_tac
    simp only [hmax, hnotlt, ↓reduceIte, ok.injEq, Option.some.injEq] at hnext
    rw [← hnext]
    exact hlw_gt

/-- Whenever `link_due` caches `min(link.due, link.arp_due)` and `owed_up_len = 0`,
    any `Link.wake ≤ last_now` (whether from ND/DAD timers, ARP expiry via
    `arp_due`, or ready owed frames) and any expired RFC 4861 §7.2.2
    `Link.Nd.Host.NsSpacing` retransmission deadline makes
    `tx.Stack.needs_link_drain` return `ok true` — over every host config. -/
theorem needs_link_drain_complete_rfc (s : Stack)
    (hcache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (hup : s.link.owed_up_len = 0#usize) :
    (∀ w,
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8
        s.link = ok w →
      w.val ≤ s.last_now.val →
      tx.Stack.needs_link_drain s = ok true) ∧
    (∀ lastSent,
      s.link.due.val = lastSent + s.link.nd.retrans_ms.val →
      Link.Nd.Host.NsSpacing s.link.nd.retrans_ms.val [lastSent, s.last_now.val] →
      tx.Stack.needs_link_drain s = ok true) := by
  constructor
  · intro w hwake hdue
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake at hwake
    rw [do_eq_ok_iff] at hwake
    obtain ⟨off, _, hbranch⟩ := hwake
    rw [hup] at hbranch
    unfold tx.Stack.needs_link_drain
    by_cases hlt : off < s.link.owed_len
    · have hpos : s.link.owed_len > 0#usize := by scalar_tac
      simp [hpos]
    · simp only [hlt, decide_false, Bool.false_or, show ¬ (0#usize > 0#usize) by decide,
        ↓reduceIte] at hbranch
      have hw_min : w.val = min s.link.due.val s.link.arp_due.val := by
        by_cases ha : s.link.arp_due < s.link.due
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hbranch
          have : s.link.arp_due.val < s.link.due.val := ha
          rw [← hbranch]; omega
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hbranch
          have : ¬ (s.link.arp_due.val < s.link.due.val) := ha
          rw [← hbranch]; omega
      have hge : s.last_now >= s.link_due := by
        show s.link_due.val ≤ s.last_now.val
        omega
      simp [hge]
  · intro lastSent hdue hsp
    unfold Link.Nd.Host.NsSpacing at hsp
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hsp
    have hge : s.last_now >= s.link_due := by
      show s.link_due.val ≤ s.last_now.val
      have h1 := hsp.1
      omega
    unfold tx.Stack.needs_link_drain
    simp [hge]

/-- `tx.Stack.has_link_owed` returns `ok true` iff `ready_owed_offset` finds
    a ready entry (`off < owed_len`, implying RFC 4861 §7.2.2
    `Link.Nd.Host.QueueCapacity owed_len`), and agrees strictly with
    `Link.wake = ok 0` when no timers or up-notices are pending — over every
    host config. Unresolved `Owed::Nd { Resolve }` entries never cause a false
    positive. -/
theorem has_link_owed_iff_ready_rfc (s : Stack)
    (hup : s.link.owed_up_len = 0#usize)
    (hdue : s.link.due = core.num.U64.MAX)
    (harp : s.link.arp_due = core.num.U64.MAX) :
    (tx.Stack.has_link_owed s = ok true ↔
      ∃ off,
        fictionet_layer_link.discovery.Link.ready_owed_offset
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8
          s.link = ok off ∧
        off.val < s.link.owed_len.val ∧
        Link.Nd.Host.QueueCapacity s.link.owed_len.val) ∧
    (tx.Stack.has_link_owed s = ok true ↔
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8
        s.link = ok 0#u64) := by
  constructor
  · unfold tx.Stack.has_link_owed
    by_cases hpos : s.link.owed_len > 0#usize
    · simp only [hpos, ↓reduceIte]
      rw [do_eq_ok_iff]
      constructor
      · rintro ⟨off, hoff, hlt⟩
        simp only [ok.injEq, decide_eq_true_eq] at hlt
        exact ⟨off, hoff, hlt, by unfold Link.Nd.Host.QueueCapacity; scalar_tac⟩
      · rintro ⟨off, hoff, hlt, _⟩
        refine ⟨off, hoff, ?_⟩
        simp only [ok.injEq, decide_eq_true_eq]
        exact hlt
    · simp only [hpos, ↓reduceIte, ok.injEq, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro off _ hlt _
      scalar_tac
  · unfold tx.Stack.has_link_owed
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
    by_cases hpos : s.link.owed_len > 0#usize
    · simp only [hpos, ↓reduceIte]
      rw [do_eq_ok_iff, do_eq_ok_iff]
      constructor
      · rintro ⟨off, hoff, hlt⟩
        simp only [ok.injEq, decide_eq_true_eq] at hlt
        refine ⟨off, hoff, ?_⟩
        simp [hlt]
      · rintro ⟨off, hoff, hw⟩
        simp only [hup, hdue, harp, show ¬ (0#usize > 0#usize) by decide,
          show ¬ (core.num.U64.MAX < core.num.U64.MAX) by decide, Bool.or_false] at hw
        by_cases hlt : off < s.link.owed_len
        · exact ⟨off, hoff, by simp [hlt]⟩
        · simp only [hlt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            Result.ok.injEq] at hw
          exact absurd hw (by decide)
    · have hzero : s.link.owed_len = 0#usize := by scalar_tac
      rw [ready_owed_offset_zero s.link hzero]
      have hne : core.num.U64.MAX ≠ 0#u64 := by decide
      simp [hpos, hzero, hup, hdue, harp, hne]

private theorem ofWire_toNat (b : U8) : (Link.ofWire b).toNat = b.val := by
  unfold Link.ofWire
  exact UInt8.toNat_ofBitVec

private theorem byteAt_map_ofWire (l : List U8) (i : Nat) (hi : i < l.length) :
    Link.byteAt (l.map Link.ofWire) i = (l[i]'hi).val := by
  unfold Link.byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp [ofWire_toNat]

private theorem slice_index_val (frame : Slice U8) (n : Nat) (i : Usize)
    (hn : i.val = n) (hi : n < frame.val.length) :
    Slice.index_usize frame i = ok (frame.val[n]'hi) := by
  have hi' : i.val < frame.val.length := by rw [hn]; exact hi
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec frame i hi')
  rw [hb, hbv]
  congr 1
  simp [hn]

private theorem lor_shift8_add (a b : Nat) (hb : b < 256) :
    (a * 256) ||| b = a * 256 + b := by
  have hshift : a * 256 = a <<< 8 := by rw [Nat.shiftLeft_eq]
  rw [hshift]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi8 : i < 8
  · have h1 : (a <<< 8).testBit i = false := by
      rw [Nat.testBit_shiftLeft]; simp [show ¬ (8 ≤ i) by omega]
    have hadd : ((a <<< 8) + b).testBit i = b.testBit i := by
      rw [Nat.shiftLeft_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have hd : 2 ^ i ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨k, hk⟩ := hd
      have hk2 : 2 ∣ k := by
        have h2 : 2 ^ (i + 1) ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.pow_succ, hk] at h2
        exact (Nat.mul_dvd_mul_iff_left hpos).mp h2
      have hdiv : (a * 2 ^ 8 + b) / 2 ^ i = a * k + b / 2 ^ i := by
        rw [hk, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc,
          Nat.mul_add_div hpos]
      rw [hdiv]
      obtain ⟨m, rfl⟩ := hk2
      have hmod : (a * (2 * m) + b / 2 ^ i) % 2 = (b / 2 ^ i) % 2 := by
        rw [Nat.mul_left_comm a 2 m, Nat.mul_add_mod]
      rw [hmod]
    rw [h1, Bool.false_or, hadd]
  · have hpow_le : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have h2 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow_le)
    have hadd : ((a <<< 8) + b).testBit i = (a <<< 8).testBit i := by
      rw [Nat.shiftLeft_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      have hpos8 : 0 < 2 ^ 8 := by decide
      have hd : 2 ^ 8 ∣ 2 ^ i := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨k, hk⟩ := hd
      have hdiv1 : (a * 2 ^ 8 + b) / 2 ^ i = (a * 2 ^ 8) / 2 ^ i := by
        rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have h1 : (a * 2 ^ 8 + b) / 2 ^ 8 = a := by
          rw [Nat.mul_comm a (2 ^ 8), Nat.mul_add_div hpos8]; omega
        have h2 : (a * 2 ^ 8) / 2 ^ 8 = a := Nat.mul_div_cancel a hpos8
        rw [h1, h2]
      rw [hdiv1]
    rw [h2, Bool.or_false, hadd]

private theorem u16_be_shift (hi lo : U8) :
    ∃ sh : U16,
      (UScalar.cast .U16 hi) <<< 8#i32 = ok sh ∧
      (sh ||| UScalar.cast .U16 lo).val = hi.val * 256 + lo.val := by
  have hcast_hi : (UScalar.cast .U16 hi).val = hi.val := by scalar_tac
  have hcast_lo : (UScalar.cast .U16 lo).val = lo.val := by scalar_tac
  obtain ⟨sh, hsh, _, hsh_bv⟩ := ok_of_spec
    (U16.ShiftLeft_IScalar_spec (UScalar.cast .U16 hi) 8#i32 (by scalar_tac) (by scalar_tac))
  refine ⟨sh, hsh, ?_⟩
  have hhi : hi.val < 256 := by scalar_tac
  have hlo : lo.val < 256 := by scalar_tac
  have hsh_val : sh.val = hi.val * 256 := by
    have hbv : sh.bv = (UScalar.cast .U16 hi).bv <<< (8 : Nat) := by simpa using hsh_bv
    change sh.bv.toNat = hi.val * 256
    rw [hbv, BitVec.toNat_shiftLeft]
    have hcv : (UScalar.cast .U16 hi).bv.toNat = hi.val := hcast_hi
    have hpow : 2 ^ UScalarTy.U16.numBits = 65536 := rfl
    rw [hcv, hpow, Nat.shiftLeft_eq]
    omega
  change (sh.bv ||| (UScalar.cast .U16 lo).bv).toNat = hi.val * 256 + lo.val
  rw [BitVec.toNat_or]
  have h1 : sh.bv.toNat = hi.val * 256 := hsh_val
  have h2 : (UScalar.cast .U16 lo).bv.toNat = lo.val := hcast_lo
  rw [h1, h2]
  exact lor_shift8_add hi.val lo.val hlo

/-- `is_complete_short_eth` accepts only short virtual-NIC frames in
    `[14, Link.Eth.minFrameNoFcs)` whose inner protocol payload is complete:
    for ARP (`0x0806`), iff `Link.Arp.decode` succeeds with positive `ar$hln`
    and `ar$pln`; for IPv6 (`0x86DD`), rejecting `payload_len == 0` when
    `next_header != 59` (RFC 8200 §4.7 / RFC 2675). -/
theorem short_eth_pad_sound_and_runt_rejected_rfc (frame : Slice U8) :
    (is_complete_short_eth frame = ok true →
      14 ≤ frame.val.length ∧ frame.val.length < Link.Eth.minFrameNoFcs) ∧
    (14 ≤ frame.val.length →
      frame.val.length < Link.Eth.minFrameNoFcs →
      Link.be16At (frame.val.map Link.ofWire) 12 = Link.Eth.etherTypeArp →
      (is_complete_short_eth frame = ok true ↔
        ∃ pkt, Link.Arp.decode ((frame.val.drop 14).map Link.ofWire) = .ok pkt ∧
          0 < pkt.sha.length ∧ 0 < pkt.spa.length)) ∧
    (54 ≤ frame.val.length →
      frame.val.length < Link.Eth.minFrameNoFcs →
      Link.be16At (frame.val.map Link.ofWire) 12 = Link.Eth.etherTypeIPv6 →
      Link.be16At (frame.val.map Link.ofWire) 18 = 0 →
      Link.byteAt (frame.val.map Link.ofWire) 20 ≠ 59 →
      is_complete_short_eth frame = ok false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hok
    unfold is_complete_short_eth at hok
    simp only [fictionet_layer_link.HEADER, fictionet_layer_link.MIN_FRAME] at hok
    by_cases hbounds : ((Slice.len frame < 14#usize) || (Slice.len frame >= 60#usize)) = true
    · rw [hbounds] at hok
      simp at hok
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbounds
      unfold Link.Eth.minFrameNoFcs
      have hlen : (Slice.len frame).val = frame.val.length := rfl
      have h1 : ¬ (frame.val.length < 14) := by
        intro hc; exact hbounds.1 (by scalar_tac)
      have h2 : ¬ (60 ≤ frame.val.length) := by
        intro hc; exact hbounds.2 (by scalar_tac)
      omega
  · intro hge hlt harp
    unfold Link.Eth.minFrameNoFcs at hlt
    unfold Link.Eth.etherTypeArp Link.be16At at harp
    have h12 : 12 < frame.val.length := by omega
    have h13 : 13 < frame.val.length := by omega
    rw [byteAt_map_ofWire frame.val 12 h12, byteAt_map_ofWire frame.val 13 h13] at harp
    obtain ⟨sh, hsh, hor_val⟩ := u16_be_shift (frame.val[12]'h12) (frame.val[13]'h13)
    have houter_eq : (sh ||| UScalar.cast .U16 (frame.val[13]'h13)) = 2054#u16 := by scalar_tac
    have hbounds : ((Slice.len frame < 14#usize) || (Slice.len frame >= 60#usize)) = false := by
      have : (Slice.len frame).val = frame.val.length := rfl
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> scalar_tac
    have h14_8 : (14#usize + 8#usize : Result Usize) = ok 22#usize :=
      usize_add_eq 14#usize 8#usize 22#usize rfl
    unfold is_complete_short_eth
    simp only [fictionet_layer_link.HEADER, fictionet_layer_link.MIN_FRAME,
      hbounds, Bool.false_eq_true, ↓reduceIte,
      slice_index_val frame 12 12#usize rfl h12, slice_index_val frame 13 13#usize rfl h13,
      lift, Std.bind_tc_ok, Std.bind_ok, hsh, houter_eq,
      show ¬ (2054#u16 = 33024#u16) by decide, h14_8]
    by_cases h22 : Slice.len frame < 22#usize
    · have hlen_lt : frame.val.length < 22 := by
        have : (Slice.len frame).val = frame.val.length := rfl
        scalar_tac
      simp only [h22, ↓reduceIte, Result.ok.injEq, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro pkt hdec
      unfold Link.Arp.decode at hdec
      have hdlen : ((frame.val.drop 14).map Link.ofWire).length < 8 := by simp; omega
      simp only [hdlen, ↓reduceIte] at hdec
      cases hdec
    · have hlen_ge : 22 ≤ frame.val.length := by
        have : (Slice.len frame).val = frame.val.length := rfl
        scalar_tac
      have h18 : 18 < frame.val.length := by omega
      have h19 : 19 < frame.val.length := by omega
      have h14_4 : (14#usize + 4#usize : Result Usize) = ok 18#usize :=
        usize_add_eq 14#usize 4#usize 18#usize rfl
      have h14_5 : (14#usize + 5#usize : Result Usize) = ok 19#usize :=
        usize_add_eq 14#usize 5#usize 19#usize rfl
      simp only [h22, ↓reduceIte, h14_4, h14_5,
        Std.bind_tc_ok, Std.bind_ok,
        slice_index_val frame 18 18#usize rfl h18,
        slice_index_val frame 19 19#usize rfl h19, lift]
      set hlen : Usize := UScalar.cast .Usize (frame.val[18]'h18)
      set plen : Usize := UScalar.cast .Usize (frame.val[19]'h19)
      have hh_val : hlen.val = (frame.val[18]'h18).val := by scalar_tac
      have hp_val : plen.val = (frame.val[19]'h19).val := by scalar_tac
      have hh_lt : hlen.val < 256 := by scalar_tac
      have hp_lt : plen.val < 256 := by scalar_tac
      obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := hlen) (by scalar_tac))
      obtain ⟨t2, ht2, ht2v⟩ := ok_of_spec (Usize.add_spec (x := 22#usize) (y := t1) (by scalar_tac))
      obtain ⟨t3, ht3, ht3v⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := plen) (by scalar_tac))
      obtain ⟨t4, ht4, ht4v⟩ := ok_of_spec (Usize.add_spec (x := t2) (y := t3) (by scalar_tac))
      rw [ht1]
      simp only [Std.bind_tc_ok, Std.bind_ok]
      rw [ht2]
      simp only [Std.bind_tc_ok, Std.bind_ok]
      rw [ht3]
      simp only [Std.bind_tc_ok, Std.bind_ok]
      rw [ht4]
      simp only [Std.bind_tc_ok, Std.bind_ok, ok.injEq, Bool.and_eq_true, decide_eq_true_eq]
      have ht4_eq : t4.val = 22 + 2 * hlen.val + 2 * plen.val := by scalar_tac
      have hdrop_len : ((frame.val.drop 14).map Link.ofWire).length = frame.val.length - 14 := by simp
      have hbyte4 : Link.byteAt ((frame.val.drop 14).map Link.ofWire) 4 = hlen.val := by
        rw [byteAt_map_ofWire (frame.val.drop 14) 4 (by simp; omega)]
        simp [hh_val]
      have hbyte5 : Link.byteAt ((frame.val.drop 14).map Link.ofWire) 5 = plen.val := by
        rw [byteAt_map_ofWire (frame.val.drop 14) 5 (by simp; omega)]
        simp [hp_val]
      unfold Link.Arp.decode
      simp only [show ¬ (((frame.val.drop 14).map Link.ofWire).length < 8) by omega, ↓reduceIte,
        hbyte4, hbyte5]
      constructor
      · rintro ⟨⟨hh0, hp0⟩, hlen_ok⟩
        have hlen_ok' : t4.val ≤ frame.val.length := by
          have : (Slice.len frame).val = frame.val.length := rfl
          scalar_tac
        have hnot_trunc : ¬ (((frame.val.drop 14).map Link.ofWire).length < 8 + 2 * hlen.val + 2 * plen.val) := by
          omega
        simp only [hnot_trunc, ↓reduceIte]
        refine ⟨_, rfl, ?_, ?_⟩
        · simp [Link.slice, hdrop_len]; scalar_tac
        · simp [Link.slice, hdrop_len]; scalar_tac
      · rintro ⟨pkt, hdec, hsha, hspa⟩
        by_cases htrunc : ((frame.val.drop 14).map Link.ofWire).length < 8 + 2 * hlen.val + 2 * plen.val
        · simp only [htrunc, ↓reduceIte] at hdec
          cases hdec
        · simp only [htrunc, ↓reduceIte, Except.ok.injEq] at hdec
          subst hdec
          rw [hdrop_len] at htrunc
          simp only [Link.slice, List.length_take, List.length_drop, hdrop_len] at hsha hspa
          have hfl : (Slice.len frame).val = frame.val.length := rfl
          refine ⟨⟨by scalar_tac, by scalar_tac⟩, by scalar_tac⟩
  · intro h54 hlt hv6 hpay hnh
    unfold Link.Eth.minFrameNoFcs at hlt
    unfold Link.Eth.etherTypeIPv6 Link.be16At at hv6
    unfold Link.be16At at hpay
    have h12 : 12 < frame.val.length := by omega
    have h13 : 13 < frame.val.length := by omega
    have h18 : 18 < frame.val.length := by omega
    have h19 : 19 < frame.val.length := by omega
    have h20 : 20 < frame.val.length := by omega
    rw [byteAt_map_ofWire frame.val 12 h12, byteAt_map_ofWire frame.val 13 h13] at hv6
    rw [byteAt_map_ofWire frame.val 18 h18, byteAt_map_ofWire frame.val 19 h19] at hpay
    rw [byteAt_map_ofWire frame.val 20 h20] at hnh
    obtain ⟨sh, hsh, hor_val⟩ := u16_be_shift (frame.val[12]'h12) (frame.val[13]'h13)
    have houter_eq : (sh ||| UScalar.cast .U16 (frame.val[13]'h13)) = 34525#u16 := by scalar_tac
    obtain ⟨psh, hpsh, hpor_val⟩ := u16_be_shift (frame.val[18]'h18) (frame.val[19]'h19)
    have hpay_eq : (psh ||| UScalar.cast .U16 (frame.val[19]'h19)) = 0#u16 := by scalar_tac
    have hbounds : ((Slice.len frame < 14#usize) || (Slice.len frame >= 60#usize)) = false := by
      have : (Slice.len frame).val = frame.val.length := rfl
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> scalar_tac
    have hnot54 : ¬ (Slice.len frame < 54#usize) := by
      have : (Slice.len frame).val = frame.val.length := rfl
      scalar_tac
    have hcast0 : UScalar.cast .Usize 0#u16 = 0#usize := by scalar_tac
    have hnh_ne : ¬ ((frame.val[20]'h20) = 59#u8) := by
      intro heq
      have : (frame.val[20]'h20).val = 59 := by scalar_tac
      exact hnh this
    have h14_40 : (14#usize + 40#usize : Result Usize) = ok 54#usize :=
      usize_add_eq 14#usize 40#usize 54#usize rfl
    have h14_4 : (14#usize + 4#usize : Result Usize) = ok 18#usize :=
      usize_add_eq 14#usize 4#usize 18#usize rfl
    have h14_5 : (14#usize + 5#usize : Result Usize) = ok 19#usize :=
      usize_add_eq 14#usize 5#usize 19#usize rfl
    have h14_6 : (14#usize + 6#usize : Result Usize) = ok 20#usize :=
      usize_add_eq 14#usize 6#usize 20#usize rfl
    have h54_0 : (54#usize + 0#usize : Result Usize) = ok 54#usize :=
      usize_add_eq 54#usize 0#usize 54#usize rfl
    unfold is_complete_short_eth
    simp only [fictionet_layer_link.HEADER, fictionet_layer_link.MIN_FRAME,
      hbounds, Bool.false_eq_true, ↓reduceIte,
      slice_index_val frame 12 12#usize rfl h12, slice_index_val frame 13 13#usize rfl h13,
      lift, Std.bind_tc_ok, Std.bind_ok, hsh, houter_eq,
      show ¬ (34525#u16 = 33024#u16) by decide,
      show ¬ (34525#u16 = 2054#u16) by decide,
      show ¬ (34525#u16 = 2048#u16) by decide,
      h14_40, hnot54, h14_4, h14_5, h14_6,
      slice_index_val frame 18 18#usize rfl h18,
      slice_index_val frame 19 19#usize rfl h19,
      slice_index_val frame 20 20#usize rfl h20,
      hpsh, hpay_eq, hcast0, h54_0,
      show ¬ (0#usize > 0#usize) by decide, hnh_ne, decide_false, Bool.false_or, Bool.false_and]

/-- Corollary of `short_eth_pad_sound_and_runt_rejected_rfc` for untagged
    short Ethernet ARP frames (`0x0806`), used to witness both acceptance of
    complete 42-byte ARP frames and rejection of truncated ARP frames. -/
theorem short_eth_accepts_complete_arp_rfc (frame : Slice U8)
    (hge : 14 ≤ frame.val.length)
    (hlt : frame.val.length < Link.Eth.minFrameNoFcs)
    (harp : Link.be16At (frame.val.map Link.ofWire) 12 = Link.Eth.etherTypeArp) :
    is_complete_short_eth frame = ok true ↔
      ∃ pkt, Link.Arp.decode ((frame.val.drop 14).map Link.ofWire) = .ok pkt ∧
        0 < pkt.sha.length ∧ 0 < pkt.spa.length :=
  (short_eth_pad_sound_and_runt_rejected_rfc frame).2.1 hge hlt harp

end StackDifftest
