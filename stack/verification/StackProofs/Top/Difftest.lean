import LinkLayer.Effect.Prepare
import FictionetStack
import TcpLayer.Effect.Conn.Constants
import Link.Facts.Core
import Link.Facts.NdHost
import Ip.Facts.ProtoSpec
import IpLayer.Effect.ArenasFit
import IpLayer.Effect.HostNew
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import IpLayer.Lemmas.Host.HostJoinGroup6
import IpLayer.Effect.HostNew
import IpLayer.Effect.New
import IpLayer.Lemmas.V4.Refused
import IpLayer.Step.DropTo
import IpLayer.Step.Prepare
import IpLayer.Step.Send
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Failure
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Step.Nd.Core
import LinkLayer.Top.Nd.Bridge
import TcpProtoSpec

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
3. **Ready owed probe (`has_link_owed_iff_ready_rfc`)**:
   `tx.Stack.has_link_owed` agrees strictly with positive owed-ring occupancy
   (`Link.Nd.Host.QueueCapacity owed_len`) and with `Link.wake = ok 0` when no
   timers or up-notices are pending; every queued reply carries its link
   destination and is immediately selectable by `Link.prepare`.
4. **Virtual-NIC short-frame padding boundary (`short_eth_pad_sound_and_runt_rejected_rfc`)**:
   `is_complete_short_eth` accepts only frames in `[14, Link.Eth.minFrameNoFcs)`
   whose inner payload is self-delimited and complete: for ARP (`0x0806`),
   iff `Link.Arp.decode` succeeds with nonzero `ar$hln` and `ar$pln`; for
   IPv6 (`0x86DD`), rejecting `payload_len == 0` when `next_header != 59`
   (RFC 8200 §4.7 / RFC 2675). -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- A bound on `max now clock` bounds the clock a call at `now` runs at: `call_time` reads `now` as at most
`u64::MAX - 1`. -/
private theorem callTime_max_lt {now clock bound : Nat} (h : max now clock < bound) :
    max (min now (U64.max - 1)) clock < bound := by
  omega

private abbrev StackIp := fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
  (Std.Array fictionet_layer_ip.Cidr6 4#usize) (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
  (Std.Array fictionet_layer_ip.routes.Route6 8#usize) (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
  (Std.Array U8 7280#usize) (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem do_eq_ok_iff {α β : Type} (m : Result α) (f : α → Result β) (b : β) :
    (do let y ← m; f y) = ok b ↔ ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a =>
    change (do let y ← Result.ok a; f y) = ok b ↔ ∃ a', Result.ok a = ok a' ∧ f a' = ok b
    simp
  | vis e k =>
    change (do let y ← Result.vis e k; f y) = ok b ↔ ∃ a', Result.vis e k = ok a' ∧ f a' = ok b
    simp
  | div =>
    change (do let y ← Result.div; f y) = ok b ↔ ∃ a', Result.div = ok a' ∧ f a' = ok b
    simp

private theorem bind_pair_ok {α β γ : Type} {m : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} (hm : m = ok (a, b)) :
    (do let (x, y) ← m; f x y) = f a b := by
  rw [hm, Std.bind_ok]; rfl

private theorem bind_triple_ok {α β γ δ : Type} {m : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    {f : α → β → γ → Result δ} (hm : m = ok (a, b, c)) :
    (do let (x, y, z) ← m; f x y z) = f a b c := by
  rw [hm, Std.bind_ok]; rfl

private theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := b) (by scalar_tac))
  rw [hs]; congr 1; scalar_tac

private theorem deliver_link_up_notice_address
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) (r : fictionet_interface_packets.AddressReport) :
    deliver_link_up_notice ip now (.Address r) = ok (true, ip) := by
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive, IpLayerHost.call_time_eq]

private theorem payload_limits_exists (mtu : Usize) :
    ∃ sizes, fictionet_layer_ip.payload_limits mtu = ok sizes := by
  have length (n : Usize) : ∃ bytes, fictionet_interface_datagrams.length n = ok bytes := by
    unfold fictionet_interface_datagrams.length
    simp only [lift, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩
  have select (a b : Usize) : (if a < b then ok a else ok b) = ok (if a < b then a else b) := by
    split <;> rfl
  have max4 : (65535#usize - 20#usize : Result Usize) = ok 65515#usize := by
    obtain ⟨below, run, value⟩ := ok_of_spec
      (Usize.sub_spec (x := 65535#usize) (y := 20#usize) (by scalar_tac))
    have : below = 65515#usize := by scalar_tac
    rwa [this] at run
  unfold fictionet_layer_ip.payload_limits fictionet_layer_ip.LENGTH_MAX
    fictionet_layer_ip.v4.HEADER fictionet_layer_ip.v6.HEADER
    fictionet_proto_ip.ipv4.HEADER_MIN fictionet_proto_ip.ipv6.HEADER
  simp only [lift, Std.bind_ok, max4]
  rw [select, Std.bind_ok]
  obtain ⟨four, hfour⟩ := length _
  rw [hfour, Std.bind_ok, select, Std.bind_ok]
  obtain ⟨six, hsix⟩ := length _
  rw [hsix, Std.bind_ok]
  exact ⟨(four, six), rfl⟩

private theorem deliver_link_up_notice_parameters
    (ip : StackIp) (now : U64) (p : fictionet_interface_packets.LinkParameters) :
    ∃ ip', deliver_link_up_notice ip now (.Parameters p) = ok (true, ip') ∧
      ip'.reasm = ip.reasm ∧ ip'.host.icmp = ip.host.icmp ∧
      ip'.host.want_wake = ip.host.want_wake := by
  let mem := IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
  have readback : ∃ host, fictionet_layer_ip.Host.link_parameters mem ip.host p = ok host ∧
      host.icmp = ip.host.icmp ∧ host.want_wake = ip.host.want_wake := by
    unfold fictionet_layer_ip.Host.link_parameters
    simp only [lift, Std.bind_ok]
    by_cases valid : (UScalar.cast .Usize p.link_mtu : Usize) ≥ fictionet_layer_ip.v6.MTU_MIN
    · rw [ite_eq_left valid]
      let cap : U32 := if p.link_mtu > (UScalar.cast .U32 ip.host.config.mtu : U32)
        then UScalar.cast .U32 ip.host.config.mtu else p.link_mtu
      have capRead : (if p.link_mtu > (UScalar.cast .U32 ip.host.config.mtu : U32)
          then ok (UScalar.cast .U32 ip.host.config.mtu) else ok p.link_mtu) = ok cap := by
        unfold cap
        split <;> rfl
      rw [capRead, Std.bind_ok]
      let mtu : Usize := if cap = 0#u32 then ip.host.config.mtu else UScalar.cast .Usize cap
      have mtuRead : fictionet_layer_ip.Host.mtu6 mem { ip.host with link_mtu6 := cap } = ok mtu := by
        unfold fictionet_layer_ip.Host.mtu6 mtu
        split <;> rfl
      rw [mtuRead, Std.bind_ok]
      obtain ⟨⟨_, six⟩, hsize⟩ := payload_limits_exists mtu
      rw [hsize, Std.bind_ok]
      exact ⟨{ ip.host with payload_max := (ip.host.payload_max.1, six), link_mtu6 := cap }, rfl, rfl, rfl⟩
    · rw [ite_eq_right valid]
      exact ⟨ip.host, rfl, rfl, rfl⟩
  obtain ⟨host, run, queue, wake⟩ := readback
  refine ⟨{ ip with host := host }, ?_, rfl, queue, wake⟩
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive, IpLayerHost.call_time_eq,
    run, mem]

private theorem deliver_link_up_notice_unreachable
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    (hicmp : ip.host.icmp.len = 0#usize) :
    deliver_link_up_notice ip now (.Unreachable u) = ok (true, ip) := by
  -- With no ICMP message owed, dropping those owed to the unresolved hop changes nothing.
  have hloop : fictionet_layer_ip.icmp.Icmp.drop_to_loop
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      ip.host.icmp u.next_hop 0#usize 0#usize =
      ok (ip.host.icmp.queue, ip.host.icmp.bytes, ip.host.icmp.count, ip.host.icmp.size,
        ip.host.icmp.start, ip.host.icmp.len) := by
    rw [fictionet_layer_ip.icmp.Icmp.drop_to_loop]
    simp [hicmp]
  have hu : fictionet_layer_ip.Ip.unreachable
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      ip u.next_hop = ok ip := by
    unfold fictionet_layer_ip.Ip.unreachable fictionet_layer_ip.icmp.Icmp.drop_to
    rw [hloop]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive, IpLayerHost.call_time_eq,
    hu]

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- Delivering the actual unreachable notice filters just this next hop
from the IP FIFO. A surviving head stays at the front. -/
theorem deliver_link_up_notice_unreachable_filter
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State}
    (hinv : IpLayerSend.IpInv
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      c e4 e6 g4 g6 ip q) :
    let keep := IpLayerDropTo.Keep u.next_hop
    ∃ ip', deliver_link_up_notice ip now (.Unreachable u) = ok (true, ip') ∧
      ip'.host.now = ip.host.now ∧
      IpLayerSend.IpInv
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        c e4 e6 g4 g6 ip' { q with owed := q.owed.filter keep } ∧
      (∀ entry rest, q.owed = entry :: rest → keep entry = true →
        q.owed.filter keep = entry :: rest.filter keep) := by
  dsimp only
  obtain ⟨ip', hrun, hclock, hinv'⟩ := IpLayerDropTo.unreachable_spec _ c e4 e6 g4 g6 ip q hinv u.next_hop
  refine ⟨ip', ?_, hclock, hinv', ?_⟩
  · simp [deliver_link_up_notice,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive, IpLayerHost.call_time_eq,
      hrun]
  · intro entry rest hhead hkeep
    rw [hhead]
    simp [hkeep]

private theorem drain_link_up_loop_true
    (l : LinkLayerState.ArrayLink) (ip : StackIp) (failed : Bool) (now : U64) :
    Stack.drain_link_up_loop l ip failed now true = ok (l, ip, failed) := by
  rw [Stack.drain_link_up_loop]
  simp

private theorem drain_link_up_loop_step_nothing
    (l l1 : LinkLayerState.ArrayLink) (ip : StackIp) (failed : Bool) (now : U64)
    (hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      LinkLayerState.Mem l now = ok (.Nothing, l1)) :
    Stack.drain_link_up_loop l ip failed now false = ok (l1, ip, failed) := by
  rw [Stack.drain_link_up_loop]
  simp only [Bool.false_eq_true, ↓reduceIte, hpull, Std.bind_ok]
  exact drain_link_up_loop_true l1 ip failed now

private theorem drain_link_up_empty_before_due
    (l : LinkLayerState.ArrayLink) (ip : StackIp) (failed : Bool) (now : U64)
    (hzero : l.owed_up_len = 0#usize) (hnow : now.val < l.due.val) :
    Stack.drain_link_up_loop l ip failed now false = ok (l, ip, failed) := by
  have hlt : now < l.due := hnow
  have hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      LinkLayerState.Mem l now = ok (.Nothing, l) := by
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hzero, hlt, decide_true, Bool.and_self, ↓reduceIte]
  exact drain_link_up_loop_step_nothing l l ip failed now hpull

private theorem drain_link_up_loop_step_up_to
    (l l1 : LinkLayerState.ArrayLink) (ip ip1 : StackIp) (failed raised : Bool)
    (now : U64) (rec : fictionet_interface_packets.ToIp (Slice U8))
    (hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      LinkLayerState.Mem l now = ok (.Up rec, l1))
    (classification : link_notice_is_unreachable rec = ok raised)
    (receipt : deliver_link_up_notice ip now rec = ok (true, ip1)) :
    Stack.drain_link_up_loop l ip failed now false =
      Stack.drain_link_up_loop l1 ip1 (failed || raised) now false := by
  conv_lhs => rw [Stack.drain_link_up_loop]
  simp [hpull, classification, receipt, massert]

/-- A pull before both deadlines advances the physical FIFO by one entry,
retaining the outbound queue, timers, and ND state. -/
theorem pull_owed_up_before_due_with_order (l : LinkLayerState.ArrayLink) (now : U64) (n : Nat)
    (hlen : l.owed_up_len.val = n + 1) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val) :
    ∃ (item : fictionet_layer_link.OwedUp) (l2 : LinkLayerState.ArrayLink),
      Std.Array.index_usize l.owed_up l.owed_up_start = ok item ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        LinkLayerState.Mem l now = ok (.Up (LinkLayerState.queuedNotice item), l2) ∧
      l2.owed_up = l.owed_up ∧ l2.owed_up_start.val < 32 ∧ l2.owed_up_len.val = n ∧
      l2.now.val < l2.due.val ∧ l2.now.val < l2.arp_due.val ∧
      l2.owed_len = l.owed_len ∧ l2.owed = l.owed ∧ l2.owed_start = l.owed_start ∧
      l2.due = l.due ∧ l2.arp_due = l.arp_due ∧ l2.nd = l.nd ∧
      LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val (n + 1) 32 =
        item :: LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val n 32 := by
  have hlength : l.owed_up.val.length = 32 := l.owed_up.property
  have hindex : l.owed_up_start.val < l.owed_up.val.length := by simpa only [hlength] using hstart
  obtain ⟨item, head, value⟩ := ok_of_spec
    (Std.Array.index_usize_spec l.owed_up l.owed_up_start hindex)
  have ndQuiet : max now.val l.now.val < l.due.val := by omega
  obtain ⟨nextStart, nextLength, run, next, shorter⟩ :=
    LinkLayerState.pull_queued_notice_before_due l now item head (by omega) hstart
      (callTime_max_lt ndQuiet) (callTime_max_lt harp)
  let t : U64 := if LinkLayerState.callNow now > l.now then LinkLayerState.callNow now else l.now
  let l2 := { l with now := t, owed_up_start := nextStart, owed_up_len := nextLength }
  have clock : t.val = max (min now.val (U64.max - 1)) l.now.val := by
    dsimp only [t]; rw [LinkLayerState.advance_now_val]; omega
  refine ⟨item, l2, head, run, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · change nextStart.val < 32
    rw [next]
    omega
  · change nextLength.val = n
    omega
  · change t.val < l.due.val
    rw [clock]
    exact callTime_max_lt ndQuiet
  · change t.val < l.arp_due.val
    rw [clock]
    exact callTime_max_lt harp
  · rw [LinkLayerState.ringElems_pop _ _ n 32 (by decide)]
    congr 1
    · rw [Nat.mod_eq_of_lt hstart]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hindex,
        Option.getD_some] using value.symm
    · change _ = LinkLayerState.ringElems l.owed_up.val nextStart.val n 32
      rw [next]

private def queuedUnreachable : fictionet_layer_link.OwedUp → Bool
  | .Unreachable _ | .Unreachable4 _ => true
  | .Address _ | .Parameters _ => false

private theorem queued_unreachable (item : fictionet_layer_link.OwedUp) :
    link_notice_is_unreachable (LinkLayerState.queuedNotice item) = ok (queuedUnreachable item) := by
  cases item <;> rfl

private def keepQueuedNotice (item : fictionet_layer_link.OwedUp) : StackBoundary.Frame → Bool :=
  match item with
  | .Unreachable hop => IpLayerDropTo.Keep (.V6 (core.num.U128.to_be_bytes hop))
  | .Unreachable4 hop => IpLayerDropTo.Keep (.V4 (core.num.U32.to_be_bytes hop))
  | _ => fun _ => true

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- The actual next queued unreachable notice advances the native drain
and filters that next hop from the ordered IP FIFO. -/
theorem drain_link_up_unreachable_before_due
    (l : LinkLayerState.ArrayLink) (ip : StackIp) (failed : Bool) (now : U64) (n : Nat) (hop : U128)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6}
    {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (hinv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 ip q)
    (hlen : l.owed_up_len.val = n + 1) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val)
    (hhead : Std.Array.index_usize l.owed_up l.owed_up_start = ok (.Unreachable hop)) :
    let keep := IpLayerDropTo.Keep (.V6 (core.num.U128.to_be_bytes hop))
    ∃ l2 ip2, Stack.drain_link_up_loop l ip failed now false = Stack.drain_link_up_loop l2 ip2 true now false ∧
      l2.owed_up_len.val = n ∧ l2.owed_up_start.val < 32 ∧ l2.owed_up = l.owed_up ∧
      l2.now.val < l2.due.val ∧ l2.due = l.due ∧ l2.arp_due = l.arp_due ∧ l2.nd = l.nd ∧
      l2.owed_len = l.owed_len ∧ l2.owed = l.owed ∧ l2.owed_start = l.owed_start ∧
      ip2.host.now = ip.host.now ∧
      IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 ip2 { q with owed := q.owed.filter keep } ∧
      (∀ entry rest, q.owed = entry :: rest → keep entry = true →
        q.owed.filter keep = entry :: rest.filter keep) := by
  intro keep
  obtain ⟨item, l2, hitem, hpull, hup, hst, hlen2, hclock, _, holen, ho, host, hdue, harp, hnd, _⟩ :=
    pull_owed_up_before_due_with_order l now n hlen hstart hlnow hnow harp
  rw [hhead] at hitem
  have he : item = .Unreachable hop := (Result.ok_injective hitem).symm
  subst item
  obtain ⟨ip2, hdelivery, hipclock, hinv2, hsurvives⟩ :=
    deliver_link_up_notice_unreachable_filter ip now
      { next_hop := .V6 (core.num.U128.to_be_bytes hop),
        packet := fictionet_layer_link.EMPTY_PACKET.to_slice } hinv
  have step := drain_link_up_loop_step_up_to l l2 ip ip2 failed true now _ hpull rfl hdelivery
  simp only [Bool.or_true] at step
  exact ⟨l2, ip2, step, hlen2, hst, hup, hclock, hdue, harp, hnd, holen, ho, host,
    hipclock, hinv2, hsurvives⟩

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- A one-notice drain completes with the actual ordered next-hop filter. -/
theorem drain_link_up_single_unreachable
    (l : LinkLayerState.ArrayLink) (ip : StackIp) (failed : Bool) (now : U64) (hop : U128)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6}
    {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (hinv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 ip q)
    (hlen : l.owed_up_len.val = 1) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val)
    (hhead : Std.Array.index_usize l.owed_up l.owed_up_start = ok (.Unreachable hop)) :
    let keep := IpLayerDropTo.Keep (.V6 (core.num.U128.to_be_bytes hop))
    ∃ l2 ip2, Stack.drain_link_up_loop l ip failed now false = ok (l2, ip2, true) ∧
      l2.owed_up_len = 0#usize ∧ l2.owed_up_start.val < 32 ∧ l2.owed_up = l.owed_up ∧
      l2.now.val < l2.due.val ∧ l2.due = l.due ∧ l2.arp_due = l.arp_due ∧ l2.nd = l.nd ∧
      l2.owed_len = l.owed_len ∧ l2.owed = l.owed ∧ l2.owed_start = l.owed_start ∧
      ip2.host.now = ip.host.now ∧
      IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 ip2 { q with owed := q.owed.filter keep } ∧
      (∀ entry rest, q.owed = entry :: rest → keep entry = true →
        q.owed.filter keep = entry :: rest.filter keep) := by
  intro keep
  obtain ⟨l2, ip2, hstep, hlen2, hst, hup, hclock, hdue, harp, hnd,
    holen, ho, host, hipclock, hinv2, hsurvives⟩ :=
      drain_link_up_unreachable_before_due l ip failed now 0 hop hinv hlen hstart hlnow hnow harp hhead
  have hzero : l2.owed_up_len = 0#usize := by scalar_tac
  refine ⟨l2, ip2, ?_, hzero, hst, hup, hclock, hdue, harp, hnd,
    holen, ho, host, hipclock, hinv2, hsurvives⟩
  rw [hstep, drain_link_up_empty_before_due l2 ip2 true now hzero (by rw [hdue]; exact hnow)]

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
private def queuedLinkMtu (mtu : Nat) (current : Option Nat) (item : fictionet_layer_link.OwedUp) : Option Nat :=
  match item with
  | .Parameters p => linkMtuAfter mtu current (RfcFormIpReading.ipLinkParametersOf p)
  | _ => current

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
private theorem deliver_queued_link_notice_filter
    (ip : StackIp) (now : U64) (item : fictionet_layer_link.OwedUp)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (hinv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 ip q) :
    ∃ ip', deliver_link_up_notice ip now (LinkLayerState.queuedNotice item) = ok (true, ip') ∧
      ip'.host.now = ip.host.now ∧
      IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 ip'
        { q with
          owed := q.owed.filter (keepQueuedNotice item)
          linkMtu6 := queuedLinkMtu c.mtu.val q.linkMtu6 item } := by
  cases item with
  | Address r =>
    refine ⟨ip, deliver_link_up_notice_address ip now r, rfl, ?_⟩
    simpa only [keepQueuedNotice, queuedLinkMtu, List.filter_true] using hinv
  | Parameters params =>
    obtain ⟨host, q', run, clock, step, inv⟩ := IpLayerSend.link_parameters_inv _ c e4 e6 g4 g6 ip q hinv params
    have observed : q' = { q with linkMtu6 := queuedLinkMtu c.mtu.val q.linkMtu6 (.Parameters params) } := by
      simpa only [Whole.Step, IpLayerHost.hostOf_mtu6, queuedLinkMtu] using step
    refine ⟨{ ip with host := host }, ?_, clock, ?_⟩
    · simp [LinkLayerState.queuedNotice, deliver_link_up_notice,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive, IpLayerHost.call_time_eq, run]
    · rw [observed] at inv
      simpa only [keepQueuedNotice, List.filter_true] using inv
  | Unreachable hop =>
    obtain ⟨ip', hrun, hclock, hinv', -⟩ := deliver_link_up_notice_unreachable_filter ip now
      { next_hop := .V6 (core.num.U128.to_be_bytes hop), packet := fictionet_layer_link.EMPTY_PACKET.to_slice } hinv
    exact ⟨ip', hrun, hclock, hinv'⟩
  | Unreachable4 hop =>
    obtain ⟨ip', hrun, hclock, hinv', -⟩ := deliver_link_up_notice_unreachable_filter ip now
      { next_hop := .V4 (core.num.U32.to_be_bytes hop), packet := fictionet_layer_link.EMPTY_PACKET.to_slice } hinv
    exact ⟨ip', hrun, hclock, hinv'⟩

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- Before both deadlines, the actual FIFO applies the per-hop drop filters
and the IPv6 link MTU updates in queue order. -/
theorem drain_link_up_filter_before_due
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} :
    ∀ (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp) (q : Whole.State) (failed : Bool) (now : U64),
      IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 ip q →
      l.owed_up_len.val = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val → max now.val l.now.val < l.arp_due.val →
      let notices := LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32
      let keep := fun entry => notices.all (fun item => keepQueuedNotice item entry)
      ∃ l' ip', Stack.drain_link_up_loop l ip failed now false = ok (l', ip', failed || notices.any queuedUnreachable) ∧
        l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
        l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
        l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = l.nd ∧
        ip'.host.now = ip.host.now ∧
        IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 ip'
          { q with
            owed := q.owed.filter keep
            linkMtu6 := notices.foldl (queuedLinkMtu c.mtu.val) q.linkMtu6 } ∧
        (∀ entry rest, q.owed = entry :: rest → keep entry = true →
          q.owed.filter keep = entry :: rest.filter keep) := by
  intro n
  induction n with
  | zero =>
    intro l ip q failed now hinv hlen _ hlnow hnow _ notices keep
    have hzero : l.owed_up_len = 0#usize := by scalar_tac
    refine ⟨l, ip, ?_, hzero, hlnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simpa only [notices, LinkLayerState.ringElems_zero, List.any_nil, Bool.or_false] using
        drain_link_up_empty_before_due l ip failed now hzero hnow
    · simpa only [keep, notices, LinkLayerState.ringElems_zero, List.all_nil, List.filter_true,
        List.foldl_nil] using hinv
    · intro entry rest he hk
      rw [he]
      simp only [List.filter_cons, hk, ↓reduceIte]
  | succ n ih =>
    intro l ip q failed now hinv hlen hstart hlnow hnow harpQuiet notices keep
    obtain ⟨item, l2, _, hpull, _, hst, hlen2, hclock, hAclock, holen, ho, host, hdue, harp, hnd, hring⟩ :=
      pull_owed_up_before_due_with_order l now n hlen hstart hlnow hnow harpQuiet
    obtain ⟨ip2, hdelivery, hipclock, hinv2⟩ := deliver_queued_link_notice_filter ip now item hinv
    let mid := { q with
      owed := q.owed.filter (keepQueuedNotice item)
      linkMtu6 := queuedLinkMtu c.mtu.val q.linkMtu6 item }
    have nextQuiet : max now.val l2.now.val < l2.arp_due.val := by
      have requested : now.val < l2.arp_due.val := by rw [harp]; omega
      omega
    obtain ⟨l', ip', htail, hzero, hclock', holen', ho', host', hdue', harp', hnd',
      hipclock', hinv', -⟩ := ih l2 ip2 mid (failed || queuedUnreachable item) now
        hinv2 hlen2 hst hclock (by rw [hdue]; exact hnow) nextQuiet
    let tail := LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val n 32
    have hnotices : notices = item :: tail := hring
    have hkeep : ∀ entry, keep entry = (keepQueuedNotice item entry && tail.all
        (fun notice => keepQueuedNotice notice entry)) := by
      intro entry
      change notices.all _ = _
      rw [hnotices]
      rfl
    have hfilters : mid.owed.filter (fun entry => tail.all
        (fun notice => keepQueuedNotice notice entry)) = q.owed.filter keep := by
      change (q.owed.filter _).filter _ = _
      rw [List.filter_filter]
      congr 1
      funext entry
      rw [hkeep]
      exact Bool.and_comm _ _
    have hmtu : tail.foldl (queuedLinkMtu c.mtu.val) mid.linkMtu6 =
        notices.foldl (queuedLinkMtu c.mtu.val) q.linkMtu6 := by
      rw [hnotices]
      rfl
    change IpLayerSend.IpInv _ c e4 e6 g4 g6 ip'
      { mid with
        owed := mid.owed.filter (fun entry => tail.all
          (fun notice => keepQueuedNotice notice entry))
        linkMtu6 := tail.foldl (queuedLinkMtu c.mtu.val) mid.linkMtu6 } at hinv'
    rw [hfilters, hmtu] at hinv'
    refine ⟨l', ip', ?_, hzero, hclock', holen'.trans holen, ho'.trans ho, host'.trans host,
      hdue'.trans hdue, harp'.trans harp, hnd'.trans hnd, hipclock'.trans hipclock, hinv', ?_⟩
    · rw [drain_link_up_loop_step_up_to l l2 ip ip2 failed _ now _ hpull (queued_unreachable item) hdelivery, htail]
      simp only [hnotices, List.any_cons, Bool.or_assoc, tail]
    · intro entry rest he hk
      rw [he]
      simp only [List.filter_cons, hk, ↓reduceIte]

private def pendingLinkDrain (s : LinkLayerState.ArrayLink) : Nat :=
  s.owed_up_len.val + LinkLayerState.pendingArpCount s

open fictionet_layer_link LinkLayerState in
private theorem fail_due_arp_at_capacity (s : ArrayLink) (now : U64)
    (full : 32 ≤ s.owed_up_len.val) :
    Link.fail_due_arp Mem s now = ok s := by
  have count : Link.neighbours_len Mem s = ok 8#usize := by
    unfold Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  have refuse (row : Neighbour) : Link.queue_up Mem s (.Unreachable4 row.address) 32#usize = ok (false, s) := by
    unfold Link.queue_up
    have noRoom : ¬ s.owed_up_len < 32#usize := by scalar_tac
    rw [ite_eq_right noRoom]
  have scan : ∀ fuel (index : Usize), 8 - index.val = fuel →
      Link.fail_due_arp_loop Mem s now index = ok s := by
    intro fuel
    induction fuel with
    | zero =>
      intro index remaining
      have out : ¬ index < 8#usize := by scalar_tac
      rw [Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_right out]
    | succ fuel ih =>
      intro index remaining
      have inArena : index < 8#usize := by scalar_tac
      obtain ⟨row, read, _⟩ := ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index (by
        simp [Slice.length, Array.val_to_slice, s.neighbours.property, Nat.lt_of_sub_pos (by omega : 0 < 8 - index.val)]))
      obtain ⟨next, add, value⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      rw [Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_left inArena]
      simp only [array_as_ref_eq, read, Std.bind_ok]
      have nextVal : next.val = index.val + 1 := value
      have tail := ih next (by omega)
      cases row.kept with
      | Empty | Resolved => simp [add, tail, Std.bind_ok]
      | Unresolved =>
        have elapsed : spaced row.asked now = ok (match row.asked with
            | .Never => true
            | .At since => decide (since.val + RETRY_MS.val ≤ now.val)) := by
          unfold spaced
          exact when_elapsed_spec _ _ _
        by_cases attempts : row.sent = ARP_ATTEMPTS
        · cases due : (match row.asked with
            | .Never => true
            | .At since => decide (since.val + RETRY_MS.val ≤ now.val)) <;>
            simp [attempts, elapsed, due, LinkLayerState.up_capacity_spec, refuse, add, tail, Std.bind_ok]
        · simp [attempts, add, tail, Std.bind_ok]
  exact scan 8 0#usize rfl

open fictionet_layer_link LinkLayerState in
private theorem arp_scan_drain_frame {now : U64} {start : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now start s final failed) :
    final = { s with neighbours := final.neighbours, owed_up := final.owed_up, owed_up_len := final.owed_up_len } ∧
      s.owed_up_len.val ≤ final.owed_up_len.val ∧ pendingLinkDrain final = pendingLinkDrain s := by
  induction scan with
  | done => exact ⟨rfl, Nat.le_refl _, rfl⟩
  | skip _ _ _ ih => exact ih
  | @expire _ before after final row _ step _ ih =>
    obtain ⟨frame, length, balance⟩ := ih
    have stepBalance : pendingLinkDrain after = pendingLinkDrain before := by
      obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp step.entry
      let cooled := { row with kept := .Empty, «until» := core.num.U64.saturating_add now before.unreachable_ms, want := .No }
      have count := LinkLayerNdCore.countP_set isPendingArp before.neighbours.val _ cooled bound
      rw [read] at count
      have rowPending := step.due.1
      have rows := step.neighbours
      change after.neighbours.val = before.neighbours.val.set _ cooled at rows
      rw [← rows] at count
      simp [isPendingArp, rowPending, cooled] at count
      unfold pendingLinkDrain pendingArpCount
      have added := step.length
      omega
    refine ⟨?_, by have increase := step.length; omega, balance.trans stepBalance⟩
    conv_lhs => rw [frame, step.fields]

open fictionet_layer_link LinkLayerState in
private theorem read_arp_before_drain (s : ArrayLink) (start : s.owed_up_start.val < 32) :
    ∃ next,
      (if s.now ≥ s.arp_due then Link.fail_due_arp Mem s s.now else ok s) = ok next ∧
      next = { s with neighbours := next.neighbours, owed_up := next.owed_up, owed_up_len := next.owed_up_len } ∧
      s.owed_up_len.val ≤ next.owed_up_len.val ∧ pendingLinkDrain next = pendingLinkDrain s := by
  by_cases due : s.now ≥ s.arp_due
  · rw [ite_eq_left due]
    by_cases full : 32 ≤ s.owed_up_len.val
    · exact ⟨s, fail_due_arp_at_capacity s s.now full, rfl, Nat.le_refl _, rfl⟩
    · obtain ⟨next, failed, run, scan⟩ := fail_due_arp_read s s.now start (by omega)
      exact ⟨next, run, arp_scan_drain_frame scan⟩
  · rw [ite_eq_right due]
    exact ⟨s, rfl, rfl, Nat.le_refl _, rfl⟩

open fictionet_layer_link LinkLayerState in
private theorem pull_for_drain_before_nd (l : ArrayLink) (now : U64)
    (nonempty : 0 < l.owed_up_len.val) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val) :
    ∃ item next,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Mem l now = ok (.Up (queuedNotice item), next) ∧
      pendingLinkDrain next < pendingLinkDrain l ∧ next.owed_up_start.val < 32 ∧
      next.now.val < next.due.val ∧ next.due = l.due ∧ next.arp_due = l.arp_due ∧
      next.owed_len = l.owed_len ∧ next.owed = l.owed ∧ next.owed_start = l.owed_start ∧ next.nd = l.nd := by
  let advanced := { l with now := if LinkLayerState.callNow now > l.now then LinkLayerState.callNow now else l.now }
  have ndQuiet : advanced.now.val < advanced.due.val := by
    dsimp only [advanced]; rw [LinkLayerState.advance_now_val]; omega
  have notNdDue : ¬ advanced.now ≥ advanced.due := by scalar_tac
  obtain ⟨after, arpRun, frame, length, balance⟩ := read_arp_before_drain advanced hstart
  have afterStart : after.owed_up_start.val < 32 := by rw [frame]; exact hstart
  have afterNonempty : 0 < after.owed_up_len.val := by
    change l.owed_up_len.val ≤ after.owed_up_len.val at length
    omega
  have firstNotZero : l.owed_up_len ≠ 0#usize := by intro eq; rw [eq] at nonempty; scalar_tac
  have laterNotZero : after.owed_up_len ≠ 0#usize := by intro eq; rw [eq] at afterNonempty; scalar_tac
  have entries : after.owed_up.val.length = 32 := after.owed_up.property
  obtain ⟨item, head, _⟩ := ok_of_spec (Slice.index_usize_spec after.owed_up.to_slice after.owed_up_start
    (by simpa only [Slice.length, Array.val_to_slice, entries] using afterStart))
  have capacityPositive : 0 < (32#usize : Usize).val := by decide
  have capacityBound : (32#usize : Usize).val ≤ Usize.max := by
    have bound := (32#usize : Usize).hBounds
    rw [Usize.max_def, Usize.numBits_def]
    omega
  obtain ⟨nextStart, advance, advanceVal⟩ := after_spec after.owed_up_start 32#usize afterStart capacityBound
  obtain ⟨nextLength, shorten, shortenVal⟩ := ok_of_spec
    (Usize.sub_spec (x := after.owed_up_len) (y := 1#usize) afterNonempty)
  let next := { after with owed_up_start := nextStart, owed_up_len := nextLength }
  have run : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Mem l now = ok (.Up (queuedNotice item), next) := by
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [firstNotZero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold Link.pull_owed
    rw [advance_spec, Std.bind_ok]
    dsimp only
    rw [ite_eq_right notNdDue, Std.bind_ok]
    dsimp only
    rw [arpRun, Std.bind_ok]
    have empty : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
    cases item <;> simp [laterNotZero, head, LinkLayerState.up_capacity_spec, advance, shorten, empty,
      queuedNotice, next, lift, Std.bind_ok]
  have smaller : pendingLinkDrain next < pendingLinkDrain l := by
    change after.owed_up_len.val + pendingArpCount after = l.owed_up_len.val + pendingArpCount l at balance
    change nextLength.val + pendingArpCount after < l.owed_up_len.val + pendingArpCount l
    have nextLengthVal : nextLength.val = after.owed_up_len.val - 1 := shortenVal.1
    omega
  have start : next.owed_up_start.val < 32 := by
    change nextStart.val < 32
    rw [advanceVal]
    exact Nat.mod_lt _ capacityPositive
  refine ⟨item, next, run, smaller, start, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change after.now.val < after.due.val
    rw [frame]
    exact ndQuiet
  all_goals dsimp only [next]; rw [frame]

open fictionet_layer_link LinkLayerState in
/-- An accepted native notice leaves the IP clock's wake inputs intact when
its transmit queue starts empty. -/
private theorem deliver_notice_quiet (ip : StackIp) (now : U64) (item : OwedUp)
    (empty : ip.host.icmp.len = 0#usize) :
    ∃ next, deliver_link_up_notice ip now (queuedNotice item) = ok (true, next) ∧
      next.reasm = ip.reasm ∧ next.host.icmp.len = 0#usize ∧ next.host.want_wake = ip.host.want_wake := by
  cases item with
  | Address r => exact ⟨ip, deliver_link_up_notice_address ip now r, rfl, empty, rfl⟩
  | Parameters p =>
    obtain ⟨next, run, reasm, queue, wake⟩ := deliver_link_up_notice_parameters ip now p
    exact ⟨next, run, reasm, by rw [queue]; exact empty, wake⟩
  | Unreachable hop => exact ⟨ip, deliver_link_up_notice_unreachable ip now _ empty, rfl, empty, rfl⟩
  | Unreachable4 hop => exact ⟨ip, deliver_link_up_notice_unreachable ip now _ empty, rfl, empty, rfl⟩

private theorem drain_link_up_loop_spec :
    ∀ (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp) (failed : Bool) (now : U64),
      ip.host.icmp.len = 0#usize → pendingLinkDrain l = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val →
      ∃ l' ip' failed', Stack.drain_link_up_loop l ip failed now false = ok (l', ip', failed') ∧
        l'.owed_up_len = 0#usize ∧ l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧
        l'.owed_start = l.owed_start ∧ l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = l.nd ∧
        ip'.reasm = ip.reasm ∧ ip'.host.icmp.len = 0#usize ∧ ip'.host.want_wake = ip.host.want_wake := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l ip failed now empty count hstart hlnow hnow
    by_cases noNotice : l.owed_up_len = 0#usize
    · exact ⟨l, ip, failed, drain_link_up_empty_before_due l ip failed now noNotice hnow,
        noNotice, rfl, rfl, rfl, rfl, rfl, rfl, rfl, empty, rfl⟩
    · have hasNotice : 0 < l.owed_up_len.val := by scalar_tac
      obtain ⟨item, next, pull, smaller, pastStart, beforeDue, due, arp, downLength, down, downStart, nd⟩ :=
        pull_for_drain_before_nd l now hasNotice hstart hlnow hnow
      obtain ⟨mid, accept, reasm, midEmpty, wake⟩ := deliver_notice_quiet ip now item empty
      have fewer : pendingLinkDrain next < n := by omega
      obtain ⟨l', ip', failed', tail, noUp, lo, frames, start, nextDue, nextArp, nextNd, nextReasm,
        nextEmpty, nextWake⟩ := ih (pendingLinkDrain next) fewer next mid (failed || queuedUnreachable item)
          now midEmpty rfl pastStart beforeDue (by rw [due]; exact hnow)
      refine ⟨l', ip', failed', ?_, noUp, lo.trans downLength, frames.trans down, start.trans downStart,
        nextDue.trans due, nextArp.trans arp, nextNd.trans nd, nextReasm.trans reasm, nextEmpty, nextWake.trans wake⟩
      rw [drain_link_up_loop_step_up_to l next ip mid failed _ now _ pull (queued_unreachable item) accept, tail]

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
  obtain ⟨l', ip', failed', hl', hup0, holen, _, _, hdue, harp_eq, hnd_eq, reasm, ipQuiet, want⟩ :=
    drain_link_up_loop_spec (pendingLinkDrain s.link) s.link s.ip s.link_failed s.last_now
      hicmp rfl (by omega) hlnow hnow
  let ld := if l'.due < l'.arp_due then l'.due else l'.arp_due
  let s' : Stack := { s with link := l', ip := ip', link_failed := failed', link_due := ld }
  have hsync : Stack.sync_link_due { s with link := l', ip := ip', link_failed := failed' } = ok s' := by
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
    simp only [Std.bind_ok]
    exact hsync
  have hlw : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s'.link = ok (if s'.link.arp_due < s'.link.due then s'.link.arp_due else s'.link.due) := by
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
    have hlo0 : s'.link.owed_len = 0#usize := by dsimp [s']; rw [holen]; exact howed
    have hup0' : s'.link.owed_up_len = 0#usize := hup0
    simp only [hup0', hlo0, show ¬ (0#usize > 0#usize) by decide,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : s'.link.arp_due < s'.link.due <;> simp [hlt]
  have hiw : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      s'.ip = ok core.num.U64.MAX := by
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      fictionet_layer_ip.reasm.Reassembly.wake
    simp [s', ipQuiet, reasm, want, hreasm, hwant]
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
      simp [hmax]
  have hlower : Stack.lower_wake s' = ok lw := by
    unfold Stack.lower_wake
    rw [hlw]
    simp only [Std.bind_ok]
    rw [hiw]
    have hmax_ne0 : core.num.U64.MAX ≠ 0#u64 := by decide
    simp only [hmax_ne0, ↓reduceIte, Std.bind_ok]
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
  simp only [hnot_self, ↓reduceIte, Std.bind_ok, hlower] at hnext
  rw [hlw_min_max] at hnext
  simp only [Std.bind_ok] at hnext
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
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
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
    rw [hup] at hwake
    unfold tx.Stack.needs_link_drain
    by_cases hpos : s.link.owed_len > 0#usize
    · simp [hpos]
    · simp only [hpos, decide_false, Bool.false_or, show ¬ (0#usize > 0#usize) by decide] at hwake
      have hw_min : w.val = min s.link.due.val s.link.arp_due.val := by
        by_cases ha : s.link.arp_due < s.link.due
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hwake
          have : s.link.arp_due.val < s.link.due.val := ha
          rw [← hwake]; omega
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hwake
          have : ¬ (s.link.arp_due.val < s.link.due.val) := ha
          rw [← hwake]; omega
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

/-- `tx.Stack.has_link_owed` returns `ok true` iff the owed ring has positive
    occupancy (`Link.Nd.Host.QueueCapacity owed_len`), and agrees strictly with
    `Link.wake = ok 0` when no timers or up-notices are pending — over every
    host config. Every queued entry carries its link address and is ready to
    prepare directly. -/
theorem has_link_owed_iff_ready_rfc (s : Stack)
    (hup : s.link.owed_up_len = 0#usize)
    (hdue : s.link.due = core.num.U64.MAX)
    (harp : s.link.arp_due = core.num.U64.MAX) :
    (tx.Stack.has_link_owed s = ok true ↔
      Link.Nd.Host.QueueCapacity s.link.owed_len.val) ∧
    (tx.Stack.has_link_owed s = ok true ↔
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link = ok 0#u64) := by
  constructor
  · unfold tx.Stack.has_link_owed Link.Nd.Host.QueueCapacity
    simp only [Result.ok.injEq, decide_eq_true_eq]
    constructor <;> intro h <;> scalar_tac
  · unfold tx.Stack.has_link_owed
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
    by_cases hpos : s.link.owed_len > 0#usize
    · simp [hpos]
    · have hne : core.num.U64.MAX ≠ 0#u64 := by decide
      simp [hpos, hup, hdue, harp, hne]

/-- Any reachable stack whose owed ring holds a non-expired pending frame
    (`tx.Stack.has_link_owed s = ok true`) prepares a ready outbound frame
    header through `Link.prepare`. -/
theorem has_link_owed_prepares_frame {c : _root_.Link.Calls.Config}
    (s : Stack) (q : _root_.Link.Calls.State)
    (inv : LinkLayerState.StateInv c s.link q)
    (hnow_lt : s.link.now.val < U64.max)
    (hdue : s.link.due = core.num.U64.MAX)
    (howed : tx.Stack.has_link_owed s = ok true)
    (hfresh : ∀ out ∈ LinkLayerState.owedNds
      (LinkLayerState.ringElems s.link.owed.val s.link.owed_start.val s.link.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        max s.link.now.val (min s.last_now.val (U64.max - 1)) ≤ t0.val + 1000) :
    ∃ header next,
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link s.last_now = ok (some header, next) := by
  have hpos : s.link.owed_len > 0#usize := by
    unfold tx.Stack.has_link_owed at howed
    simpa only [Result.ok.injEq, decide_eq_true_eq] using howed
  have hnow1_lt : max s.link.now.val (min s.last_now.val (U64.max - 1)) < s.link.due.val := by
    rw [hdue, LinkLayerState.u64_max_val]
    have hmax := LinkLayerState.u64_max_nat
    omega
  have hadv := LinkLayerState.advance_spec s.link s.last_now
  let s1 := { s.link with now := if LinkLayerState.callNow s.last_now > s.link.now then LinkLayerState.callNow s.last_now else s.link.now }
  have hs1_now : s1.now.val = max s.link.now.val (min s.last_now.val (U64.max - 1)) :=
    LinkLayerState.advance_now_val s.link s.last_now
  have hnot_due : ¬ (s1.now ≥ s1.due) := by
    intro h; have : s1.due.val ≤ s1.now.val := h
    change s.link.due.val ≤ s1.now.val at this; omega
  have inv1 : LinkLayerState.StateInv c s1 (q.at s1.now.val) :=
    inv.tick s1.now (by rw [hs1_now]; exact le_max_left _ _)
  obtain ⟨s3, _, q3, hpr_post⟩ := LinkLayerNdCore.prune_owed_spec inv1
  have hs3_pos : s3.owed_len ≠ 0#usize := by
    intro hzero
    have hpr := hpr_post.run
    rw [LinkEffect.prune_owed_eq] at hpr
    rw [ite_eq_right hnot_due, Std.bind_ok] at hpr
    obtain ⟨s2, _, _, hexp_post⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
    rw [hexp_post.run, Result.ok.injEq] at hpr
    have hs2_len : s2.owed_len.val = 0 := by rw [hpr, hzero]; rfl
    have hnone_exp : ∀ out ∈ LinkLayerState.owedNds
        (LinkLayerState.ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8),
        ∀ t0 : U64, out.anycast_at = .At t0 → ¬ (t0.val + 1001 ≤ s1.now.val) := by
      intro out hout t0 hat hle
      have := hfresh out hout t0 hat
      omega
    have hlt_exp : s2.owed_len.val = s1.owed_len.val := by
      have hexp := hexp_post.run
      unfold fictionet_layer_link.discovery.Link.expire_anycast_owed at hexp
      have h8s : s1.owed.to_slice.len = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s1.owed.property])
      have hloop : ∀ (m : Nat) (k : Usize), k.val ≤ s1.owed_len.val → s1.owed_len.val - k.val = m →
          fictionet_layer_link.discovery.Link.expire_anycast_owed_loop
            fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            s1 s1.now 8#usize k = ok
              (s1.medium, s1.receive_limit, s1.address, s1.addresses, s1.addresses_len, s1.ipv4_broadcasts,
               s1.broadcasts_capacity, s1.broadcasts_len, s1.neighbours, s1.neighbours_used, s1.neighbour_hint,
               s1.keep_ms, s1.unreachable_ms, s1.nd, s1.owed, s1.owed_start, s1.owed_len,
               s1.owed_up, s1.owed_up_start, s1.owed_up_len, s1.upward_notices, s1.now, s1.due, s1.arp_due) := by
        intro m; induction m with
        | zero =>
          intro k hle hm
          rw [fictionet_layer_link.discovery.Link.expire_anycast_owed_loop.eq_1,
            ite_eq_right (show ¬ (k < s1.owed_len) from fun h => by have : k.val < s1.owed_len.val := h; omega)]
        | succ m ih =>
          intro k hle hm
          have hk_lt : k.val < s1.owed_len.val := by omega
          rw [fictionet_layer_link.discovery.Link.expire_anycast_owed_loop.eq_1,
            ite_eq_left (show k < s1.owed_len from hk_lt)]
          have hk8 : k.val < 8 := by have := inv1.owed_len_le; omega
          obtain ⟨idx, hidx, hidxv⟩ := LinkLayerArp.ring_at_spec s1.owed_start k 8#usize
            inv1.owed_start_lt hk8 (by decide)
          have hidx_lt : idx.val < 8 := by rw [hidxv]; exact Nat.mod_lt _ (by decide)
          obtain ⟨item, hitem, hitemv⟩ := ok_of_spec
            (Slice.index_usize_spec s1.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, s1.owed.property]; exact hidx_lt))
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (LinkLayerNdCore.usize_add1_bound (by omega)))
          have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
          rw [hidx, Std.bind_ok, LinkLayerState.mem_owed_ref, Std.bind_ok, hitem, Std.bind_ok]
          cases hitem_c : item with
          | Arp _ =>
            simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hk1]
            exact ih k1 (by omega) (by omega)
          | Nd out =>
            cases hat : out.anycast_at with
            | Never =>
              simp only [hat, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hk1]
              exact ih k1 (by omega) (by omega)
            | At t0 =>
              have hmem : fictionet_layer_link.Owed.Nd out ∈
                  LinkLayerState.ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 := by
                have hget : (LinkLayerState.ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)[k.val]? = some (.Nd out) := by
                  unfold LinkLayerState.ringElems
                  rw [List.getElem?_map, List.getElem?_range hk_lt, Option.map_some]
                  have hidx_val : idx.val = (s1.owed_start.val + k.val) % 8 := by simpa using hidxv
                  congr 1; rw [← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [s1.owed.property]; exact hidx_lt), ← hitem_c]
                  simpa [Array.val_to_slice] using hitemv.symm
                exact List.mem_of_getElem? hget
              have hout_mem : out ∈ LinkLayerState.owedNds
                  (LinkLayerState.ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) :=
                List.mem_filterMap.mpr ⟨.Nd out, hmem, rfl⟩
              have hnf := hnone_exp out hout_mem t0 hat
              have h1001 : fictionet_layer_link.nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
                obtain ⟨r, hr, hrv⟩ := ok_of_spec
                  (U64.add_spec (x := fictionet_layer_link.nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
                    (by simp [fictionet_layer_link.nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := LinkLayerState.u64_max_nat; omega))
                have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [fictionet_layer_link.nd.MAX_RTR_SOLICITATION_DELAY_MS])
                rwa [this] at hr
              simp only [hat]
              rw [h1001, Std.bind_ok, LinkLayerState.elapsed_spec, Std.bind_ok]
              have hfalse : decide (t0.val + (1001#u64).val ≤ s1.now.val) = false :=
                decide_eq_false (by simpa using hnf)
              rw [hfalse]
              simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
              exact ih k1 (by omega) (by omega)
      rw [LinkLayerState.mem_owed_ref, Std.bind_ok] at hexp
      dsimp only at hexp
      rw [h8s, hloop s1.owed_len.val 0#usize (Nat.zero_le _) (by simp), Std.bind_ok] at hexp
      simp only [uncurry_apply_pair, Result.ok.injEq] at hexp
      rw [← hexp]
    have : 0 < s1.owed_len.val := hpos
    omega
  obtain ⟨item, hitem, -⟩ := ok_of_spec
    (Slice.index_usize_spec s3.owed.to_slice s3.owed_start
      (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact hpr_post.inv.owed_start_lt))
  obtain ⟨n_len, hn_post⟩ := LinkLayerNdWire.owed_len_of_spec item
  refine ⟨⟨n_len, (), 0#usize⟩, s3, ?_⟩
  exact (LinkEffect.prepare_effect _ s.link s.last_now _ _).mpr
    (.owed ⟨hadv, .early hnot_due, .owed hpos hpr_post.run⟩ hs3_pos (LinkLayerState.mem_owed_ref s3.owed) hitem hn_post.run)

private theorem ofWire_toNat (b : U8) : (Link.ofWire b).toNat = b.val := by
  unfold Link.ofWire
  exact UInt8.toNat_ofBitVec

private theorem byteAt_map_ofWire (l : List U8) (i : Nat) (hi : i < l.length) :
    Link.byteAt (l.map Link.ofWire) i = (l[i]'hi).val := by
  unfold Link.byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp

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
      lift, Std.bind_ok, hsh, houter_eq,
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
        Std.bind_ok,
        slice_index_val frame 18 18#usize rfl h18,
        slice_index_val frame 19 19#usize rfl h19]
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
      simp only [Std.bind_ok]
      rw [ht2]
      simp only [Std.bind_ok]
      rw [ht3]
      simp only [Std.bind_ok]
      rw [ht4]
      simp only [Std.bind_ok, ok.injEq, Bool.and_eq_true, decide_eq_true_eq]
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
        · simp [Link.slice]; scalar_tac
        · simp [Link.slice]; scalar_tac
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
      lift, Std.bind_ok, hsh, houter_eq,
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

/-- Whenever `Ip.wake s.ip ≤ s.last_now` (whether from queued ICMP replies,
    expired reassembly slots, or an expired `want_wake` timer set after
    `Sending::Later`), `tx.Stack.needs_ip_drain s` returns `ok true`; and
    when `want_wake` is expired (`0 < want_wake ≤ last_now`) with no queued
    ICMP or expiring reassembly/routes, `tx.Stack.prepare_ip` clears
    `want_wake` to `U64.MAX` so `Ip.wake` never busy-polls at `last_now`,
    while keeping `FictionetSpec.Ip.ipv6MinMtu ≤ mtu` intact. -/
theorem needs_ip_drain_complete_rfc (s : Stack) :
    (∀ w,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        s.ip = ok w →
      w.val ≤ s.last_now.val →
      tx.Stack.needs_ip_drain s = ok true) ∧
    (0 < s.ip.host.want_wake.val →
      s.ip.host.want_wake.val ≤ s.last_now.val →
      s.ip.host.icmp.len = 0#usize →
      s.ip.host.routes4_len = 0#usize →
      s.ip.host.routes6_len = 0#usize →
      s.ip.reasm.earliest = core.num.U64.MAX →
      FictionetSpec.Ip.ipv6MinMtu ≤ s.ip.host.config.mtu.val →
      ∃ s', tx.Stack.prepare_ip s = ok (none, s') ∧
        s'.ip.host.want_wake = core.num.U64.MAX ∧
        FictionetSpec.Ip.ipv6MinMtu ≤ s'.ip.host.config.mtu.val ∧
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          s'.ip = ok core.num.U64.MAX) := by
  constructor
  · intro w hwake hdue
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      fictionet_layer_ip.reasm.Reassembly.wake at hwake
    unfold tx.Stack.needs_ip_drain fictionet_layer_ip.reasm.Reassembly.wake
    simp only [Std.bind_ok]
    by_cases hicmp : s.ip.host.icmp.len > 0#usize
    · simp [hicmp]
    · simp only [hicmp, ↓reduceIte, Std.bind_ok] at hwake
      by_cases hlt : s.ip.host.want_wake < s.ip.reasm.earliest
      · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hwake
        subst hwake
        have hle : s.ip.host.want_wake <= s.last_now := hdue
        simp [hle]
      · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hwake
        subst hwake
        have hle : s.ip.reasm.earliest <= s.last_now := hdue
        simp [hle]
  · intro hpos hle hicmp hr4 hr6 hreasm hmtu
    have hwant_step :
        (if s.ip.host.want_wake != core.num.U64.MAX then do
            let eff ← if IpLayerHost.callNow s.last_now > s.ip.host.now then ok (IpLayerHost.callNow s.last_now)
              else ok s.ip.host.now
            if s.ip.host.want_wake = 0#u64 then
              let i1 ← core.num.U64.MAX - 1#u64
              if eff < i1 then eff + 1#u64 else ok i1
            else if s.ip.host.want_wake <= eff then ok core.num.U64.MAX else ok s.ip.host.want_wake
          else ok s.ip.host.want_wake) = ok core.num.U64.MAX := by
      by_cases hmax : s.ip.host.want_wake = core.num.U64.MAX
      · simp [hmax]
      · have hne_max : (s.ip.host.want_wake != core.num.U64.MAX) = true := by
          simp [hmax]
        have hne0 : ¬ (s.ip.host.want_wake = 0#u64) := by
          intro h0; rw [h0] at hpos; exact absurd hpos (by decide)
        simp only [hne_max, ↓reduceIte]
        have hle_c : s.ip.host.want_wake.val ≤ (IpLayerHost.callNow s.last_now).val := by
          rw [IpLayerHost.callNow_val]
          have hne : s.ip.host.want_wake.val ≠ U64.max := fun h =>
            hmax (UScalar.eq_of_val_eq (by rw [h, LinkLayerState.u64_max_val]))
          have hb : s.ip.host.want_wake.val ≤ U64.max := by scalar_tac
          omega
        by_cases hgt : IpLayerHost.callNow s.last_now > s.ip.host.now
        · have hle' : s.ip.host.want_wake <= IpLayerHost.callNow s.last_now := hle_c
          simp only [hgt, ↓reduceIte, Std.bind_ok, hne0, hle']
        · have hnow_ge : (IpLayerHost.callNow s.last_now).val ≤ s.ip.host.now.val := by
            have : ¬ (s.ip.host.now.val < (IpLayerHost.callNow s.last_now).val) := hgt; omega
          have hle' : s.ip.host.want_wake <= s.ip.host.now := by
            show s.ip.host.want_wake.val ≤ s.ip.host.now.val; omega
          simp only [hgt, ↓reduceIte, Std.bind_ok, hne0, hle']
    let h0 := { s.ip.host with want_wake := core.num.U64.MAX }
    let memInst := IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
    have hclk : ∃ h1, fictionet_layer_ip.Host.path_mtu_clock memInst h0 (Machines.callNow s.last_now) = ok h1 ∧
        h1 = { h0 with now := h1.now } := by
      rw [IpLayerPmtu.path_mtu_clock_eq]
      by_cases hact : h0.has_pmtu4 || h0.has_pmtu6
      · obtain ⟨eff, h1, htick⟩ := IpLayerHost.host_tick_val memInst h0 (Machines.callNow s.last_now)
        exact ⟨h1, by simp [hact, htick.run], by rw [htick.host_eq]⟩
      · exact ⟨h0, by simp [hact], rfl⟩
    obtain ⟨h1, hclk_run, hclk_frame⟩ := hclk
    have hicmp1 : h1.icmp.len = 0#usize := by rw [hclk_frame]; exact hicmp
    have hwant1 : h1.want_wake = core.num.U64.MAX := by rw [hclk_frame]
    let ip1 := { s.ip with host := h1 }
    have hprep :
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
          memInst s.ip s.last_now = ok (none, ip1) := by
      unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      rw [IpLayerHost.call_time_eq, Std.bind_ok, hwant_step]
      have hor0 : (0#usize ||| 0#usize) = 0#usize := by
        apply UScalar.eq_of_val_eq; simp [UScalar.val_or]
      have hne0 : ((s.ip.host.routes4_len ||| s.ip.host.routes6_len) != 0#usize) = false := by
        rw [hr4, hr6, hor0]; decide
      simp only [Std.bind_ok, lift, hne0, hreasm,
        show (core.num.U64.MAX != core.num.U64.MAX) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      change (do
        let h1' ← fictionet_layer_ip.Host.path_mtu_clock memInst h0 (Machines.callNow s.last_now)
        let h2 ← if (h1'.icmp.len != 0#usize) = true then
            fictionet_layer_ip.Host.settle_owed memInst h1' (Machines.callNow s.last_now)
          else ok h1'
        let o ← fictionet_layer_ip.icmp.Icmp.front memInst h2.icmp
        ok (o, { host := h2, reasm := s.ip.reasm })) = ok (none, ip1)
      rw [hclk_run, Std.bind_ok]
      unfold fictionet_layer_ip.icmp.Icmp.front
      simp only [hicmp1, show (0#usize != 0#usize) = false by decide, Bool.false_eq_true,
        ↓reduceIte, Std.bind_ok, ip1]
    have hloop_done : tx.Stack.prepare_ip_loop s.last_now s.link ip1 none true =
        ok (s.link, ip1, none) := by
      rw [tx.Stack.prepare_ip_loop]; simp
    have hloop : tx.Stack.prepare_ip_loop s.last_now s.link s.ip none false =
        ok (s.link, ip1, none) := by
      conv_lhs => rw [tx.Stack.prepare_ip_loop]
      dsimp only [memInst] at hprep
      simp only [Bool.false_eq_true, ↓reduceIte, hprep, Std.bind_ok]
      exact hloop_done
    let ld := if s.link.due < s.link.arp_due then s.link.due else s.link.arp_due
    let s' : Stack := { s with link := s.link, ip := ip1, link_due := ld }
    have hsync : Stack.sync_link_due { s with link := s.link, ip := ip1 } = ok s' := by
      unfold Stack.sync_link_due
      by_cases hlt : s.link.due < s.link.arp_due <;> simp [s', ld, hlt]
    have hstack_prep : tx.Stack.prepare_ip s = ok (none, s') := by
      unfold tx.Stack.prepare_ip
      rw [bind_triple_ok hloop, hsync, Std.bind_ok]
    refine ⟨s', hstack_prep, by change h1.want_wake = _; exact hwant1,
      by change _ ≤ h1.config.mtu.val; rw [hclk_frame]; exact hmtu, ?_⟩
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      fictionet_layer_ip.reasm.Reassembly.wake
    simp [s', ip1, hicmp1, hwant1, hreasm]

private theorem usize_sat_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

private theorem slice_fill_ok {α : Type} (inst : core.clone.Clone α)
    (hclone : ∀ v : α, inst.clone v = ok v) (s : Slice α) (v : α) :
    ∃ s', core.slice.Slice.fill inst s v = ok s' ∧ s'.length = s.length := by
  obtain ⟨s', hs', hl, _⟩ := ok_of_spec
    (core.slice.Slice.fill.spec inst s v (by rw [hclone v, WP.spec_ok]))
  exact ⟨s', hs', hl⟩

private theorem div_ceil_1504_8 :
    core.num.Usize.div_ceil 1504#usize 8#usize = ok 188#usize := by
  obtain ⟨dc, hdc, hlo, hhi⟩ := ok_of_spec
    (core.num.Usize.div_ceil.spec_bounds 1504#usize 8#usize (by scalar_tac))
  have h1504 : (1504#usize).val = 1504 := rfl
  have h8 : (8#usize).val = 8 := rfl
  rw [h1504, h8] at hlo hhi
  have hdc_eq : dc = 188#usize := by scalar_tac
  rw [← hdc_eq]; exact hdc

private theorem slot_bytes_1504 :
    fictionet_layer_ip.reasm.slot_bytes 1504#usize = ok 1820#usize := by
  unfold fictionet_layer_ip.reasm.slot_bytes fictionet_layer_ip.reasm.HEAD
  have h1 : (128#usize + 1504#usize : Result Usize) = ok 1632#usize :=
    usize_add_eq 128#usize 1504#usize 1632#usize rfl
  have h2 : (1632#usize + 188#usize : Result Usize) = ok 1820#usize :=
    usize_add_eq 1632#usize 188#usize 1820#usize rfl
  rw [h1, Std.bind_ok, div_ceil_1504_8, Std.bind_ok, h2]

private theorem reasm_new_loop_ok :
    ∀ (k : Nat) (at_ : Usize) (octets : Std.Array U8 7280#usize),
      4 - at_.val ≤ k →
      ∃ octets',
        fictionet_layer_ip.reasm.Reassembly.new_loop
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          4#usize 1504#usize octets at_ = ok octets' := by
  intro k
  induction k with
  | zero =>
    intro at_ octets hle
    have hnot : ¬ (at_ < 4#usize) := by scalar_tac
    exact ⟨octets, by rw [fictionet_layer_ip.reasm.Reassembly.new_loop]; simp [hnot]⟩
  | succ m ih =>
    intro at_ octets hle
    by_cases hlt : at_ < 4#usize
    · have hat : at_.val < 4 := hlt
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.mul_spec (x := at_) (y := 1820#usize) (by scalar_tac))
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.add_spec (x := i3) (y := 128#usize) (by scalar_tac))
      obtain ⟨blk, hblk, hblkv⟩ := ok_of_spec (Usize.add_spec (x := i4) (y := 1504#usize) (by scalar_tac))
      obtain ⟨ed, hed, hedv⟩ := ok_of_spec (Usize.add_spec (x := blk) (y := 188#usize) (by scalar_tac))
      have hslen : octets.to_slice.length = 7280 := by
        simp [Std.Array.to_slice, octets.property]
      have hidx_ex : ∃ s1 iback,
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
            octets.to_slice { start := blk, «end» := ed } = ok (s1, iback) := by
        rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]
        obtain ⟨⟨s1, iback⟩, hok, _, _, _⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
            { start := blk, «end» := ed } octets.to_slice (by scalar_tac) (by rw [hslen]; scalar_tac))
        exact ⟨s1, iback, hok⟩
      obtain ⟨s1, iback, hidx⟩ := hidx_ex
      obtain ⟨s2, hfill, _⟩ := slice_fill_ok core.clone.CloneU8 (fun _ => rfl) s1 0#u8
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨octets', hrec⟩ := ih at1 (Std.Array.from_slice octets (iback s2)) (by scalar_tac)
      refine ⟨octets', ?_⟩
      conv_lhs => rw [fictionet_layer_ip.reasm.Reassembly.new_loop]
      simp only [hlt, ↓reduceIte, slot_bytes_1504, Std.bind_ok, hi3,
        fictionet_layer_ip.reasm.HEAD, hi4, hblk, div_ceil_1504_8, hed]
      change (do
        let (s, back) ← ok (octets.to_slice, fun s => Std.Array.from_slice octets s)
        let (s1, iback) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := blk, «end» := ed }
        let s2 ← core.slice.Slice.fill core.clone.CloneU8 s1 0#u8
        let at1 ← at_ + 1#usize
        fictionet_layer_ip.reasm.Reassembly.new_loop
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          4#usize 1504#usize (back (iback s2)) at1) = ok octets'
      rw [bind_pair_ok rfl, bind_pair_ok hidx, hfill, Std.bind_ok, hat1, Std.bind_ok]
      exact hrec
    · exact ⟨octets, by conv_lhs => rw [fictionet_layer_ip.reasm.Reassembly.new_loop]; simp [hlt]⟩

private theorem payload_limits_bounds (mtu : Usize)
    (hmin : FictionetSpec.Ip.ipv6MinMtu ≤ mtu.val)
    (hmax : mtu.val ≤ 65535) :
    ∃ p4 p6, fictionet_layer_ip.payload_limits mtu = ok (p4, p6) ∧
      p4.val = mtu.val - 20 ∧
      p6.val = mtu.val - 40 := by
  have hmin' : 1280 ≤ mtu.val := hmin
  unfold fictionet_layer_ip.payload_limits
    fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
    fictionet_layer_ip.v6.HEADER fictionet_proto_ip.ipv6.HEADER
    fictionet_layer_ip.LENGTH_MAX
  have hsub4 : (core.num.Usize.saturating_sub mtu 20#usize).val = mtu.val - 20 := by
    rw [usize_sat_sub_val]; rfl
  have hsub6 : (core.num.Usize.saturating_sub mtu 40#usize).val = mtu.val - 40 := by
    rw [usize_sat_sub_val]; rfl
  have hlim4 : (65535#usize - 20#usize : Result Usize) = ok 65515#usize := by
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := 65535#usize) (y := 20#usize) (by scalar_tac))
    rw [hd]; congr 1; scalar_tac
  have h65515 : (65515#usize : Usize).val = 65515 := rfl
  have hfour_val : (if core.num.Usize.saturating_sub mtu 20#usize < 65515#usize
      then core.num.Usize.saturating_sub mtu 20#usize else 65515#usize).val = mtu.val - 20 := by
    split_ifs with h
    · exact hsub4
    · have : 65515 ≤ (core.num.Usize.saturating_sub mtu 20#usize).val := by scalar_tac
      rw [h65515]; omega
  set four1 := if core.num.Usize.saturating_sub mtu 20#usize < 65515#usize
      then core.num.Usize.saturating_sub mtu 20#usize else 65515#usize
  set six := core.num.Usize.saturating_sub mtu 40#usize
  have hsix_lt : six < 65535#usize := by
    show six.val < (65535#usize : Usize).val
    rw [hsub6]; have : (65535#usize : Usize).val = 65535 := rfl; omega
  have hmax32 : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 4294967295 := by
    rw [UScalar.cast_val_eq]
    have h1 : core.num.U32.MAX.val = 4294967295 := rfl
    rw [h1]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hlen4 : fictionet_interface_datagrams.length four1 = ok (UScalar.cast .U32 four1) := by
    unfold fictionet_interface_datagrams.length
    have hnotgt : ¬ (four1 > UScalar.cast .Usize core.num.U32.MAX) := by
      show ¬ (four1.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val); omega
    simp only [lift, Std.bind_ok, hnotgt, ↓reduceIte]
  have hlen6 : fictionet_interface_datagrams.length six = ok (UScalar.cast .U32 six) := by
    unfold fictionet_interface_datagrams.length
    have hnotgt : ¬ (six > UScalar.cast .Usize core.num.U32.MAX) := by
      show ¬ (six.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val)
      rw [hmax32, hsub6]; omega
    simp only [lift, Std.bind_ok, hnotgt, ↓reduceIte]
  have hfour_if : (if core.num.Usize.saturating_sub mtu 20#usize < 65515#usize
      then ok (core.num.Usize.saturating_sub mtu 20#usize) else ok 65515#usize) = ok four1 := by
    dsimp only [four1]; split_ifs <;> rfl
  have h32 : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl
  refine ⟨UScalar.cast .U32 four1, UScalar.cast .U32 six, ?_, ?_, ?_⟩
  · simp only [lift, Std.bind_ok, hlim4, hfour_if, hlen4, hsix_lt, ↓reduceIte,
      hlen6]
  · rw [UScalar.cast_val_eq, hfour_val]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [UScalar.cast_val_eq, hsub6]
    exact Nat.mod_eq_of_lt (by omega)

/-- For every link MTU `mtu ∈ [FictionetSpec.Ip.ipv6MinMtu, 65535]`,
    `fictionet_stack.ip_layer mtu` succeeds with an `Ip` layer whose IPv6
    `payload_max.2` is the first-hop link MTU less the fixed header
    (`payload_max.2 + 40 = mtu`; RFC 8201 5.2: "Initially, the PMTU value for
    a path is assumed to be the (known) MTU of the first-hop link")
    and fits `conn.MSS_V6 + TcpProtoSpec.fixedHeaderLen`, and for
    `1500 ≤ mtu`, `payload_max.1` fits `conn.MSS_V4 + TcpProtoSpec.fixedHeaderLen`. -/
theorem tcp_mss_fits_ip_payload_max_rfc (mtu : Usize)
    (hmin : FictionetSpec.Ip.ipv6MinMtu ≤ mtu.val)
    (hmax : mtu.val ≤ 65535) :
    ∃ ip, fictionet_stack.ip_layer mtu = ok (some ip) ∧
      fictionet_layer_tcp.conn.MSS_V6.val + TcpProtoSpec.fixedHeaderLen ≤ ip.host.payload_max.2.val ∧
      ip.host.payload_max.2.val + 40 = mtu.val ∧
      (1500 ≤ mtu.val →
        fictionet_layer_tcp.conn.MSS_V4.val + TcpProtoSpec.fixedHeaderLen ≤ ip.host.payload_max.1.val) := by
  obtain ⟨p4, p6, hp, hp4, hp6⟩ := payload_limits_bounds mtu hmin hmax
  have hlim : fictionet_layer_ip.memory.Limits.new fictionet_layer_ip.icmp.MESSAGE_MAX REASSEMBLY_DATA =
      ok { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize,
           slots := 4#usize, data_max := 1504#usize, messages := 2#usize, message_bytes := 1500#usize, path_mtu_entries := (61#usize, 61#usize) } := by
    unfold fictionet_layer_ip.memory.Limits.new fictionet_layer_ip.ADDRESSES
      fictionet_layer_ip.routes.ROUTES fictionet_layer_ip.reasm.SLOTS fictionet_layer_ip.icmp.QUEUE
      fictionet_layer_ip.icmp.MESSAGE_MAX REASSEMBLY_DATA
      fictionet_layer_ip.PMTU4_SLOTS fictionet_layer_ip.PMTU6_SLOTS
    rfl
  let need : fictionet_layer_ip.memory.Layout :=
    { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize,
      slots := 4#usize, data_max := 1504#usize, reassembly_bytes := 7280#usize,
      messages := 2#usize, message_bytes := 1500#usize, messages_bytes := 3000#usize, path_mtu_entries := (61#usize, 61#usize) }
  have hlay : fictionet_layer_ip.memory.layout
      { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize,
        slots := 4#usize, data_max := 1504#usize, messages := 2#usize, message_bytes := 1500#usize, path_mtu_entries := (61#usize, 61#usize) } =
      ok need := by
    have hdiv : (1504#usize / 8#usize : Result Usize) = ok 188#usize := by
      obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (x := 1504#usize) (y := 8#usize) (by scalar_tac))
      rw [hq]; congr 1; scalar_tac
    have hmul8 : (188#usize * 8#usize : Result Usize) = ok 1504#usize := by
      obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 188#usize) (y := 8#usize) (by scalar_tac))
      rw [hm]; congr 1; scalar_tac
    have h3 : (4#usize * 1820#usize : Result Usize) = ok 7280#usize := by
      obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 1820#usize) (by scalar_tac))
      rw [hm]; congr 1; scalar_tac
    have h4 : (2#usize * 1500#usize : Result Usize) = ok 3000#usize := by
      obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 1500#usize) (by scalar_tac))
      rw [hm]; congr 1; scalar_tac
    have hcapped : (IpEffect.cappedDataMax
        { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize,
          slots := 4#usize, data_max := 1504#usize, messages := 2#usize,
          message_bytes := 1500#usize, path_mtu_entries := (61#usize, 61#usize) }) = 1504#usize := by
      unfold IpEffect.cappedDataMax
      rw [IpEffect.reasm_DATA_MAX_eq]
      simp only [show ¬ (1504#usize > 65472#usize) by decide, ↓reduceIte]
    rw [IpEffect.layout_effect]
    exact ⟨{ eighths := 188#usize, slotBytes := 1820#usize },
      { eighthsCall := by rw [hcapped]; exact hdiv
        dataMaxCall := hmul8
        slotBytesCall := slot_bytes_1504
        reassemblyBytesCall := h3
        messagesBytesCall := h4
        addresses4Eq := rfl
        addresses6Eq := rfl
        routes4Eq := rfl
        routes6Eq := rfl
        slotsEq := rfl
        messagesEq := rfl
        messageBytesEq := rfl
        pathMtuEntriesEq := rfl }⟩
  let arenas : fictionet_layer_ip.memory.Arenas IpArena
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { addresses4 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR4
      addresses6 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR6
      routes4 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE4
      routes6 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE6
      slots := Std.Array.repeat 4#usize fictionet_layer_ip.reasm.FREE
      reassembly := Std.Array.repeat 7280#usize 0#u8
      messages := Std.Array.repeat 2#usize fictionet_layer_ip.icmp.NO_MESSAGE
      message_bytes := Std.Array.repeat 3000#usize 0#u8
      path_mtu4 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU4
      path_mtu6 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU6 }
  have hfit : fictionet_layer_ip.memory.Arenas.fit
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      arenas need = ok true := by
    have hlen : ∀ {α : Type} (n : Usize) (x : α),
        Slice.len (Std.Array.repeat n x).to_slice = n := fun n x => by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Std.Array.to_slice]
    rw [IpEffect.arenas_fit_effect]
    refine .fits (s4 := arenas.addresses4.to_slice) (s6 := arenas.addresses6.to_slice)
      (r4 := arenas.routes4.to_slice) (r6 := arenas.routes6.to_slice)
      (sl := arenas.slots.to_slice) (re := arenas.reassembly.to_slice)
      (ms := arenas.messages.to_slice) (mb := arenas.message_bytes.to_slice)
      (p4 := arenas.path_mtu4.to_slice) (p6 := arenas.path_mtu6.to_slice)
      rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_
    all_goals (simp only [arenas, need, hlen]; decide)
  obtain ⟨ms1, hfill_ms, _⟩ := slice_fill_ok fictionet_layer_ip.icmp.Message.Insts.CoreCloneClone
    (fun _ => rfl) arenas.messages.to_slice fictionet_layer_ip.icmp.NO_MESSAGE
  obtain ⟨a4_1, hfill_a4, _⟩ := slice_fill_ok fictionet_layer_ip.Cidr4.Insts.CoreCloneClone
    (fun _ => rfl) arenas.addresses4.to_slice fictionet_layer_ip.NO_CIDR4
  obtain ⟨a6_1, hfill_a6, _⟩ := slice_fill_ok fictionet_layer_ip.Cidr6.Insts.CoreCloneClone
    (fun _ => rfl) arenas.addresses6.to_slice fictionet_layer_ip.NO_CIDR6
  obtain ⟨r4_1, hfill_r4, _⟩ := slice_fill_ok fictionet_layer_ip.routes.Route4.Insts.CoreCloneClone
    (fun _ => rfl) arenas.routes4.to_slice fictionet_layer_ip.routes.NO_ROUTE4
  obtain ⟨r6_1, hfill_r6, _⟩ := slice_fill_ok fictionet_layer_ip.routes.Route6.Insts.CoreCloneClone
    (fun _ => rfl) arenas.routes6.to_slice fictionet_layer_ip.routes.NO_ROUTE6
  obtain ⟨pm4_1, hfill_pm4, _⟩ := slice_fill_ok fictionet_layer_ip.PathMtu4.Insts.CoreCloneClone
    (fun _ => rfl) arenas.path_mtu4.to_slice fictionet_layer_ip.NO_PMTU4
  obtain ⟨pm6_1, hfill_pm6, _⟩ := slice_fill_ok fictionet_layer_ip.Pmtu6.Insts.CoreCloneClone
    (fun _ => rfl) arenas.path_mtu6.to_slice fictionet_layer_ip.NO_PMTU6
  obtain ⟨sl1, hfill_sl, _⟩ := slice_fill_ok fictionet_layer_ip.reasm.Slot.Insts.CoreCloneClone
    (fun _ => rfl) arenas.slots.to_slice fictionet_layer_ip.reasm.FREE
  obtain ⟨oct1, hloop_re⟩ := reasm_new_loop_ok 4 0#usize arenas.reassembly (by decide)
  have hlim_new : fictionet_layer_ip.icmp.Limit.new = ok { tokens := 10#u64, last := 0#u64 } := by
    unfold fictionet_layer_ip.icmp.Limit.new fictionet_layer_ip.icmp.BURST; rfl
  let owed : fictionet_layer_ip.icmp.Icmp IpArena
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { queue := Std.Array.from_slice arenas.messages ms1, bytes := arenas.message_bytes,
      count := need.messages, size := need.message_bytes, start := 0#usize, len := 0#usize }
  have howed_eq : fictionet_layer_ip.icmp.Icmp.new
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      arenas.messages arenas.message_bytes need = ok owed := by
    unfold fictionet_layer_ip.icmp.Icmp.new
    change (do
      let (s, back) ← ok (arenas.messages.to_slice, fun s => Std.Array.from_slice arenas.messages s)
      let s1 ← core.slice.Slice.fill fictionet_layer_ip.icmp.Message.Insts.CoreCloneClone s fictionet_layer_ip.icmp.NO_MESSAGE
      ok { queue := back s1, bytes := arenas.message_bytes, count := need.messages,
           size := need.message_bytes, start := 0#usize, len := 0#usize }) = ok owed
    rw [bind_pair_ok rfl, hfill_ms, Std.bind_ok]
  let cfg : fictionet_layer_ip.Config :=
    { gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu,
      path_mtu_expiry_ms := (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS),
      reassembly_timeout_ms := 60000#u64, any_ip := false, loopback := false }
  let h0 : fictionet_layer_ip.Host IpArena
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { config := cfg
      v4 := Std.Array.from_slice arenas.addresses4 a4_1, v4_len := 0#usize
      v6 := Std.Array.from_slice arenas.addresses6 a6_1, v6_len := 0#usize
      last4 := (0#u32, none), last6 := (0#u128, 0#u128, none)
      limit := { tokens := 10#u64, last := 0#u64 }, limit4 := { tokens := 10#u64, last := 0#u64 }
      icmp := owed, payload_max := (p4, p6)
      routes4_len := 0#usize, routes6_len := 0#usize, now := 0#u64
      last4_until := core.num.U64.MAX, last6_until := core.num.U64.MAX
      routes4 := Std.Array.from_slice arenas.routes4 r4_1
      routes6 := Std.Array.from_slice arenas.routes6 r6_1
      want_wake := core.num.U64.MAX
      redirect4_src := 0#u32, redirect4_dst := 0#u32, redirect4_tos := 0#u8
      redirect4_set := false, redirect4_gw := 0#u32
      groups4_len := 0#usize, groups6_len := 0#usize
      groups4 := Std.Array.repeat 8#usize fictionet_layer_ip.multicast.NO_GROUP4
      groups6 := Std.Array.repeat 8#usize fictionet_layer_ip.multicast.NO_GROUP6
      pmtu6 := Std.Array.from_slice arenas.path_mtu6 pm6_1
      path_mtu_entries := (arenas.path_mtu4.to_slice.len, arenas.path_mtu6.to_slice.len)
      has_pmtu4 := false
      has_pmtu6 := false
      link_mtu6 := 0#u32, acquiring4 := .No
      pmtu4 := Std.Array.from_slice arenas.path_mtu4 pm4_1
      address_limits := (core.num.Usize.MAX, core.num.Usize.MAX)
      route_limits := (core.num.Usize.MAX, core.num.Usize.MAX) }
  have hhost_eq : fictionet_layer_ip.Host.new
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      cfg arenas.addresses4 arenas.addresses6 arenas.routes4 arenas.routes6 owed
        (arenas.path_mtu4, arenas.path_mtu6) = ok h0 := by
    rw [IpEffect.host_new_eq]
    simp only [hlim_new, Std.bind_ok, cfg, hp]
    change (do
      let pmtu4Read ← ok arenas.path_mtu4.to_slice
      let pmtu6Read ← ok arenas.path_mtu6.to_slice
      let (s, b0) ← ok (arenas.addresses4.to_slice, fun s => Std.Array.from_slice arenas.addresses4 s)
      let s1 ← core.slice.Slice.fill fictionet_layer_ip.Cidr4.Insts.CoreCloneClone s fictionet_layer_ip.NO_CIDR4
      let (s2, b1) ← ok (arenas.addresses6.to_slice, fun s => Std.Array.from_slice arenas.addresses6 s)
      let s3 ← core.slice.Slice.fill fictionet_layer_ip.Cidr6.Insts.CoreCloneClone s2 fictionet_layer_ip.NO_CIDR6
      let (s4, b2) ← ok (arenas.routes4.to_slice, fun s => Std.Array.from_slice arenas.routes4 s)
      let s5 ← core.slice.Slice.fill fictionet_layer_ip.routes.Route4.Insts.CoreCloneClone s4 fictionet_layer_ip.routes.NO_ROUTE4
      let (s6, b3) ← ok (arenas.routes6.to_slice, fun s => Std.Array.from_slice arenas.routes6 s)
      let s7 ← core.slice.Slice.fill fictionet_layer_ip.routes.Route6.Insts.CoreCloneClone s6 fictionet_layer_ip.routes.NO_ROUTE6
      let (p4, b4) ← ok (arenas.path_mtu4.to_slice, fun s => Std.Array.from_slice arenas.path_mtu4 s)
      let filled4 ← core.slice.Slice.fill fictionet_layer_ip.PathMtu4.Insts.CoreCloneClone p4 fictionet_layer_ip.NO_PMTU4
      let (p6, b5) ← ok (arenas.path_mtu6.to_slice, fun s => Std.Array.from_slice arenas.path_mtu6 s)
      let filled6 ← core.slice.Slice.fill fictionet_layer_ip.Pmtu6.Insts.CoreCloneClone p6 fictionet_layer_ip.NO_PMTU6
      ok { h0 with
        v4 := b0 s1
        v6 := b1 s3
        routes4 := b2 s5
        routes6 := b3 s7
        path_mtu_entries := (pmtu4Read.len, pmtu6Read.len)
        pmtu4 := b4 filled4
        pmtu6 := b5 filled6 }) = ok h0
    rw [Std.bind_ok, Std.bind_ok, bind_pair_ok rfl, hfill_a4, Std.bind_ok, bind_pair_ok rfl, hfill_a6, Std.bind_ok,
      bind_pair_ok rfl, hfill_r4, Std.bind_ok, bind_pair_ok rfl, hfill_r6, Std.bind_ok,
      bind_pair_ok rfl, hfill_pm4, Std.bind_ok, bind_pair_ok rfl, hfill_pm6, Std.bind_ok]
  let r0 : fictionet_layer_ip.reasm.Reassembly IpArena
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { memory := oct1, slots := Std.Array.from_slice arenas.slots sl1, count := 4#usize,
      data_max := 1504#usize, holding := 4#usize, earliest := core.num.U64.MAX }
  have hreasm_eq : fictionet_layer_ip.reasm.Reassembly.new
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      arenas.reassembly arenas.slots need = ok r0 := by
    unfold fictionet_layer_ip.reasm.Reassembly.new
    change (do
      let (s, b0) ← ok (arenas.slots.to_slice, fun s => Std.Array.from_slice arenas.slots s)
      let s1 ← core.slice.Slice.fill fictionet_layer_ip.reasm.Slot.Insts.CoreCloneClone s fictionet_layer_ip.reasm.FREE
      let t ← fictionet_layer_ip.reasm.Reassembly.new_loop
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        4#usize 1504#usize arenas.reassembly 0#usize
      ok { memory := t, slots := b0 s1, count := 4#usize, data_max := 1504#usize,
           holding := 4#usize, earliest := core.num.U64.MAX }) = ok r0
    rw [bind_pair_ok rfl, hfill_sl, Std.bind_ok, hloop_re, Std.bind_ok]
  let ip0 : fictionet_layer_ip.Ip IpArena
      (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize) :=
    { host := { h0 with
        path_mtu_entries := need.path_mtu_entries
        address_limits := (need.addresses4, need.addresses6)
        route_limits := (need.routes4, need.routes6) }
      reasm := r0 }
  refine ⟨ip0, ?_, ?_, ?_, ?_⟩
  · unfold fictionet_stack.ip_layer fictionet_layer_ip.Config.new
    simp only [hlim, Std.bind_ok]
    change fictionet_layer_ip.Ip.new _ cfg _ arenas = ok (some ip0)
    rw [IpEffect.ip_new_eq, hlay, Std.bind_ok, hfit, Std.bind_ok]
    simp only [↓reduceIte]
    rw [howed_eq, Std.bind_ok, hhost_eq, Std.bind_ok, hreasm_eq, Std.bind_ok]
  · change fictionet_layer_tcp.conn.MSS_V6.val + TcpProtoSpec.fixedHeaderLen ≤ p6.val
    rw [hp6, fictionet_layer_tcp.conn.MSS_V6_val]
    unfold TcpProtoSpec.fixedHeaderLen
    have hmin' : 1280 ≤ mtu.val := hmin
    omega
  · change p6.val + 40 = mtu.val
    have hmin' : 1280 ≤ mtu.val := hmin
    omega
  · intro h1500
    change fictionet_layer_tcp.conn.MSS_V4.val + TcpProtoSpec.fixedHeaderLen ≤ p4.val
    rw [hp4, fictionet_layer_tcp.conn.MSS_V4_val]
    unfold TcpProtoSpec.fixedHeaderLen
    omega

/-- The native IPv6 address walk keeps the pending ICMP FIFO and host
clock and IPv4 routing state, including when the address table is full. -/
private theorem configure6_loop_queue_clock
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (a : Std.Array fictionet_layer_ip.Cidr6 8#usize) (limit : Usize)
    (link : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize))
    (host host' : fictionet_layer_ip.Host IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)) (j : Usize)
    (hbound : host.v6_len.val ≤ 4)
    (run : Stack.configure6_loop a limit link host j = ok host') :
    host'.icmp = host.icmp ∧ host'.now = host.now ∧
      host'.config = host.config ∧ host'.v4 = host.v4 ∧ host'.v4_len = host.v4_len ∧
      host'.v6_len.val ≤ 4 ∧ host'.last4 = host.last4 ∧
      IpLayerHost.redirOf host' = IpLayerHost.redirOf host ∧ host'.routes6_len = host.routes6_len ∧
      host' = { host with v6 := host'.v6, v6_len := host'.v6_len } ∧
      (∀ e ∈ host'.v6.val.take host'.v6_len.val,
        e ∈ host.v6.val.take host.v6_len.val ∨
        (e ∈ a.val.take limit.val ∧ ∃ reported, fictionet_layer_link.discovery.Link.report LinkLayerState.Mem
          link e.address = ok (some (.Assigned reported)))) := by
  generalize hd : limit.val - j.val = n
  induction n using Nat.strong_induction_on generalizing j host host' with
  | h n ih =>
    rw [Stack.configure6_loop] at run
    by_cases hj : j < limit
    · simp only [hj, ↓reduceIte] at run
      obtain ⟨cidr, hcidr, run⟩ := (do_eq_ok_iff _ _ _).mp run
      have cidrMem : cidr ∈ a.val.take limit.val := by
        unfold Std.Array.index_usize at hcidr
        simp only [Std.Array.getElem?_Usize_eq] at hcidr
        cases found : a.val[j.val]? with
        | none => simp [found] at hcidr
        | some e =>
          simp only [found, ok.injEq] at hcidr
          subst e
          apply List.mem_of_getElem?
          rw [List.getElem?_take_of_lt (show j.val < limit.val from hj)]
          exact found
      obtain ⟨report, hreport, run⟩ := (do_eq_ok_iff _ _ _).mp run
      obtain ⟨assigned, hassigned, run⟩ := (do_eq_ok_iff _ _ _).mp run
      obtain ⟨host1, hhost1, run⟩ := (do_eq_ok_iff _ _ _).mp run
      have hframe : host1.icmp = host.icmp ∧ host1.now = host.now ∧
          host1.config = host.config ∧ host1.v4 = host.v4 ∧ host1.v4_len = host.v4_len ∧
          host1.v6_len.val ≤ 4 ∧ host1.last4 = host.last4 ∧
          IpLayerHost.redirOf host1 = IpLayerHost.redirOf host ∧ host1.routes6_len = host.routes6_len ∧
          host1 = { host with v6 := host1.v6, v6_len := host1.v6_len } ∧
          (∀ e ∈ host1.v6.val.take host1.v6_len.val,
            e ∈ host.v6.val.take host.v6_len.val ∨
            (e ∈ a.val.take limit.val ∧ ∃ reported, fictionet_layer_link.discovery.Link.report LinkLayerState.Mem
              link e.address = ok (some (.Assigned reported)))) := by
        by_cases ha : assigned = true
        · simp only [ha, ↓reduceIte] at hhost1
          have receipt : ∃ reported, fictionet_layer_link.discovery.Link.report LinkLayerState.Mem
              link cidr.address = ok (some (.Assigned reported)) := by
            rw [ha] at hassigned
            cases report with
            | none => simp at hassigned
            | some result =>
              cases result <;> simp at hassigned
              exact ⟨_, hreport⟩
          have haddr : ∃ s6,
              IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
              host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val =
                host.v6.val.take host.v6_len.val :=
            ⟨host.v6.to_slice, rfl, by
              have hf : (4#usize).val = 4 := by scalar_tac
              simpa only [Slice.length, Std.Array.val_to_slice, host.v6.property, hf] using hbound, by rw [Std.Array.val_to_slice]⟩
          obtain ⟨b, h1, hadd, fields, shape, readback⟩ :=
            IpLayerHost.host_add6_readback_spec IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 hlaws host _ cidr haddr
          obtain ⟨⟨hcfg, -⟩, hv4, hv4len, last4, -, -, -, hicmp, -, -, routes6, hnow,
            -, -, -, -, -, -, -, -, redirect, hfalse, htrue⟩ := fields
          rw [hadd, Std.bind_ok] at hhost1
          obtain rfl := Result.ok_injective hhost1
          refine ⟨hicmp, hnow, hcfg, hv4, hv4len, ?_, last4, redirect, routes6, shape, ?_⟩
          · cases hb : b with
            | false => rw [hfalse hb]; exact hbound
            | true =>
              obtain ⟨s6', href, hlen, -⟩ := htrue hb
              have he : s6' = h1.v6.to_slice := (Result.ok_injective href).symm
              rw [he] at hlen
              have hf : (4#usize).val = 4 := by scalar_tac
              simpa only [Slice.length, Std.Array.val_to_slice, h1.v6.property, hf] using hlen
          · cases hb : b with
            | false =>
              obtain ⟨s6', href, entries⟩ := readback hb
              have he : s6' = h1.v6.to_slice := (Result.ok_injective href).symm
              rw [he, Std.Array.val_to_slice] at entries
              intro e present
              exact Or.inl (entries ▸ present)
            | true =>
              obtain ⟨s6', href, _, entries⟩ := htrue hb
              have he : s6' = h1.v6.to_slice := (Result.ok_injective href).symm
              rw [he, Std.Array.val_to_slice] at entries
              intro e present
              rw [entries, List.mem_append, List.mem_singleton] at present
              rcases present with old | rfl
              · exact Or.inl old
              · exact Or.inr ⟨cidrMem, receipt⟩
        · simp only [ha] at hhost1
          obtain rfl := Result.ok_injective hhost1
          exact ⟨rfl, rfl, rfl, rfl, rfl, hbound, rfl, rfl, rfl, rfl, fun _ present => Or.inl present⟩
      obtain ⟨j2, hj2, tail⟩ := (do_eq_ok_iff _ _ _).mp run
      obtain ⟨j3, hj3, hjval⟩ := ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by
          clear hframe
          scalar_tac))
      rw [hj2] at hj3
      obtain rfl := Result.ok_injective hj3
      have hless : limit.val - j2.val < n := by
        have hjv : j.val < limit.val := hj
        have hone : (1#usize).val = 1 := by scalar_tac
        rw [hjval, hone]
        omega
      obtain ⟨icmp, clock, config, v4, v4Len, capacity, last4, redirect, routes6, shape, entries⟩ := hframe
      obtain ⟨hi, hn, hc, h4, h4len, hb, hlast4, hredirect, hroutes6, tailShape, tailEntries⟩ :=
        ih _ hless host1 host' j2 capacity tail rfl
      refine ⟨hi.trans icmp, hn.trans clock, hc.trans config, h4.trans v4,
        h4len.trans v4Len, hb, hlast4.trans last4, hredirect.trans redirect, hroutes6.trans routes6, ?_, ?_⟩
      · calc
          host' = { host1 with v6 := host'.v6, v6_len := host'.v6_len } := tailShape
          _ = { host with v6 := host'.v6, v6_len := host'.v6_len } := by rw [shape]
      · intro e present
        rcases tailEntries e present with prior | selected
        · exact entries e prior
        · exact Or.inr selected
    · simp only [hj, ↓reduceIte] at run
      obtain rfl := Result.ok_injective run
      exact ⟨rfl, rfl, rfl, rfl, rfl, hbound, rfl, rfl, rfl, rfl, fun _ present => Or.inl present⟩

/-- Native IPv6 reconfiguration installs the actual address walk and gateway
and runs the owed queue revalidation when the queue is nonempty. The clock,
IPv4 route cache and redirect survive both branches. -/
abbrev Configure6QueueFrame (s s' : Stack) : Prop :=
    s'.ip.host.now = s.ip.host.now ∧ s'.link = s.link ∧
    ∃ (host : fictionet_layer_ip.Host IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)) (gateway : U128),
      Stack.configure6_loop s.addrs6 s.addrs6_len s.link { s.ip.host with v6_len := 0#usize } 0#usize = ok host ∧
      (if s.gateway6 != 0#u128 then ok s.gateway6 else
        fictionet_layer_link.nd.Nd.default_router fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s.link.nd) = ok gateway ∧
      s'.ip.host.v6 = host.v6 ∧ s'.ip.host.v6_len = host.v6_len ∧
      s'.ip.host.config = { s.ip.host.config with gateway6 := gateway } ∧
      s'.ip.host.last4 = s.ip.host.last4 ∧ s'.ip.host.last6 = (0#u128, 0#u128, none) ∧
      s'.ip.host.last6_until = core.num.U64.MAX ∧ s'.generation = s.link.nd.generation ∧
      IpLayerHost.redirOf s'.ip.host = IpLayerHost.redirOf s.ip.host ∧
      host.icmp = s.ip.host.icmp ∧ host.v6_len.val ≤ 4 ∧
      host.routes6_len = s.ip.host.routes6_len ∧
      (let ready : fictionet_layer_ip.Host _ _ _ _ _ _ _ _ _ _ _ :=
         { host with
           config := { host.config with gateway6 := gateway }
           last6 := (0#u128, 0#u128, none)
           last6_until := core.num.U64.MAX }
       if s.ip.host.icmp.len != 0#usize then
         fictionet_layer_ip.Host.revalidate_owed6
           IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
           ready s.last_now = ok s'.ip.host
       else s'.ip.host = ready ∧ s'.ip.host.icmp = s.ip.host.icmp)

/-- Exact host fields changed by IPv6 synchronization. The queue result
and actual gateway remain specified by `Configure6QueueFrame`. -/
abbrev Configure6HostFrame (s s' : Stack) : Prop :=
  s'.ip.host = { s.ip.host with
    v6 := s'.ip.host.v6
    v6_len := s'.ip.host.v6_len
    config := s'.ip.host.config
    last6 := (0#u128, 0#u128, none)
    last6_until := core.num.U64.MAX
    icmp := s'.ip.host.icmp }

/-- The same native configuration walk preserves every host field outside
the actual address, gateway, IPv6 cache and owed queue updates. -/
theorem configure6_install_frame (s s' : Stack)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.configure6 s = ok s') :
    Configure6QueueFrame s s' ∧ s'.ip.reasm = s.ip.reasm ∧ s'.last_now = s.last_now ∧
      Configure6HostFrame s s' ∧
      (∀ e ∈ s'.ip.host.v6.val.take s'.ip.host.v6_len.val,
        e ∈ s.addrs6.val.take s.addrs6_len.val ∧ ∃ reported, fictionet_layer_link.discovery.Link.report LinkLayerState.Mem
          s.link e.address = ok (some (.Assigned reported))) := by
  unfold Stack.configure6 at run
  obtain ⟨host, hloop, run⟩ := (do_eq_ok_iff _ _ _).mp run
  obtain ⟨⟨link, gateway⟩, hgateway, run⟩ := (do_eq_ok_iff _ _ _).mp run
  simp only [Std.uncurry_apply_pair] at run
  have hgw : link = s.link ∧
      (if s.gateway6 != 0#u128 then ok s.gateway6 else
        fictionet_layer_link.nd.Nd.default_router fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s.link.nd) = ok gateway := by
    by_cases hg : (s.gateway6 != 0#u128) = true
    · simp only [hg, ↓reduceIte] at hgateway ⊢
      obtain ⟨hl, he⟩ := Prod.mk.inj (Result.ok_injective hgateway)
      exact ⟨hl.symm, congrArg ok he⟩
    · simp only [hg] at hgateway ⊢
      obtain ⟨chosen, hchosen, hret⟩ := (do_eq_ok_iff _ _ _).mp hgateway
      obtain ⟨hl, he⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hl.symm, he ▸ hchosen⟩
  obtain ⟨icmp, clock, config, _, _, capacity, last4, redirect, routes6, hostShape, entries⟩ :=
    configure6_loop_queue_clock hlaws s.addrs6 s.addrs6_len s.link
      { s.ip.host with v6_len := 0#usize } host 0#usize (by scalar_tac) hloop
  obtain ⟨updated, queueRun, run⟩ := (do_eq_ok_iff _ _ _).mp run
  let ready : fictionet_layer_ip.Host _ _ _ _ _ _ _ _ _ _ _ :=
    { host with
      config := { host.config with gateway6 := gateway }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX }
  change (if host.icmp.len != 0#usize then
    fictionet_layer_ip.Host.revalidate_owed6 _ ready s.last_now else ok ready) = ok updated at queueRun
  rw [icmp] at queueRun
  have frame : updated = { ready with icmp := updated.icmp } := by
    by_cases pending : (s.ip.host.icmp.len != 0#usize) = true
    · simp only [pending, ↓reduceIte] at queueRun
      unfold fictionet_layer_ip.Host.revalidate_owed6 at queueRun
      simp only [Std.lift, Std.bind_ok] at queueRun
      obtain ⟨⟨metadata, bytes, count, size, start, len⟩, _, tail⟩ :=
        (do_eq_ok_iff _ _ _).mp queueRun
      rw [← Result.ok_injective tail]
    · simp only [pending] at queueRun
      obtain rfl := Result.ok_injective queueRun
      rfl
  obtain ⟨⟨v4, v6⟩, haddresses, run⟩ := (do_eq_ok_iff _ _ _).mp run
  simp only [Std.uncurry_apply_pair] at run
  iterate 19
    obtain ⟨value, hvalue, run⟩ := (do_eq_ok_iff _ _ _).mp run
  obtain ⟨_, _, run⟩ := (do_eq_ok_iff _ _ _).mp run
  simp only [Std.lift, Std.bind_ok] at run
  obtain rfl := Result.ok_injective run
  have completeFrame : updated = { s.ip.host with
      v6 := updated.v6, v6_len := updated.v6_len, config := updated.config,
      last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX, icmp := updated.icmp } := by
    rw [frame]
    dsimp only [ready]
    rw [hostShape]
  refine ⟨?_, rfl, rfl, completeFrame, ?_⟩
  rotate_left
  · intro e present
    rw [frame] at present
    change e ∈ host.v6.val.take host.v6_len.val at present
    rcases entries e present with old | selected
    · have zero : (0#usize).val = 0 := rfl
      simp only [zero, List.take_zero, List.not_mem_nil] at old
    · exact selected
  refine ⟨?_, hgw.1, host, gateway, hloop, hgw.2, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, icmp, capacity, routes6, ?_⟩
  · rw [frame]; exact clock
  · rw [frame]
  · rw [frame]
  · rw [frame]; change { host.config with gateway6 := gateway } = _
    rw [config]
  · rw [frame]; exact last4
  · rw [frame]
  · rw [frame]
  · rw [hgw.1]
  · rw [frame]; exact redirect
  · change if s.ip.host.icmp.len != 0#usize then
        fictionet_layer_ip.Host.revalidate_owed6 _ ready s.last_now = ok updated
      else updated = ready ∧ updated.icmp = s.ip.host.icmp
    by_cases pending : (s.ip.host.icmp.len != 0#usize) = true
    · simpa only [pending, ↓reduceIte] using queueRun
    · simp only [pending] at queueRun ⊢
      obtain rfl := Result.ok_injective queueRun
      exact ⟨rfl, icmp⟩

theorem configure6_host_frame (s s' : Stack)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.configure6 s = ok s') :
    Configure6QueueFrame s s' ∧ s'.ip.reasm = s.ip.reasm ∧ s'.last_now = s.last_now ∧
      Configure6HostFrame s s' := by
  obtain ⟨queue, reasm, clock, host, _⟩ := configure6_install_frame s s' hlaws run
  exact ⟨queue, reasm, clock, host⟩

theorem configure6_state_frame (s s' : Stack)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.configure6 s = ok s') :
    Configure6QueueFrame s s' ∧ s'.ip.reasm = s.ip.reasm ∧ s'.last_now = s.last_now := by
  obtain ⟨queue, reasm, clock, _⟩ := configure6_host_frame s s' hlaws run
  exact ⟨queue, reasm, clock⟩

theorem configure6_queue_clock (s s' : Stack)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.configure6 s = ok s') : Configure6QueueFrame s s' :=
  (configure6_state_frame s s' hlaws run).1

/-- The actual configurator owes exactly the surviving queued frames under its
new gateway and installed IPv6 addresses. -/
theorem configure6_owed_geometry (s s' : Stack) (frames : List StackBoundary.Frame)
    (laws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (owed : IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s.ip.host.icmp frames)
    (countBound : s.ip.host.icmp.count.val + s.ip.host.icmp.count.val ≤ Usize.max)
    (noStatic : s.ip.host.routes6_len = 0#usize)
    (run : Stack.configure6 s = ok s') :
    IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s'.ip.host.icmp
      (frames.filterMap (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6
        (s'.ip.host.v6.val.take s'.ip.host.v6_len.val))) ∧
      s'.ip.host.icmp.count = s.ip.host.icmp.count ∧ s'.ip.host.icmp.size = s.ip.host.icmp.size ∧
      s'.ip.host.icmp.start = s.ip.host.icmp.start := by
  obtain ⟨_, _, host, gateway, _, _, addresses, addressCount, config, _, _, _, _, _,
    queue, capacity, routes, queueRun⟩ := configure6_queue_clock s s' laws run
  let ready : fictionet_layer_ip.Host _ _ _ _ _ _ _ _ _ _ _ :=
    { host with
      config := { host.config with gateway6 := gateway }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX }
  let mem := IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
  have input : IpLayerQueue.Owes mem ready.icmp frames := by
    change IpLayerQueue.Owes mem host.icmp frames
    rw [queue]
    exact owed
  have room : ready.icmp.count.val + ready.icmp.count.val ≤ Usize.max := by
    change host.icmp.count.val + host.icmp.count.val ≤ Usize.max
    rw [queue]
    exact countBound
  have noRoutes : ready.routes6_len = 0#usize := routes.trans noStatic
  by_cases pending : (s.ip.host.icmp.len != 0#usize) = true
  · simp only [pending, ↓reduceIte] at queueRun
    have fits : ready.v6_len.val ≤ ready.v6.to_slice.length := by
      have four : (4#usize).val = 4 := by scalar_tac
      simpa only [ready, Slice.length, Std.Array.val_to_slice, host.v6.property, four] using capacity
    obtain ⟨updated, result, _, count, size, start, output⟩ := IpLayerDropTo.revalidate_owed6_spec
      mem laws ready s.last_now ready.v6.to_slice rfl fits noRoutes frames input room
    have same := Result.ok_injective (result.symm.trans queueRun)
    rw [same] at output count size start
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [addresses, addressCount, config]
      simpa only [ready, Std.Array.val_to_slice] using output
    · exact count.trans (congrArg fictionet_layer_ip.icmp.Icmp.count queue)
    · exact size.trans (congrArg fictionet_layer_ip.icmp.Icmp.size queue)
    · exact start.trans (congrArg fictionet_layer_ip.icmp.Icmp.start queue)
  · simp only [pending] at queueRun
    have zero : s.ip.host.icmp.len.val = 0 := by simpa using pending
    have empty : frames = [] := List.eq_nil_of_length_eq_zero (owed.frames_len.trans zero)
    rw [empty, List.filterMap_nil, queueRun.2]
    exact ⟨by simpa only [empty] using owed, rfl, rfl, rfl⟩

theorem configure6_owed_queue (s s' : Stack) (frames : List StackBoundary.Frame)
    (laws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (owed : IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s.ip.host.icmp frames)
    (countBound : s.ip.host.icmp.count.val + s.ip.host.icmp.count.val ≤ Usize.max)
    (noStatic : s.ip.host.routes6_len = 0#usize)
    (run : Stack.configure6 s = ok s') :
    IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s'.ip.host.icmp
      (frames.filterMap (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6
        (s'.ip.host.v6.val.take s'.ip.host.v6_len.val))) :=
  (configure6_owed_geometry s s' frames laws owed countBound noStatic run).1

/-- Native sync retains the host clock. Equal generations preserve the
entire stack; changed generations use the actual IPv6 configuration step. -/
theorem sync6_state_frame (s s' : Stack) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.sync6 s = ok (changed, s')) :
    (s'.ip.host.now = s.ip.host.now ∧
      (changed = false → s' = s) ∧
      (changed = true → Stack.configure6 s = ok s')) ∧
      s'.ip.reasm = s.ip.reasm ∧ s'.last_now = s.last_now := by
  unfold Stack.sync6 at run
  by_cases hg : s.link.nd.generation = s.generation
  · simp only [hg, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨⟨rfl, fun _ => rfl, fun h => Bool.noConfusion h⟩, rfl, rfl⟩
  · simp only [hg, ↓reduceIte] at run
    obtain ⟨configured, hconfigured, hret⟩ := (do_eq_ok_iff _ _ _).mp run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    have frame := configure6_state_frame s configured hlaws hconfigured
    exact ⟨⟨frame.1.1, fun h => Bool.noConfusion h, fun _ => hconfigured⟩, frame.2⟩

theorem sync6_queue_clock (s s' : Stack) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.sync6 s = ok (changed, s')) :
    s'.ip.host.now = s.ip.host.now ∧
      (changed = false → s' = s) ∧
      (changed = true → Stack.configure6 s = ok s') :=
  (sync6_state_frame s s' changed hlaws run).1

/-- A changed native synchronization has the exact configuration host
frame; unchanged synchronization keeps the entire original stack. -/
theorem sync6_host_frame (s s' : Stack) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.sync6 s = ok (changed, s')) :
    (changed = false → s' = s) ∧ (changed = true → Configure6HostFrame s s') := by
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s s' changed hlaws run
  exact ⟨unchanged, fun yes => (configure6_host_frame s s' hlaws (configured yes)).2.2.2⟩

/-- The actual sync either keeps the original queue or produces the
configuration step's exact filtered FIFO. -/
theorem sync6_owed_geometry (s s' : Stack) (changed : Bool) (frames : List StackBoundary.Frame)
    (laws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (owed : IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s.ip.host.icmp frames)
    (countBound : s.ip.host.icmp.count.val + s.ip.host.icmp.count.val ≤ Usize.max)
    (noStatic : s.ip.host.routes6_len = 0#usize)
    (run : Stack.sync6 s = ok (changed, s')) :
    IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s'.ip.host.icmp
      (if changed then
        frames.filterMap (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6
          (s'.ip.host.v6.val.take s'.ip.host.v6_len.val))
       else frames) ∧ s'.ip.host.icmp.count = s.ip.host.icmp.count ∧
       s'.ip.host.icmp.size = s.ip.host.icmp.size ∧ s'.ip.host.icmp.start = s.ip.host.icmp.start := by
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s s' changed laws run
  cases changed with
  | false =>
    rw [unchanged rfl]
    exact ⟨owed, rfl, rfl, rfl⟩
  | true => exact configure6_owed_geometry s s' frames laws owed countBound noStatic (configured rfl)

theorem sync6_owed_queue (s s' : Stack) (changed : Bool) (frames : List StackBoundary.Frame)
    (laws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (owed : IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s.ip.host.icmp frames)
    (countBound : s.ip.host.icmp.count.val + s.ip.host.icmp.count.val ≤ Usize.max)
    (noStatic : s.ip.host.routes6_len = 0#usize)
    (run : Stack.sync6 s = ok (changed, s')) :
    IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s'.ip.host.icmp
      (if changed then frames.filterMap (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6
        (s'.ip.host.v6.val.take s'.ip.host.v6_len.val)) else frames) :=
  (sync6_owed_geometry s s' changed frames laws owed countBound noStatic run).1

open FictionetSpec.Ip FictionetSpec.Ip.Host in
/-- Native synchronization yields the exact modeled FIFO and valid
routing state for its surviving frames. The changed branch resets IPv6
route entries and keeps the IPv4 Redirect and learned PMTU. -/
theorem sync6_owed_refines (s s' : Stack) (changed : Bool)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State}
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (run : Stack.sync6 s = ok (changed, s')) :
    let addresses := s'.ip.host.v6.val.take s'.ip.host.v6_len.val
    let frames := if changed then
      q.owed.filterMap (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6 addresses)
      else q.owed
    IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s'.ip.host.icmp frames ∧
      IpLayerHost.PathsInv s'.ip.host.config (IpLayerHost.redirOf s'.ip.host)
        (if changed then { q.paths with routes := q.paths.routes.filter (fun e => !e.key.ipv6) } else q.paths) ∧
      ∀ f ∈ frames, IpLayerSend.OwedFrameOk s'.ip.host.config e4
        (if changed then addresses else e6) g4 g6 (IpLayerHost.redirOf s'.ip.host) f := by
  refine ⟨sync6_owed_queue s s' changed q.owed inv.memLaws inv.owed inv.icmpCountHalf inv.routes6Empty run, ?_⟩
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s s' changed inv.memLaws run
  cases changed with
  | false =>
    rw [unchanged rfl]
    simpa only [inv.cfgEq, Bool.false_eq_true, ↓reduceIte] using And.intro inv.paths inv.owedOk
  | true =>
    obtain ⟨_, _, _, gateway, _, _, _, _, config, _, _, _, _, redirect, _⟩ :=
      configure6_queue_clock s s' inv.memLaws (configured rfl)
    refine ⟨?_, ?_⟩
    · simpa only [config, inv.cfgEq, redirect, ↓reduceIte] using
        IpLayerHost.pathsInv_reconfigure6 c gateway (IpLayerHost.redirOf s.ip.host) q.paths inv.paths
    · intro f member
      obtain ⟨packet, pending, survives⟩ := List.mem_filterMap.mp member
      rw [config] at survives
      simp only [config, inv.cfgEq, redirect, ↓reduceIte]
      exact IpLayerDropTo.revalidate_frame6_owed_ok c e4 e6
        (s'.ip.host.v6.val.take s'.ip.host.v6_len.val) g4 g6
        (IpLayerHost.redirOf s.ip.host) q.paths inv.paths gateway packet f
        (inv.owedOk packet pending) survives

section Sync6Reassembly

open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerHost IpLayerReassemble IpLayerV6

/-- An actual assigned-address report refers to a valid native own address. -/
theorem link_assigned_query_valid {cfg : _root_.Link.Calls.Config}
    {link : LinkLayerState.ArrayLink} {q : _root_.Link.Calls.State}
    (inv : LinkLayerState.StateInv cfg link q) (address reported : U128)
    (run : fictionet_layer_link.discovery.Link.report LinkLayerState.Mem link address =
      ok (some (.Assigned reported))) :
    address ≠ 0#u128 ∧ address ≠ 1#u128 ∧ address.val / 2 ^ 120 ≠ 255 := by
  obtain ⟨report, result, reading⟩ := LinkLayerNdCore.report_spec inv address
  have same := Result.ok_injective (result.symm.trans run)
  subst report
  simp only [Option.map_some, LinkLayerState.readAddressReport] at reading
  unfold _root_.Link.Calls.State.reportOf at reading
  split at reading
  · rename_i assigned
    obtain ⟨current, present, matched⟩ := List.any_eq_true.mp assigned
    simp only [Bool.and_eq_true, beq_iff_eq] at matched
    have addressEq := matched.1
    rw [inv.own_eq] at present
    obtain ⟨own, present, mapped⟩ := List.mem_filterMap.mp present
    have valid : own.address ≠ 0#u128 ∧ own.address ≠ 1#u128 ∧
        own.address.val / 2 ^ 120 ≠ 255 := by
      obtain ⟨i, bound, elem⟩ := List.getElem_of_mem present
      have index : i < link.nd.own_len.val := by
        rw [List.length_take] at bound
        omega
      have get : link.nd.own.val[i]? = some own := by
        rw [← List.getElem?_take_of_lt index, List.getElem?_eq_getElem bound, elem]
      exact inv.own_nonzero i index own get
    cases state : own.state <;>
      simp only [state, Option.some.injEq, reduceCtorEq] at mapped
    all_goals
      subst current
      simp only [LinkLayerState.ip6Of_toList] at addressEq
      have sameAddress := LinkLayerState.bytes16_inj addressEq
      rw [← sameAddress]
      exact valid
  · cases found : q.dups.find? (fun d => d.1.toList == LinkLayerState.bytes16 address) <;>
      simp only [found, Option.some.injEq, reduceCtorEq] at reading

theorem link_assigned_address_valid {cfg : _root_.Link.Calls.Config}
    {link : LinkLayerState.ArrayLink} {q : _root_.Link.Calls.State}
    (inv : LinkLayerState.StateInv cfg link q) (address : U128)
    (run : fictionet_layer_link.discovery.Link.report LinkLayerState.Mem link address =
      ok (some (.Assigned address))) :
    address ≠ 0#u128 ∧ address ≠ 1#u128 ∧ address.val / 2 ^ 120 ≠ 255 :=
  link_assigned_query_valid inv address address run

/-- Every installed CIDR is selected by the actual address walk and satisfies
the input prefix bound and the Link own-address validity certificate. -/
theorem sync6_installed_addresses_valid (s s' : Stack) (changed : Bool)
    {cfg : _root_.Link.Calls.Config} {linkState : _root_.Link.Calls.State}
    (laws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (linkInv : LinkLayerState.StateInv cfg s.link linkState)
    (prefixes : ∀ e ∈ s.addrs6.val.take s.addrs6_len.val, e.«prefix».val ≤ 128)
    (run : Stack.sync6 s = ok (changed, s')) :
    changed = true → ∀ e ∈ s'.ip.host.v6.val.take s'.ip.host.v6_len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
  intro changedYes e present
  obtain ⟨_, _, configured⟩ := sync6_queue_clock s s' changed laws run
  have installed := (configure6_install_frame s s' laws (configured changedYes)).2.2.2.2
  obtain ⟨source, reported, receipt⟩ := installed e present
  obtain ⟨nonzero, nonloopback, nonmulticast⟩ := link_assigned_query_valid linkInv e.address reported receipt
  refine ⟨prefixes e source, nonmulticast, ?_, ?_⟩
  · intro zero
    apply nonzero
    apply UScalar.eq_of_val_eq
    exact zero
  · intro one
    apply nonloopback
    apply UScalar.eq_of_val_eq
    exact one

private theorem slotMatches_config_frame {cfg cfg' : HostConfig}
    {dataMax i : Nat} {bs : Slice U8} {slot : fictionet_layer_ip.reasm.Slot}
    {key : Key} {entry : Reassembly}
    (sameTimeout : timeout cfg' = timeout cfg)
    (sameIpv4 : destined4 cfg' = destined4 cfg)
    (matched : SlotMatches cfg dataMax bs i slot key entry) :
    SlotMatches cfg' dataMax bs i slot key entry where
  keyEq := matched.keyEq
  keyCanon := matched.keyCanon
  phaseMatch := matched.phaseMatch
  deadlineEq := by rw [sameTimeout]; exact matched.deadlineEq
  firstEq := matched.firstEq
  timeoutEq := by rw [sameTimeout]; exact matched.timeoutEq
  lastWitness := matched.lastWitness
  gathering := by
    intro active
    simpa only [sameIpv4] using matched.gathering active

private theorem reasmInv_config_frame {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {cfg cfg' : HostConfig}
    {reasm : fictionet_layer_ip.reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {table : List (Key × Reassembly)}
    (sameTimeout : timeout cfg' = timeout cfg)
    (sameIpv4 : destined4 cfg' = destined4 cfg)
    (matched : ReasmInv mem cfg reasm table) : ReasmInv mem cfg' reasm table where
  wf := matched.wf
  pairwise := matched.pairwise
  matchSlices := by
    intro slots bytes hslots hbytes
    obtain ⟨earliest, active, present⟩ := matched.matchSlices slots bytes hslots hbytes
    refine ⟨earliest, ?_, ?_⟩
    · intro i bound valid isActive
      obtain ⟨entry, member, entryMatch⟩ := active i bound valid isActive
      exact ⟨entry, member, slotMatches_config_frame sameTimeout sameIpv4 entryMatch⟩
    · intro key entry member
      obtain ⟨i, bound, valid, isActive, entryMatch⟩ := present key entry member
      exact ⟨i, bound, valid, isActive, slotMatches_config_frame sameTimeout sameIpv4 entryMatch⟩

/-- Actual synchronization preserves current slot matching and stored IPv6
facts. This does not assert that the newly installed configuration is valid. -/
theorem sync6_reasm_inv (s s' : Stack) (changed : Bool)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (stored : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (run : Stack.sync6 s = ok (changed, s')) :
    let addresses := if changed then s'.ip.host.v6.val.take s'.ip.host.v6_len.val else e6
    ReasmInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      (hostOf s'.ip.host.config e4 addresses g4 g6) s'.ip.reasm q.reasm ∧
      ReasmV6Stored (protocolConfig6 (hostOf s'.ip.host.config e4 addresses g4 g6)) q.reasm ∧
      s'.ip.host.now = s.ip.host.now ∧ s'.last_now = s.last_now := by
  obtain ⟨⟨clock, unchanged, configured⟩, reasm, watermark⟩ := sync6_state_frame s s' changed inv.memLaws run
  refine ⟨?_, stored, clock, watermark⟩
  rw [reasm]
  cases changed with
  | false =>
    rw [unchanged rfl, inv.cfgEq]
    exact inv.reasm
  | true =>
    obtain ⟨_, _, _, gateway, _, _, _, _, config, _⟩ :=
      configure6_queue_clock s s' inv.memLaws (configured rfl)
    refine reasmInv_config_frame (cfg := hostOf c e4 e6 g4 g6) ?_ ?_ inv.reasm
    · rw [config, inv.cfgEq]
      funext key
      cases key <;> rfl
    · rw [config, inv.cfgEq]
      rfl

/-- The native writer supplies every unchanged configuration field.
Address validity and IPv6 MTU support are separate missing validations. -/
theorem sync6_config_ok (s s' : Stack) (changed : Bool)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (run : Stack.sync6 s = ok (changed, s'))
    (addressesValid : changed = true → ∀ e ∈ s'.ip.host.v6.val.take s'.ip.host.v6_len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (ipv6Mtu : changed = true → s'.ip.host.v6.val.take s'.ip.host.v6_len.val ≠ [] → 1280 ≤ c.mtu.val) :
    ConfigOk s'.ip.host.config e4
      (if changed then s'.ip.host.v6.val.take s'.ip.host.v6_len.val else e6) g4 g6 := by
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s s' changed inv.memLaws run
  cases changed with
  | false =>
    rw [unchanged rfl, inv.cfgEq]
    exact inv.cfgOk
  | true =>
    obtain ⟨_, _, _, gateway, _, _, _, _, config, _⟩ :=
      configure6_queue_clock s s' inv.memLaws (configured rfl)
    rw [config, inv.cfgEq]
    obtain ⟨minimum, maximum, hop, reasm, any, valid4, _, groups4, groups6⟩ := inv.cfgOk
    refine ⟨?_, maximum, hop, reasm, any, valid4, addressesValid rfl, groups4, groups6⟩
    change (if s'.ip.host.v6.val.take s'.ip.host.v6_len.val = [] then 576 else 1280) ≤ c.mtu.val
    split_ifs with empty
    · split_ifs at minimum <;> omega
    · exact ipv6Mtu rfl empty

private theorem reasm_v4_expirable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128}
    {reasm : fictionet_layer_ip.reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {table : List (Key × Reassembly)}
    (valid : ConfigOk c e4 e6 g4 g6)
    (matched : ReasmInv mem (hostOf c e4 e6 g4 g6) reasm table) :
    ∀ key entry, (key, entry) ∈ table → (∃ source destination protocol ident,
      key = .v4 source destination protocol ident) →
      ∀ redir paths, PathsInv c redir paths →
        V4ExpirableWith (hostOf c e4 e6 g4 g6) paths (IpLayerSend.OwedFrameOk c e4 e6 g4 g6 redir) entry := by
  intro key entry member ⟨source, destination, protocol, ident, keyV4⟩ redir paths pathsOk
  obtain ⟨slots, bytes, hslots, hbytes, _⟩ := matched.wf.memSlices
  obtain ⟨_, _, present⟩ := matched.matchSlices slots bytes hslots hbytes
  obtain ⟨i, _, inSlots, _, entryMatch⟩ := present key entry member
  let slot := slots.val[i]'inSlots
  have version : slot.key.version = .V4 := by
    have keyed := entryMatch.keyEq
    rw [keyV4] at keyed
    unfold keyOf at keyed
    cases hv : slot.key.version with
    | V4 => rfl
    | V6 => rw [hv] at keyed; cases keyed
  have canonical := entryMatch.keyCanon
  change KeyCanonical slot.key at canonical
  unfold KeyCanonical at canonical
  rw [version] at canonical
  let src : U32 := UScalar.ofNatCore slot.key.source.val canonical.1
  let dst : U32 := UScalar.ofNatCore slot.key.destination.val canonical.2.1
  rcases entryMatch.phaseMatch with ⟨gathering, _⟩ | ⟨_, abandoned⟩
  · apply IpLayerV4.v4_expirable_of_zero c e4 e6 g4 g6 valid entry src dst slot.key.protocol ?_ redir paths pathsOk
    intro zero presentZero
    obtain ⟨_, _, _, stored⟩ := (entryMatch.gathering gathering).zero_kept zero presentZero
    rw [version] at stored
    obtain ⟨_, minHead, maxHead, _, header, _, trusted, offset, more, headLen, totalLen,
      srcBytes, dstBytes, addressed, proto, _⟩ := stored
    refine ⟨by rw [headLen]; exact header, trusted, offset, more, by omega, by omega, totalLen, ?_, ?_, addressed, proto⟩
    · change source4 zero.invoking = natBytes 4 (slot.key.source.val % 2 ^ 32) at srcBytes
      simpa only [src, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt canonical.1] using srcBytes
    · change destination4 zero.invoking = natBytes 4 (slot.key.destination.val % 2 ^ 32) at dstBytes
      simpa only [dst, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt canonical.2.1] using dstBytes
  · exact Or.inl (Or.inr (Or.inl abandoned))

/-- The current trusted native IPv4 slots supply their timeout-response
certificate under the separately validated current configuration. -/
theorem sync6_v4_expirable (s s' : Stack) (changed : Bool)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (stored : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (run : Stack.sync6 s = ok (changed, s'))
    (valid : ConfigOk s'.ip.host.config e4
      (if changed then s'.ip.host.v6.val.take s'.ip.host.v6_len.val else e6) g4 g6) :
    let addresses := if changed then s'.ip.host.v6.val.take s'.ip.host.v6_len.val else e6
    ∀ key entry, (key, entry) ∈ q.reasm → (∃ source destination protocol ident,
      key = .v4 source destination protocol ident) →
      ∀ redir paths, PathsInv s'.ip.host.config redir paths →
        V4ExpirableWith (hostOf s'.ip.host.config e4 addresses g4 g6) paths
          (IpLayerSend.OwedFrameOk s'.ip.host.config e4 addresses g4 g6 redir) entry :=
  reasm_v4_expirable valid (sync6_reasm_inv s s' changed inv stored run).1

/-- Actual synchronization supplies the current IP invariant once its new
IPv6 address validity and MTU requirements have independently been established.
No historical RFC run is changed or claimed here. -/
theorem sync6_post_inv (s s' : Stack) (changed : Bool)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (stored : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (run : Stack.sync6 s = ok (changed, s'))
    (addressesValid : changed = true → ∀ e ∈ s'.ip.host.v6.val.take s'.ip.host.v6_len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (ipv6Mtu : changed = true → s'.ip.host.v6.val.take s'.ip.host.v6_len.val ≠ [] → 1280 ≤ c.mtu.val) :
    let addresses := if changed then s'.ip.host.v6.val.take s'.ip.host.v6_len.val else e6
    let post : Whole.State := { q with
      owed := if changed then q.owed.filterMap
        (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6 addresses) else q.owed
      paths := if changed then { q.paths with routes := q.paths.routes.filter (fun e => !e.key.ipv6) } else q.paths }
    IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      s'.ip.host.config e4 addresses g4 g6 s'.ip post ∧
      ReasmV6Stored (protocolConfig6 (hostOf s'.ip.host.config e4 addresses g4 g6)) post.reasm := by
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s s' changed inv.memLaws run
  cases changed with
  | false =>
    rw [unchanged rfl]
    simpa only [inv.cfgEq, Bool.false_eq_true, ↓reduceIte] using And.intro inv stored
  | true =>
    have four : (4#usize).val = 4 := by scalar_tac
    simp only [↓reduceIte]
    have valid := sync6_config_ok s s' true inv run addressesValid ipv6Mtu
    have shape := (sync6_host_frame s s' true inv.memLaws run).2 rfl
    obtain ⟨_, reasm, _⟩ := sync6_state_frame s s' true inv.memLaws run
    obtain ⟨_, _, host, gateway, _, _, _, addressCount, config, _, _, _, _, _, _, capacity, _⟩ :=
      configure6_queue_clock s s' inv.memLaws (configured rfl)
    have sameMtu : s'.ip.host.config.mtu = c.mtu := by rw [config, inv.cfgEq]
    have sameHop4 : hop4For s'.ip.host.config e4 = hop4For c e4 := by rw [config, inv.cfgEq]; rfl
    have sameLimit4 : FictionetSpec.Ip.Host.limit4
        (hostOf s'.ip.host.config e4 (s'.ip.host.v6.val.take s'.ip.host.v6_len.val) g4 g6) =
        FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) := by rw [config, inv.cfgEq]; rfl
    obtain ⟨owed, count, size, _⟩ := sync6_owed_geometry s s' true q.owed inv.memLaws inv.owed
      inv.icmpCountHalf inv.routes6Empty run
    obtain ⟨_, paths, owedOk⟩ := sync6_owed_refines s s' true inv run
    refine ⟨{
      memLaws := inv.memLaws
      cfgEq := rfl
      cfgOk := valid
      pmax := by
        refine { payload4 := ?_, payload6 := ?_, mtu6_eq := ?_,
                 mtu6_floor := ?_, mtu6_le := ?_ }
        · have prior := inv.pmax.payload4
          rw [shape]
          simpa only [sameMtu, inv.cfgEq] using prior
        · have prior := inv.pmax.payload6
          rw [shape]
          simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hostOf_mtu6] at prior ⊢
          simpa only [sameMtu, inv.cfgEq] using prior
        · have prior := inv.pmax.mtu6_eq
          rw [shape]
          simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hostOf_mtu6, IpLayerPmtu.hostMtu6] at prior ⊢
          simpa only [sameMtu, inv.cfgEq] using prior
        · have prior := inv.pmax.mtu6_floor
          rw [shape]
          simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hostOf_mtu6] at prior ⊢
          simpa only [sameMtu, inv.cfgEq] using prior
        · have prior := inv.pmax.mtu6_le
          rw [shape]
          simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hostOf_mtu6] at prior ⊢
          simpa only [sameMtu, inv.cfgEq] using prior
      addr4 := by rw [shape]; exact inv.addr4
      addr6 := ⟨s'.ip.host.v6.to_slice, rfl, ?_, by simp only [Std.Array.val_to_slice]⟩
      groups4Len := by rw [shape]; exact inv.groups4Len
      groups4Take := by rw [shape]; exact inv.groups4Take
      groups6Len := by rw [shape]; exact inv.groups6Len
      groups6Take := by rw [shape]; exact inv.groups6Take
      last4 := by rw [shape, sameHop4]; exact inv.last4
      last4Redir := by rw [shape]; exact inv.last4Redir
      last6 := by
        rw [shape]
        intro source destination hop impossible
        have contradiction := congrArg (fun value => value.2.2) impossible
        cases contradiction
      reasm := (sync6_reasm_inv s s' true inv stored run).1
      reasmV4Ok := sync6_v4_expirable s s' true (q := q) inv stored run valid
      owed := owed
      icmpCountHalf := by rw [count]; exact inv.icmpCountHalf
      icmpSizeMtu := by rw [size, sameMtu]; exact inv.icmpSizeMtu
      icmpSizeMax := by rw [size]; exact inv.icmpSizeMax
      owedOk := owedOk
      limit := by rw [shape]; exact inv.limit
      limit4 := by rw [shape]; exact inv.limit4
      limitLeNow := by rw [shape]; exact inv.limitLeNow
      nowBelowMax := by rw [shape]; exact inv.nowBelowMax
      paths := paths
      sent4Atomic := inv.sent4Atomic
      heldNone := inv.heldNone
      anyIpOff := by simpa only [config, inv.cfgEq] using inv.anyIpOff
      routes4Empty := by rw [shape]; exact inv.routes4Empty
      routes6Empty := by rw [shape]; exact inv.routes6Empty
      noPmtu4 := by rw [shape]; exact inv.noPmtu4
      noPmtu6 := by rw [shape]; exact inv.noPmtu6
      slotsFrozen := by rw [reasm]; exact inv.slotsFrozen
      ringFrozen := by rw [count]; exact inv.ringFrozen
      reassemblyData4 := by
        change q.reassembly_data4 = some s'.ip.reasm.data_max.val
        rw [reasm]
        exact inv.reassemblyData4
      dataRoom := by rw [reasm, sameLimit4]; exact inv.dataRoom
      sound := inv.sound
      v4Live := inv.v4Live
      pmtu := by rw [shape, sameMtu]; exact inv.pmtu
      pmtu4 := by rw [shape]; exact inv.pmtu4
      acquiring4 := by rw [shape]; exact inv.acquiring4
      holdNone := by rw [reasm]; exact inv.holdNone }, stored⟩
    rw [addressCount]
    simpa only [Slice.length, Std.Array.val_to_slice, s'.ip.host.v6.property, four] using capacity

end Sync6Reassembly

/-- When actual Link preparation has no upward notice to drain, native
prepare_link keeps the complete IP state while installing the selected
Link state and refreshing its deadline. -/
theorem prepare_link_empty_up_plan_frame (s next : Stack) (link : LinkLayerState.ArrayLink)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (plan : Option tx.LinkPlan)
    (prepared : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      LinkLayerState.Mem s.link s.last_now = ok (header, link))
    (empty : link.owed_up_len = 0#usize)
    (run : tx.Stack.prepare_link s = ok (plan, next)) :
    next.ip = s.ip ∧ next.link = link ∧ next.last_now = s.last_now ∧
      plan = header.map (fun hd => ({ len := hd.len, frame_len := if hd.len < hd.least then hd.least else hd.len } : tx.LinkPlan)) := by
  unfold tx.Stack.prepare_link at run
  rw [prepared, Std.bind_ok] at run
  simp only [uncurry_apply_pair, empty, gt_iff_lt, lt_self_iff_false, ↓reduceIte, Std.bind_ok] at run
  obtain ⟨synced, synced_eq, run⟩ := LinkLayerState.bind_success run
  have result : synced = next ∧ plan = header.map (fun hd => ({ len := hd.len, frame_len := if hd.len < hd.least then hd.least else hd.len } : tx.LinkPlan)) := by
    cases header with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨rfl, by simp_all⟩
    | some hd =>
      dsimp only at run
      split at run <;>
        (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ⟨rfl, by simp_all⟩)
  obtain ⟨same, shape⟩ := result
  subst next
  unfold Stack.sync_link_due at synced_eq
  split at synced_eq <;>
    (obtain rfl := Result.ok_injective synced_eq; exact ⟨rfl, rfl, rfl, shape⟩)

theorem prepare_link_empty_up_result_frame (s next : Stack) (link : LinkLayerState.ArrayLink)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (plan : Option tx.LinkPlan)
    (prepared : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      LinkLayerState.Mem s.link s.last_now = ok (header, link))
    (empty : link.owed_up_len = 0#usize)
    (run : tx.Stack.prepare_link s = ok (plan, next)) :
    next.ip = s.ip ∧ next.link = link ∧ next.last_now = s.last_now ∧
      (plan = none ↔ header = none) := by
  obtain ⟨ip, installed, clock, shape⟩ :=
    prepare_link_empty_up_plan_frame s next link header plan prepared empty run
  refine ⟨ip, installed, clock, ?_⟩
  rw [shape]
  cases header <;> simp

theorem prepare_link_empty_up_frame (s next : Stack) (link : LinkLayerState.ArrayLink)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (plan : Option tx.LinkPlan)
    (prepared : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      LinkLayerState.Mem s.link s.last_now = ok (header, link))
    (empty : link.owed_up_len = 0#usize)
    (run : tx.Stack.prepare_link s = ok (plan, next)) :
    next.ip = s.ip ∧ next.link = link ∧ next.last_now = s.last_now := by
  obtain ⟨ip, installed, clock, _⟩ :=
    prepare_link_empty_up_result_frame s next link header plan prepared empty run
  exact ⟨ip, installed, clock⟩

/-- A completed native Link callback leaves the entire IP state and its
pending FIFO unchanged. Emission also retains the upward notice count;
preparation and its possible notice drain are separate operations. -/
theorem emit_link_queue_frame_with_source (s next : Stack) (plan : tx.LinkPlan)
    (out written : Slice U8)
    (run : tx.Stack.emit_link s plan out = ok (next, written)) :
    next.ip = s.ip ∧ next.link.owed_up_len = s.link.owed_up_len ∧
      next.last_now = s.last_now ∧
      (plan.len ≤ plan.frame_len ∧ plan.frame_len.val ≤ out.length →
        ∃ body wire : Slice U8, body.length = plan.len.val ∧
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            LinkLayerState.Mem s.link s.last_now body = ok (next.link, wire)) := by
  unfold tx.Stack.emit_link at run
  dsimp only at run
  split at run
  · obtain ⟨⟨body, back⟩, indexed, run⟩ := LinkLayerState.bind_success run
    have bodyLen : body.length = plan.len.val := by
      change core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := plan.len } out =
        ok (body, back) at indexed
      have bound : plan.len.val ≤ out.length := by scalar_tac
      obtain ⟨⟨part, back'⟩, sliced, _, len, _⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
          ({ «end» := plan.len } : core.ops.range.RangeTo Usize) out bound)
      rw [indexed, ok.injEq] at sliced
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj sliced
      exact len
    obtain ⟨⟨link, wire⟩, emitted, run⟩ := LinkLayerState.bind_success run
    have up := LinkLayerState.emit_owed_up_eq s.link link s.last_now body wire emitted
    obtain ⟨padded, padded_eq, run⟩ := LinkLayerState.bind_success run
    obtain ⟨synced, synced_eq, run⟩ := LinkLayerState.bind_success run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold Stack.sync_link_due at synced_eq
    split at synced_eq <;>
      (obtain rfl := Result.ok_injective synced_eq; exact ⟨rfl, up, rfl, fun _ => ⟨body, wire, bodyLen, emitted⟩⟩)
  · rename_i guard
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro room
    exfalso
    apply guard
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨room.1, room.2⟩

theorem emit_link_queue_frame (s next : Stack) (plan : tx.LinkPlan)
    (out written : Slice U8)
    (run : tx.Stack.emit_link s plan out = ok (next, written)) :
    next.ip = s.ip ∧ next.link.owed_up_len = s.link.owed_up_len ∧
      next.last_now = s.last_now := by
  obtain ⟨ip, up, clock, _⟩ := emit_link_queue_frame_with_source s next plan out written run
  exact ⟨ip, up, clock⟩

/-- Preparing before both link deadlines leaves the notice queue unchanged, so it
retains the whole IP FIFO and exposes an empty upward queue for the next
native callback. The effective clock includes the old Link clock. -/
theorem prepare_link_before_due_queue_frame {c : _root_.Link.Calls.Config}
    (s prepared : Stack) (q : _root_.Link.Calls.State) (plan : Option tx.LinkPlan)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (run : tx.Stack.prepare_link s = ok (plan, prepared)) :
    prepared.ip = s.ip ∧ prepared.link.owed_up_len = 0#usize ∧
      prepared.last_now = s.last_now := by
  have native := run
  unfold tx.Stack.prepare_link at native
  obtain ⟨⟨header, link⟩, selected, _⟩ := LinkLayerState.bind_success native
  have up := LinkLayerNdCore.prepare_owed_up_eq_before_due inv s.last_now
    (callTime_max_lt (Nat.lt_min.mp early).1) (callTime_max_lt (Nat.lt_min.mp early).2) header selected
  obtain ⟨ip, installed, clock⟩ :=
    prepare_link_empty_up_frame s prepared link header plan selected (up.trans empty) run
  exact ⟨ip, by rw [installed]; exact up.trans empty, clock⟩

/-- One actually completed competing Link callback retains the entire IP
state. Device room and token availability remain separate external facts;
no future deadline equality or another scheduled visit is asserted. -/
theorem prepare_emit_link_before_due_queue_frame {c : _root_.Link.Calls.Config}
    (s prepared next : Stack) (q : _root_.Link.Calls.State) (plan : tx.LinkPlan)
    (out written : Slice U8) (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (selected : tx.Stack.prepare_link s = ok (some plan, prepared))
    (emitted : tx.Stack.emit_link prepared plan out = ok (next, written)) :
    prepared.ip = s.ip ∧ next.ip = s.ip ∧
      prepared.link.owed_up_len = 0#usize ∧ next.link.owed_up_len = 0#usize ∧
      next.last_now = s.last_now := by
  obtain ⟨ip, up, clock⟩ := prepare_link_before_due_queue_frame s prepared q (some plan)
    inv early empty selected
  obtain ⟨ip', up', clock'⟩ := emit_link_queue_frame prepared next plan out written emitted
  exact ⟨ip, ip'.trans ip, up, up'.trans up, clock'.trans clock⟩

/-- Re-entering native IP preparation uses its newly produced next hop and
the current Link header decision. Successful resolution yields the actual
Emit plan and exact returned IP state, including any legitimate settling. -/
theorem prepare_ip_ready_from_current_header (s : Stack)
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      s.ip s.last_now = ok (some ipHeader, ip))
    (resolved : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link ipHeader.requested = ok (.Now linkHeader))
    (sumFits : linkHeader.len.val + ipHeader.len.val ≤ Usize.max) :
    ∃ plan next, tx.Stack.prepare_ip s = ok (some (.Emit plan), next) ∧
      plan.request = ipHeader.requested ∧ plan.link_len = linkHeader.len ∧
      plan.total.val = linkHeader.len.val + ipHeader.len.val ∧
      plan.frame_len.val = max plan.total.val linkHeader.least.val ∧
      next.ip = ip ∧ next.link = s.link ∧ next.last_now = s.last_now := by
  obtain ⟨total, added, totalVal⟩ := ok_of_spec
    (Usize.add_spec (x := linkHeader.len) (y := ipHeader.len) (by scalar_tac))
  let plan : tx.IpOnlyPlan := { link_len := linkHeader.len, total := total, frame_len := if total < linkHeader.least then linkHeader.least else total, request := ipHeader.requested }
  have loop : tx.Stack.prepare_ip_loop s.last_now s.link s.ip none false =
      ok (s.link, ip, some (.Emit plan)) := by
    conv_lhs => rw [tx.Stack.prepare_ip_loop]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [prepared, Std.bind_ok]
    simp only [uncurry_apply_pair, resolved, Std.bind_ok, added]
    by_cases padding : total < linkHeader.least
    · rw [ite_eq_left padding, tx.Stack.prepare_ip_loop]
      simp only [↓reduceIte, plan, padding]
    · rw [ite_eq_right padding, tx.Stack.prepare_ip_loop]
      simp only [↓reduceIte, plan, padding]
  let next : Stack := { s with ip := ip, link_due := if s.link.due < s.link.arp_due then s.link.due else s.link.arp_due }
  have sync : Stack.sync_link_due { s with ip := ip } = ok next := by
    by_cases h : s.link.due < s.link.arp_due <;> simp [Stack.sync_link_due, next, h]
  have frame : plan.frame_len.val = max total.val linkHeader.least.val := by
    by_cases h : total < linkHeader.least
    · have hv : total.val < linkHeader.least.val := h
      simp only [plan, h, ↓reduceIte]
      exact (Nat.max_eq_right (Nat.le_of_lt hv)).symm
    · have hv : linkHeader.least.val ≤ total.val := by change ¬ total.val < linkHeader.least.val at h; omega
      simp only [plan, h, ↓reduceIte]
      exact (Nat.max_eq_left hv).symm
  refine ⟨plan, next, ?_, rfl, rfl, totalVal, frame, rfl, rfl, rfl⟩
  unfold tx.Stack.prepare_ip
  rw [loop, Std.bind_ok]
  simp only [uncurry_apply_pair, sync, Std.bind_ok]

/-- After the checked competing Link callback, IP preparation can re-enter
at the same clock. Next-hop resolution is required on the actual returned
Link state, not on the state from before the competing transmission. -/
theorem link_callback_then_prepare_ip_ready {c : _root_.Link.Calls.Config}
    (s selected next : Stack) (q : _root_.Link.Calls.State) (linkPlan : tx.LinkPlan)
    (out written : Slice U8)
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (selection : tx.Stack.prepare_link s = ok (some linkPlan, selected))
    (emitted : tx.Stack.emit_link selected linkPlan out = ok (next, written))
    (ipPrepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      s.ip s.last_now = ok (some ipHeader, ip))
    (resolved : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem next.link ipHeader.requested = ok (.Now linkHeader))
    (sumFits : linkHeader.len.val + ipHeader.len.val ≤ Usize.max) :
    ∃ plan final, tx.Stack.prepare_ip next = ok (some (.Emit plan), final) ∧
      plan.request = ipHeader.requested ∧ plan.link_len = linkHeader.len ∧
      plan.total.val = linkHeader.len.val + ipHeader.len.val ∧
      plan.frame_len.val = max plan.total.val linkHeader.least.val ∧
      final.ip = ip ∧ final.link = next.link ∧ final.last_now = s.last_now := by
  obtain ⟨_, sameIp, _, _, sameClock⟩ := prepare_emit_link_before_due_queue_frame
    s selected next q linkPlan out written inv early empty selection emitted
  have reentered : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      next.ip next.last_now = ok (some ipHeader, ip) := by
    rw [sameIp, sameClock]
    exact ipPrepared
  obtain ⟨plan, final, run, request, linkLen, total, frame, ipEq, linkEq, clock⟩ :=
    prepare_ip_ready_from_current_header next ip ipHeader linkHeader reentered resolved sumFits
  exact ⟨plan, final, run, request, linkLen, total, frame, ipEq, linkEq, clock.trans sameClock⟩

/-- The terminal quiet native preparation identifies the raw Link result
and retains the complete IP state and stack clock. -/
theorem native_link_quiet_source {c : _root_.Link.Calls.Config}
    (s next : Stack) (q : _root_.Link.Calls.State)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (quiet : tx.Stack.prepare_link s = ok (none, next)) :
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      LinkLayerState.Mem s.link s.last_now = ok (none, next.link) ∧
      next.ip = s.ip ∧ next.last_now = s.last_now := by
  have native := quiet
  unfold tx.Stack.prepare_link at native
  obtain ⟨⟨header, link⟩, prepared, _⟩ := LinkLayerState.bind_success native
  have up := LinkLayerNdCore.prepare_owed_up_eq_before_due inv s.last_now
    (callTime_max_lt (Nat.lt_min.mp early).1) (callTime_max_lt (Nat.lt_min.mp early).2) header prepared
  obtain ⟨ip, installed, clock, shape⟩ := prepare_link_empty_up_result_frame
    s next link header none prepared (up.trans empty) quiet
  have headerNone := shape.mp rfl
  subst header
  refine ⟨?_, ip, clock⟩
  rwa [installed]

/-- Quiet preparation appends its actual source suffix to the same Link
history. The quiet next-instant credit is used only to retain current-form
OnTime; no later call or hardware service is inferred. -/
theorem native_link_quiet_rel {c : _root_.Link.Calls.Config}
    {s next : Stack} {l h}
    (related : LinkLayerTop.TopRel c s.link l h)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (quiet : tx.Stack.prepare_link s = ok (none, next)) :
    ∃ events, LinkLayerTop.TopRel c next.link (l ++ events) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l s.last_now) events ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l events
        ((_root_.Link.Calls.rfc c).clock l s.last_now)
        ((_root_.Link.Calls.rfc c).clock l s.last_now) := by
  have keptRelated := related
  obtain ⟨q, _, _, inv, _, _⟩ := related
  obtain ⟨rawQuiet, _, _⟩ := native_link_quiet_source s next q inv early empty quiet
  obtain ⟨o, chosen, events, chose, after, stamped, _, idle⟩ :=
    LinkLayerTop.link_prepare_spec (LinkLayerNdBridge.topDeps c) s.last_now keptRelated
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    LinkLayerState.Mem s.link s.last_now = ok (o, chosen) at chose
  rw [rawQuiet, ok.injEq] at chose
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj chose
  refine ⟨events, after, stamped, ?_⟩
  intro recoverable
  exact ((idle rfl).1 recoverable).mono (Nat.le_succ _)

/-- A real quiet Link preparation removes the native outbound-ready guard.
A positive retained IP queue sets the next native IP-drain guard. No token
supply or termination of preceding Link callbacks follows from these facts. -/
theorem quiet_link_ip_reentry_guards {c : _root_.Link.Calls.Config}
    (s next : Stack) (q : _root_.Link.Calls.State)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (owed : 0 < s.ip.host.icmp.len.val)
    (quiet : tx.Stack.prepare_link s = ok (none, next)) :
    next.ip = s.ip ∧ next.last_now = s.last_now ∧
      tx.Stack.has_link_owed next = ok false ∧ tx.Stack.needs_ip_drain next = ok true := by
  obtain ⟨prepared, ip, clock⟩ := native_link_quiet_source s next q inv early empty quiet
  have readyNext := LinkLayerNdCore.prepare_none_owed_len_before_due inv s.last_now
    (callTime_max_lt (Nat.lt_min.mp early).1) (callTime_max_lt (Nat.lt_min.mp early).2) prepared
  have positive : next.ip.host.icmp.len > 0#usize := by rw [ip]; exact owed
  refine ⟨ip, clock, ?_, ?_⟩
  · simp [tx.Stack.has_link_owed, readyNext]
  · simp [tx.Stack.needs_ip_drain, fictionet_layer_ip.reasm.Reassembly.wake, positive]

/-- Native IPv6 synchronization changes IP configuration but not Link. -/
theorem sync6_link_frame (s final : Stack) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (synced : Stack.sync6 s = ok (changed, final)) : final.link = s.link := by
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s final changed hlaws synced
  cases changed with
  | false => rw [unchanged rfl]
  | true => exact (configure6_queue_clock s final hlaws (configured rfl)).2.1

/-- Native IPv6 synchronization after the quiet Link exit keeps the Link
quiet. An owed frame after synchronization enables the IP drain. -/
theorem quiet_link_sync6_ip_reentry_guards {c : _root_.Link.Calls.Config}
    (s quietState final : Stack) (q : _root_.Link.Calls.State) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize) (owed : 0 < s.ip.host.icmp.len.val)
    (quiet : tx.Stack.prepare_link s = ok (none, quietState))
    (synced : Stack.sync6 quietState = ok (changed, final))
    (owedAfter : changed = true → 0 < final.ip.host.icmp.len.val) :
    (changed = false → final.ip.host.icmp = s.ip.host.icmp) ∧ final.ip.host.now = s.ip.host.now ∧
      tx.Stack.has_link_owed final = ok false ∧ tx.Stack.needs_ip_drain final = ok true ∧
      (changed = false → final.last_now = s.last_now) := by
  obtain ⟨sameIp, clock, noLink, _⟩ := quiet_link_ip_reentry_guards
    s quietState q inv early empty owed quiet
  obtain ⟨hostClock, unchanged, _⟩ := sync6_queue_clock quietState final changed hlaws synced
  have sameLink := sync6_link_frame quietState final changed hlaws synced
  have sameIcmp (same : changed = false) : final.ip.host.icmp = s.ip.host.icmp := by
    rw [unchanged same, sameIp]
  have positive : final.ip.host.icmp.len > 0#usize := by
    cases changed with
    | false => rw [sameIcmp rfl]; exact owed
    | true => exact owedAfter rfl
  refine ⟨sameIcmp, ?_, ?_, ?_, ?_⟩
  · rw [hostClock, sameIp]
  · unfold tx.Stack.has_link_owed at noLink ⊢
    simpa only [sameLink] using noLink
  · simp [tx.Stack.needs_ip_drain, fictionet_layer_ip.reasm.Reassembly.wake, positive]
  · intro noChange
    rw [unchanged noChange]
    exact clock

/-- Exact raw Link operations performed inside a native callback. Both the
rank and relation continuations consume this shared source certificate. -/
theorem native_link_callback_source {c : _root_.Link.Calls.Config}
    (s selected next : Stack) (q : _root_.Link.Calls.State)
    (plan : tx.LinkPlan) (out written : Slice U8)
    (inv : LinkLayerState.StateInv c s.link q)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (prepared : tx.Stack.prepare_link s = ok (some plan, selected))
    (room : out.length = plan.frame_len.val)
    (emitted : tx.Stack.emit_link selected plan out = ok (next, written)) :
    ∃ (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (link : LinkLayerState.ArrayLink) (body wire : Slice U8),
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        LinkLayerState.Mem s.link s.last_now = ok (some hd, link) ∧
      body.length = hd.len.val ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
        LinkLayerState.Mem link s.last_now body = ok (next.link, wire) := by
  have native := prepared
  unfold tx.Stack.prepare_link at native
  obtain ⟨⟨header, link⟩, rawPrepared, _⟩ := LinkLayerState.bind_success native
  have up := LinkLayerNdCore.prepare_owed_up_eq_before_due inv s.last_now
    (callTime_max_lt (Nat.lt_min.mp early).1) (callTime_max_lt (Nat.lt_min.mp early).2) header rawPrepared
  obtain ⟨_, installed, clock, planShape⟩ := prepare_link_empty_up_plan_frame
    s selected link header (some plan) rawPrepared (up.trans empty) prepared
  cases header with
  | none => simp at planShape
  | some hd =>
    have planEq : plan = ({ len := hd.len, frame_len := if hd.len < hd.least then hd.least else hd.len } : tx.LinkPlan) := by
      simpa only [Option.map_some, Option.some.injEq] using planShape
    have planLen : plan.len = hd.len := by rw [planEq]
    have validRoom : plan.len ≤ plan.frame_len ∧ plan.frame_len.val ≤ out.length := by
      refine ⟨?_, by rw [room]⟩
      rw [planEq]
      dsimp only
      split <;> scalar_tac
    obtain ⟨_, _, _, source⟩ := emit_link_queue_frame_with_source selected next plan out written emitted
    obtain ⟨body, wire, bodyLen, rawEmitted⟩ := source validRoom
    rw [installed, clock] at rawEmitted
    have rawRoom : body.length = hd.len.val := by rw [bodyLen, planLen]
    exact ⟨hd, link, body, wire, rawPrepared, rawRoom, rawEmitted⟩

/-- The existing Link burst measure also decreases across the actual
before-deadline native prepare and correctly sized emission callback.
This bounds successful callback prefixes, not native scheduling or token supply. -/
theorem native_link_callback_burst_lt (c : _root_.Link.Calls.Config) :
    ∃ burst : LinkLayerState.ArrayLink → Nat,
      ∀ {s selected next : Stack} {l h} (plan : tx.LinkPlan) (out written : Slice U8),
        LinkLayerTop.TopRel c s.link l h →
        max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val →
        s.link.owed_up_len = 0#usize →
        tx.Stack.prepare_link s = ok (some plan, selected) →
        out.length = plan.frame_len.val →
        tx.Stack.emit_link selected plan out = ok (next, written) →
        burst next.link < burst s.link := by
  obtain ⟨_, burst, _, _, _, _, decrease, _⟩ :=
    LinkLayerTop.link_progress_spec (LinkLayerNdBridge.topDeps c)
  refine ⟨burst, ?_⟩
  intro s selected next l h plan out written related early empty prepared room emitted
  have keptRelated := related
  obtain ⟨q, _, _, inv, _, _⟩ := related
  obtain ⟨hd, link, body, wire, rawPrepared, rawRoom, rawEmitted⟩ :=
    native_link_callback_source s selected next q plan out written inv early empty prepared room emitted
  exact decrease s.last_now hd link body next.link wire keptRelated rawPrepared rawRoom rawEmitted

/-- An actual native callback extends the same Link history by the raw
prepare and emit suffixes. The crossing records the actual raw emitted
wire; identifying a device's full padded buffer is a separate fact. -/
theorem native_link_callback_rel {c : _root_.Link.Calls.Config}
    {s selected next : Stack} {l h}
    (plan : tx.LinkPlan) (out written : Slice U8)
    (related : LinkLayerTop.TopRel c s.link l h)
    (early : max s.last_now.val s.link.now.val < min s.link.due.val s.link.arp_due.val)
    (empty : s.link.owed_up_len = 0#usize)
    (prepared : tx.Stack.prepare_link s = ok (some plan, selected))
    (room : out.length = plan.frame_len.val)
    (emitted : tx.Stack.emit_link selected plan out = ok (next, written)) :
    ∃ (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (link : LinkLayerState.ArrayLink) (body wire : Slice U8)
      (esPrepare esEmit : List _root_.Link.Calls.Ev),
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        LinkLayerState.Mem s.link s.last_now = ok (some hd, link) ∧
      body.length = hd.len.val ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
        LinkLayerState.Mem link s.last_now body = ok (next.link, wire) ∧
      LinkLayerTop.TopRel c next.link (l ++ (esPrepare ++ esEmit))
        (h ++ [.down (.unit hd.requested wire.val)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l s.last_now)
        (esPrepare ++ esEmit) ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (esPrepare ++ esEmit)
        ((_root_.Link.Calls.rfc c).clock l s.last_now)
        ((_root_.Link.Calls.rfc c).clock l s.last_now) := by
  have keptRelated := related
  obtain ⟨q, _, _, inv, _, _⟩ := related
  obtain ⟨hd, link, body, wire, rawPrepared, rawRoom, rawEmitted⟩ :=
    native_link_callback_source s selected next q plan out written inv early empty prepared room emitted
  obtain ⟨o, chosen, esPrepare, chose, afterPrepare, atPrepare, ready, _⟩ :=
    LinkLayerTop.link_prepare_spec (LinkLayerNdBridge.topDeps c) s.last_now keptRelated
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    LinkLayerState.Mem s.link s.last_now = ok (o, chosen) at chose
  rw [rawPrepared, ok.injEq] at chose
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj chose
  obtain ⟨_, _, onPrepare, emitReady, _, _⟩ := ready hd rfl
  obtain ⟨after, rawWire, esEmit, produced, _, afterEmit, atEmit, onEmit⟩ := emitReady body rawRoom
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    LinkLayerState.Mem link s.last_now body = ok (after, rawWire) at produced
  rw [rawEmitted, ok.injEq] at produced
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj produced
  rw [Machines.Calls.clock_append_at atPrepare] at atEmit onEmit
  refine ⟨hd, link, body, wire, esPrepare, esEmit, rawPrepared, rawRoom, rawEmitted, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using afterEmit
  · intro e member
    rcases List.mem_append.mp member with left | right
    · exact atPrepare e left
    · exact atEmit e right
  · intro recoverable
    simpa only [List.append_assoc] using onEmit (onPrepare recoverable)

/-- A supplied finite prefix of actual native callbacks extends one initial
Link history. The existing burst bounds its length; callbacks retain the
same IP state, clock and empty notice queue. The hypotheses provide the
calls and their room, not a hardware scheduler or an eventual next token. -/
theorem native_link_callback_prefix (c : _root_.Link.Calls.Config) :
    ∃ burst : LinkLayerState.ArrayLink → Nat,
      ∀ (count : Nat) (states : Nat → Stack) {l h},
        LinkLayerTop.TopRel c (states 0).link l h →
        (states 0).link.owed_up_len = 0#usize →
        (∀ k, k < count →
          max (states k).last_now.val (states k).link.now.val <
            min (states k).link.due.val (states k).link.arp_due.val ∧
          ∃ (selected : Stack) (plan : tx.LinkPlan) (out written : Slice U8),
            tx.Stack.prepare_link (states k) = ok (some plan, selected) ∧
            out.length = plan.frame_len.val ∧
            tx.Stack.emit_link selected plan out = ok (states (k + 1), written)) →
        ∃ events controls,
          LinkLayerTop.TopRel c (states count).link (l ++ events) (h ++ controls) ∧
          controls.length = count ∧
          count + burst (states count).link ≤ burst (states 0).link ∧
          (states count).ip = (states 0).ip ∧
          (states count).last_now = (states 0).last_now ∧
          (states count).link.owed_up_len = 0#usize ∧
          (_root_.Link.Calls.rfc c).At
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) events ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l events
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now)
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) := by
  obtain ⟨burst, decreases⟩ := native_link_callback_burst_lt c
  refine ⟨burst, ?_⟩
  intro count states l h initial empty visits
  have prefixFacts : ∀ k, k ≤ count → ∃ events controls,
      LinkLayerTop.TopRel c (states k).link (l ++ events) (h ++ controls) ∧
      controls.length = k ∧ k + burst (states k).link ≤ burst (states 0).link ∧
      (states k).ip = (states 0).ip ∧ (states k).last_now = (states 0).last_now ∧
      (states k).link.owed_up_len = 0#usize ∧
      (_root_.Link.Calls.rfc c).At
        ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) events ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l events
        ((_root_.Link.Calls.rfc c).clock l (states 0).last_now)
        ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], [], ?_, rfl, by omega, rfl, rfl, empty, ?_, ?_⟩
      · simpa only [List.append_nil] using initial
      · intro e member
        simp at member
      · intro recoverable
        simpa only [List.append_nil] using recoverable
    | succ k ih =>
      intro within
      obtain ⟨events, controls, related, length, budget, sameIp, sameClock, noUp, atOld, onOld⟩ := ih (by omega)
      obtain ⟨early, selected, plan, out, written, prepared, room, emitted⟩ := visits k (by omega)
      have decrease := decreases plan out written related early noUp prepared room emitted
      obtain ⟨hd, _, _, wire, esPrepare, esEmit, _, _, _, nextRel, atNext, onNext⟩ :=
        native_link_callback_rel plan out written related early noUp prepared room emitted
      have relatedForFrame := related
      obtain ⟨q, _, _, inv, _, _⟩ := relatedForFrame
      obtain ⟨_, ipNext, _, noUpNext, clockNext⟩ := prepare_emit_link_before_due_queue_frame
        (states k) selected (states (k + 1)) q plan out written inv early noUp prepared emitted
      have clockEq : (_root_.Link.Calls.rfc c).clock (l ++ events) (states k).last_now =
          (_root_.Link.Calls.rfc c).clock l (states 0).last_now := by
        rw [sameClock]
        exact Machines.Calls.clock_append_at atOld
      rw [clockEq] at atNext onNext
      refine ⟨events ++ (esPrepare ++ esEmit), controls ++ [.down (.unit hd.requested wire.val)],
        ?_, ?_, by omega, ipNext.trans sameIp, clockNext.trans sameClock, noUpNext, ?_, ?_⟩
      · simpa only [List.append_assoc] using nextRel
      · simp only [List.length_append, List.length_singleton, length]
      · intro e member
        rcases List.mem_append.mp member with old | added
        · exact atOld e old
        · exact atNext e added
      · intro recoverable
        simpa only [List.append_assoc] using onNext (onOld recoverable)
  exact prefixFacts count (Nat.le_refl _)

/-- An actual quiet exit after the supplied callback prefix permits native
IP planning after synchronization. The IP header and Link resolution come
from the synchronized state. An unchanged generation preserves the FIFO,
and changed synchronization requires an owed frame after revalidation. -/
theorem native_link_prefix_ip_reentry (c : _root_.Link.Calls.Config) :
    ∃ burst : LinkLayerState.ArrayLink → Nat,
      ∀ (count : Nat) (states : Nat → Stack) (quietState synchronized : Stack) (changed : Bool)
        (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
          (Std.Array fictionet_layer_ip.Cidr6 4#usize)
          (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
          (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
          (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
          (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
        (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
        (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device) {l h},
        LinkLayerTop.TopRel c (states 0).link l h →
        (states 0).link.owed_up_len = 0#usize → 0 < (states 0).ip.host.icmp.len.val →
        IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 →
        (∀ k, k < count →
          max (states k).last_now.val (states k).link.now.val <
            min (states k).link.due.val (states k).link.arp_due.val ∧
          ∃ (selected : Stack) (plan : tx.LinkPlan) (out written : Slice U8),
            tx.Stack.prepare_link (states k) = ok (some plan, selected) ∧
            out.length = plan.frame_len.val ∧
            tx.Stack.emit_link selected plan out = ok (states (k + 1), written)) →
        max (states count).last_now.val (states count).link.now.val <
            min (states count).link.due.val (states count).link.arp_due.val →
        tx.Stack.prepare_link (states count) = ok (none, quietState) →
        Stack.sync6 quietState = ok (changed, synchronized) →
        (changed = true → 0 < synchronized.ip.host.icmp.len.val) →
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          synchronized.ip synchronized.last_now = ok (some ipHeader, ip) →
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
          LinkLayerState.Mem synchronized.link ipHeader.requested = ok (.Now linkHeader) →
        linkHeader.len.val + ipHeader.len.val ≤ Usize.max →
        ∃ events controls quietEvents plan final,
          LinkLayerTop.TopRel c final.link (l ++ (events ++ quietEvents)) (h ++ controls) ∧
          controls.length = count ∧ count + burst (states count).link ≤ burst (states 0).link ∧
          (changed = false → synchronized.ip.host.icmp = (states 0).ip.host.icmp) ∧
          synchronized.ip.host.now = (states 0).ip.host.now ∧
          tx.Stack.has_link_owed synchronized = ok false ∧ tx.Stack.needs_ip_drain synchronized = ok true ∧
          tx.Stack.prepare_ip synchronized = ok (some (.Emit plan), final) ∧
          plan.request = ipHeader.requested ∧ plan.link_len = linkHeader.len ∧
          plan.total.val = linkHeader.len.val + ipHeader.len.val ∧
          plan.frame_len.val = max plan.total.val linkHeader.least.val ∧
          final.ip = ip ∧ final.link = synchronized.link ∧ final.last_now = synchronized.last_now ∧
          (_root_.Link.Calls.rfc c).At
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) (events ++ quietEvents) ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (events ++ quietEvents)
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now)
            ((_root_.Link.Calls.rfc c).clock l (states 0).last_now) := by
  obtain ⟨burst, prefixFacts⟩ := native_link_callback_prefix c
  refine ⟨burst, ?_⟩
  intro count states quietState synchronized changed ip ipHeader linkHeader l h initial empty owed laws
    visits terminalEarly quiet synced owedAfter ipPrepared resolved sumFits
  obtain ⟨events, controls, related, length, budget, sameIp, sameClock, noUp, stamped, onTime⟩ :=
    prefixFacts count states initial empty visits
  obtain ⟨quietEvents, quietRelated, quietAt, quietOn⟩ :=
    native_link_quiet_rel related terminalEarly noUp quiet
  have currentRelated := related
  obtain ⟨q, _, _, inv, _, _⟩ := currentRelated
  have stillOwed : 0 < (states count).ip.host.icmp.len.val := by rw [sameIp]; exact owed
  obtain ⟨fifo, hostClock, noLink, ipNeeded, _⟩ := quiet_link_sync6_ip_reentry_guards
    (states count) quietState synchronized q changed laws inv terminalEarly noUp stillOwed quiet synced owedAfter
  have sameLink := sync6_link_frame quietState synchronized changed laws synced
  obtain ⟨plan, final, ready, request, linkLen, total, frame, finalIp, finalLink, finalClock⟩ :=
    prepare_ip_ready_from_current_header synchronized ip ipHeader linkHeader ipPrepared resolved sumFits
  have sameTick : (_root_.Link.Calls.rfc c).clock (l ++ events) (states count).last_now =
      (_root_.Link.Calls.rfc c).clock l (states 0).last_now := by
    rw [sameClock]
    exact Machines.Calls.clock_append_at stamped
  rw [sameTick] at quietAt quietOn
  refine ⟨events, controls, quietEvents, plan, final, ?_, length, budget,
    ?_, ?_, noLink, ipNeeded, ready, request, linkLen, total, frame, finalIp, finalLink, finalClock, ?_, ?_⟩
  · rw [finalLink, sameLink]
    simpa only [List.append_assoc] using quietRelated
  · intro same
    rw [fifo same, sameIp]
  · rw [hostClock, sameIp]
  · intro e member
    rcases List.mem_append.mp member with old | added
    · exact stamped e old
    · exact quietAt e added
  · intro recoverable
    simpa only [List.append_assoc] using quietOn (onTime recoverable)

/-- A correctly sized native IP callback assembles the actual settled IP
emit and current Link wrap certificates. The copied head is consumed once,
the remainder stays owed, and the callback frame has the exact zero tail.
Neither a short-buffer no-op nor device availability is used as success. -/
theorem emit_ip_ready_source_with_prefix (s : Stack) (plan : tx.IpOnlyPlan)
    (head : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (packetSpan : plan.total.val = plan.link_len.val + head.bytes.length)
    (frameFits : plan.total ≤ plan.frame_len) (room : out.length = plan.frame_len.val)
    (ipReady : ∀ body : Slice U8, body.length = head.bytes.length →
      ∃ ip packet,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          s.ip s.last_now body = ok (ip, packet) ∧
        packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
        ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
        IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          ip.host.icmp rest)
    (linkReady : ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
      ∃ link frame,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (link, frame) ∧
        frame.length = plan.total.val ∧
        frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val) :
    ∃ (next : Stack) (written body packet prefixBytes frame : Slice U8),
      tx.Stack.emit_ip s plan out = ok (next, written) ∧
      next = { s with link := next.link, ip := next.ip, link_due := if next.link.due < next.link.arp_due then next.link.due else next.link.arp_due } ∧
      next.ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
      IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        next.ip.host.icmp rest ∧
      written.length = plan.frame_len.val ∧ frame.length = plan.total.val ∧
      written.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ∧
      packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
      frame.val.drop plan.link_len.val = packet.val ∧
      IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
      body.length = head.bytes.length ∧
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        s.ip s.last_now body = ok (next.ip, packet) ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (next.link, frame) ∧
      prefixBytes.length = plan.total.val := by
  have frameBound : plan.total.val ≤ plan.frame_len.val := frameFits
  have outValLen : out.val.length = plan.frame_len.val := by simpa only [Slice.length] using room
  have linkLe : plan.link_len.val ≤ plan.total.val := by omega
  have totalLe : plan.total.val ≤ out.length := by omega
  obtain ⟨⟨body, bodyBack⟩, bodyIndex, _, bodyLen, bodyBackEq⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ({ start := plan.link_len, «end» := plan.total } : core.ops.range.Range Usize) out linkLe totalLe)
  change body.length = plan.total.val - plan.link_len.val at bodyLen
  have bodyRoom : body.length = head.bytes.length := by rw [bodyLen]; omega
  obtain ⟨ip, packet, ipEmit, packetLen, packetBytes, ipClock, remaining⟩ := ipReady body bodyRoom
  have packetValLen : packet.val.length = head.bytes.length := by simpa only [Slice.length] using packetLen
  let afterIp := bodyBack packet
  have afterIpVal : afterIp.val = out.val.setSlice! plan.link_len.val packet.val := by
    simp only [afterIp, bodyBackEq, Slice.setSlice!_val]
  have afterIpLen : afterIp.length = out.length := by
    change afterIp.val.length = out.val.length
    rw [afterIpVal, List.length_setSlice!]
  obtain ⟨⟨prefixBytes, prefixBack⟩, prefixIndex, prefixVal, prefixLen, prefixBackEq⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := plan.total } : core.ops.range.RangeTo Usize) afterIp (by rw [afterIpLen]; exact totalLe))
  change prefixBytes.val = afterIp.val.slice 0 plan.total.val at prefixVal
  obtain ⟨link, frame, wrapped, frameLen, preserved⟩ := linkReady prefixBytes prefixLen
  have frameValLen : frame.val.length = plan.total.val := by simpa only [Slice.length] using frameLen
  have afterIpValLen : afterIp.val.length = out.val.length := by simpa only [Slice.length] using afterIpLen
  have packetFits : plan.link_len.val + packet.val.length ≤ out.val.length := by
    change plan.link_len.val + packet.length ≤ out.length
    omega
  have afterIpShape : afterIp.val = out.val.take plan.link_len.val ++ packet.val ++ out.val.drop plan.total.val := by
    rw [afterIpVal, LinkStationSend.setSlice_eq _ _ _ packetFits]
    have endIp : plan.link_len.val + packet.val.length = plan.total.val := by omega
    rw [endIp]
  have prefixPacket : prefixBytes.val.drop plan.link_len.val = packet.val := by
    rw [prefixVal, List.slice, List.drop_zero, Nat.sub_zero, List.drop_take, afterIpShape]
    have firstLen : (out.val.take plan.link_len.val).length = plan.link_len.val := by
      rw [List.length_take, Nat.min_eq_left]
      change plan.link_len.val ≤ out.length
      omega
    rw [List.append_assoc, List.drop_append_of_le_length (by rw [firstLen]),
      List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
    have span : plan.total.val - plan.link_len.val = packet.val.length := by change _ = packet.length; omega
    rw [span, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have framePacket : frame.val.drop plan.link_len.val = packet.val := preserved.trans prefixPacket
  let full := prefixBack frame
  have fullVal : full.val = afterIp.val.setSlice! 0 frame.val := by
    simp only [full, prefixBackEq]
  have fullLen : full.length = out.length := by
    change full.val.length = out.val.length
    rw [fullVal, List.length_setSlice!]
    exact afterIpLen
  have fullShape : full.val = frame.val ++ afterIp.val.drop plan.total.val := by
    rw [fullVal, LinkStationSend.setSlice_eq _ _ 0 (by omega)]
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [frameValLen]
  have fullPrefix : full.val.take plan.total.val = frame.val := by
    rw [fullShape]
    have fLen : frame.val.length = plan.total.val := frameLen
    rw [← fLen, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have fullValLen : full.val.length = out.val.length := by simpa only [Slice.length] using fullLen
  have padding : ∃ written : Slice U8,
      (if plan.total < plan.frame_len then do
        let (tail, back) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice U8) full
          { start := plan.total, «end» := plan.frame_len }
        let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
        ok (back zeros)
      else ok full) = ok written ∧ written.length = plan.frame_len.val ∧
      written.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 := by
    by_cases padded : plan.total < plan.frame_len
    · obtain ⟨⟨tail, back⟩, indexed, _, tailLen, backEq⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          ({ start := plan.total, «end» := plan.frame_len } : core.ops.range.Range Usize) full
          (by exact frameFits) (by rw [fullLen, room]))
      change tail.length = plan.frame_len.val - plan.total.val at tailLen
      have tailValLen : tail.val.length = plan.frame_len.val - plan.total.val := by simpa only [Slice.length] using tailLen
      obtain ⟨zeros, filled, zerosLen, zerosVal⟩ := ok_of_spec
        (core.slice.Slice.fill.spec core.clone.CloneU8 tail 0#u8 (by simp [liftFun1]))
      have zerosCount : zeros.val.length = plan.frame_len.val - plan.total.val := by
        simpa only [Slice.length] using zerosLen.trans tailLen
      have zerosShape : zeros.val = List.replicate (plan.frame_len.val - plan.total.val) 0#u8 := by
        simpa only [Slice.length, tailValLen] using zerosVal
      refine ⟨back zeros, ?_, ?_, ?_⟩
      · rw [ite_eq_left padded]
        have nativeIndex : core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice U8) full
            { start := plan.total, «end» := plan.frame_len } = ok (tail, back) := indexed
        rw [nativeIndex, Std.bind_ok]
        simp only [uncurry_apply_pair, filled, Std.bind_ok]
      · change (back zeros).val.length = plan.frame_len.val
        rw [backEq, Slice.setSlice!_val, List.length_setSlice!]
        change full.length = plan.frame_len.val
        rw [fullLen, room]
      · rw [backEq, Slice.setSlice!_val]
        change full.val.setSlice! plan.total.val zeros.val = _
        rw [LinkStationSend.setSlice_eq _ _ plan.total.val (by omega), fullPrefix]
        have endAt : plan.total.val + zeros.val.length = full.val.length := by omega
        rw [endAt, List.drop_length, List.append_nil, zerosShape]
    · have notLt : ¬ plan.total.val < plan.frame_len.val := padded
      have equal : plan.total.val = plan.frame_len.val := by omega
      refine ⟨full, by rw [ite_eq_right padded], by rw [fullLen, room], ?_⟩
      rw [fullShape]
      have noTail : afterIp.val.drop plan.total.val = [] := List.drop_eq_nil_of_le (by
        change afterIp.length ≤ plan.total.val
        rw [afterIpLen, room, equal])
      rw [noTail, List.append_nil, ← equal, Nat.sub_self, List.replicate_zero, List.append_nil]
  obtain ⟨written, padded, writtenLen, writtenVal⟩ := padding
  have writtenPacket : (written.val.drop plan.link_len.val).take head.bytes.length = packet.val := by
    rw [writtenVal, List.drop_append_of_le_length (by rw [frameValLen]; exact linkLe), framePacket]
    rw [← packetValLen, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have writtenBytes : IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes := by
    rw [writtenPacket]
    exact packetBytes
  let next : Stack := { s with link := link, ip := ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have synced : Stack.sync_link_due { s with link := link, ip := ip } = ok next := by
    by_cases h : link.due < link.arp_due <;> simp [Stack.sync_link_due, next, h]
  refine ⟨next, written, body, packet, prefixBytes, frame, ?_, rfl, ipClock, remaining,
    writtenLen, frameLen, writtenVal, packetLen, packetBytes, framePacket, writtenBytes, bodyRoom, ipEmit, wrapped, prefixLen⟩
  unfold tx.Stack.emit_ip
  dsimp only
  have guard : ((plan.link_len ≤ plan.total) && (plan.total ≤ plan.frame_len)) &&
      (plan.frame_len ≤ Slice.len out) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨linkLe, frameFits⟩, by change plan.frame_len.val ≤ out.length; omega⟩
  rw [ite_eq_left guard]
  have nativeBody : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) out
      { start := plan.link_len, «end» := plan.total } = ok (body, bodyBack) := bodyIndex
  have nativePrefix : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) afterIp
      { «end» := plan.total } = ok (prefixBytes, prefixBack) := prefixIndex
  rw [nativeBody, Std.bind_ok]
  simp only [uncurry_apply_pair, ipEmit, Std.bind_ok]
  rw [nativePrefix, Std.bind_ok]
  simp only [uncurry_apply_pair, wrapped, Std.bind_ok]
  rw [padded, Std.bind_ok, synced, Std.bind_ok]

theorem emit_ip_ready_source (s : Stack) (plan : tx.IpOnlyPlan)
    (head : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (packetSpan : plan.total.val = plan.link_len.val + head.bytes.length)
    (frameFits : plan.total ≤ plan.frame_len) (room : out.length = plan.frame_len.val)
    (ipReady : ∀ body : Slice U8, body.length = head.bytes.length →
      ∃ ip packet,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          s.ip s.last_now body = ok (ip, packet) ∧
        packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
        ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
        IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          ip.host.icmp rest)
    (linkReady : ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
      ∃ link frame,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (link, frame) ∧
        frame.length = plan.total.val ∧
        frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val) :
    ∃ (next : Stack) (written body packet prefixBytes frame : Slice U8),
      tx.Stack.emit_ip s plan out = ok (next, written) ∧
      next = { s with link := next.link, ip := next.ip, link_due := if next.link.due < next.link.arp_due then next.link.due else next.link.arp_due } ∧
      next.ip.host.now.val = max (min s.last_now.val (U64.max - 1)) s.ip.host.now.val ∧
      IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        next.ip.host.icmp rest ∧
      written.length = plan.frame_len.val ∧ frame.length = plan.total.val ∧
      written.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ∧
      packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
      frame.val.drop plan.link_len.val = packet.val ∧
      IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
      body.length = head.bytes.length ∧
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        s.ip s.last_now body = ok (next.ip, packet) ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (next.link, frame) := by
  obtain ⟨next, written, body, packet, prefixBytes, frame, emitted, state, clock, owed,
    writtenLen, frameLen, writtenVal, packetLen, packetBytes, framePacket, writtenBytes,
    bodyRoom, ipEmit, linkWrap, _⟩ :=
    emit_ip_ready_source_with_prefix s plan head rest out packetSpan frameFits room ipReady linkReady
  exact ⟨next, written, body, packet, prefixBytes, frame, emitted, state, clock, owed,
    writtenLen, frameLen, writtenVal, packetLen, packetBytes, framePacket, writtenBytes,
    bodyRoom, ipEmit, linkWrap⟩

/-- A successful prepare identifies the actual settled queue head used by emit. -/
theorem ip_prepared_emit_leaf_with_inv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (e6 : List fictionet_layer_ip.Cidr6) (g4 : List U32) (g6 : List U128)
    (before ready : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : FictionetSpec.Ip.Host.Whole.State) (now emitNow : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (inv : IpLayerSend.IpInv mem c e4 e6 g4 g6 before q)
    (inv6 : IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      mem before now = ok (some hd, ready)) :
    ∃ (head : StackBoundary.Frame) (rest : List StackBoundary.Frame) (settledQ : FictionetSpec.Ip.Host.Whole.State),
      IpLayerSend.IpInv mem c e4 e6 g4 g6 ready settledQ ∧
      settledQ.owed = head :: rest ∧
      IpLayerQueue.Owes mem ready.host.icmp (head :: rest) ∧
      hd.len.val = head.bytes.length ∧
      IpLayerWire.addrOf hd.requested.next_hop = head.nextHop ∧
      hd.requested.bytes.val = head.bytes.length ∧ hd.requested.tos.val = head.tos ∧
      ∀ body : Slice U8, body.length = head.bytes.length →
        ∃ ip packet,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
            mem ready emitNow body = ok (ip, packet) ∧
          packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
          ip.host.now.val = max (min emitNow.val (U64.max - 1)) ready.host.now.val ∧
          IpLayerQueue.Owes mem ip.host.icmp rest ∧
          ∃ after, IpLayerSend.IpInv mem c e4 e6 g4 g6 ip after ∧ after.owed = rest ∧
            FictionetSpec.Ip.Host.Whole.Step (IpLayerHost.hostOf c e4 e6 g4 g6) IpLayerHost.ipChoices
              settledQ (.out (max (min emitNow.val (U64.max - 1)) ready.host.now.val) head) after := by
  obtain ⟨o, settled, q', ds, es, post⟩ :=
    IpLayerExpire.ip_prepare_spec mem c e4 e6 g4 g6 before q now inv inv6 unfinished
  have run := post.prepare_eq
  have settledInv := post.inv
  have emptyNone := post.owed_nil_none
  have front := post.front
  rw [prepared, ok.injEq, Prod.mk.injEq] at run
  rcases run with ⟨rfl, rfl⟩
  cases owed : q'.owed with
  | nil =>
    have impossible := emptyNone owed
    cases impossible
  | cons head rest =>
    obtain ⟨chosen, same, span, _, hop, bytes, tos, _, fits⟩ := front head rest owed
    cases same
    refine ⟨head, rest, q', settledInv, owed, ?_, span, hop, bytes, tos, ?_⟩
    · simpa only [owed] using settledInv.owed
    · intro body room
      obtain ⟨ip, packet, after, emitted, packetLen, packetBytes, clock, _, _, _, remaining, step, afterInv⟩ :=
        IpLayerSend.emit_spec mem c e4 e6 g4 g6 ready q' emitNow (max (min emitNow.val (U64.max - 1)) ready.host.now.val)
          head rest body settledInv owed room fits
      exact ⟨ip, packet, emitted, packetLen, packetBytes, clock,
        by simpa only [remaining] using afterInv.owed, after, afterInv, remaining, step⟩

theorem ip_prepared_emit_leaf {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (e6 : List fictionet_layer_ip.Cidr6) (g4 : List U32) (g6 : List U128)
    (before ready : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : FictionetSpec.Ip.Host.Whole.State) (now emitNow : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (inv : IpLayerSend.IpInv mem c e4 e6 g4 g6 before q)
    (inv6 : IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      mem before now = ok (some hd, ready)) :
    ∃ (head : StackBoundary.Frame) (rest : List StackBoundary.Frame),
      IpLayerQueue.Owes mem ready.host.icmp (head :: rest) ∧
      hd.len.val = head.bytes.length ∧
      IpLayerWire.addrOf hd.requested.next_hop = head.nextHop ∧
      hd.requested.bytes.val = head.bytes.length ∧ hd.requested.tos.val = head.tos ∧
      ∀ body : Slice U8, body.length = head.bytes.length →
        ∃ ip packet,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
            mem ready emitNow body = ok (ip, packet) ∧
          packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
          ip.host.now.val = max (min emitNow.val (U64.max - 1)) ready.host.now.val ∧
          IpLayerQueue.Owes mem ip.host.icmp rest := by
  obtain ⟨head, rest, settledQ, _, _, owed, span, hop, bytes, tos, leaf⟩ :=
    ip_prepared_emit_leaf_with_inv mem c e4 e6 g4 g6 before ready q now emitNow hd inv inv6 unfinished prepared
  refine ⟨head, rest, owed, span, hop, bytes, tos, ?_⟩
  intro body room
  obtain ⟨ip, packet, emitted, packetLen, packetBytes, clock, remaining, _⟩ := leaf body room
  exact ⟨ip, packet, emitted, packetLen, packetBytes, clock, remaining⟩

/-- The current Link header supplies its actual suffix-preserving wrap writer. -/
theorem link_now_wrap_leaf_with_rel {c : _root_.Link.Calls.Config}
    (s : Stack) (plan : tx.IpOnlyPlan) (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    {l h} (related : LinkLayerTop.TopRel c s.link l h)
    (header : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link plan.request = ok (.Now hd))
    (linkSpan : plan.link_len = hd.len)
    (packetSpan : plan.total.val - plan.link_len.val = plan.request.bytes.val)
    (linkFits : plan.link_len.val ≤ plan.total.val) :
    ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
      ∃ link frame es,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (link, frame) ∧
        frame.length = plan.total.val ∧
        frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val ∧
        LinkLayerTop.TopRel c link (l ++ es)
          (h ++ [.above (.unit plan.request (prefixBytes.val.drop plan.link_len.val)),
            .down (.unit hd.requested (Machines.Calls.pad hd.least.val frame.val))]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l s.last_now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l s.last_now) ((_root_.Link.Calls.rfc c).clock l s.last_now) := by
  obtain ⟨o, chose, nowLaw, _, _⟩ :=
    LinkLayerTop.link_header_spec (LinkLayerNdBridge.topDeps c) plan.request related
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    LinkLayerState.Mem s.link plan.request = ok o at chose
  rw [header, ok.injEq] at chose
  subst o
  obtain ⟨_, _, wrapLaw, _⟩ := nowLaw hd rfl
  intro prefixBytes room
  obtain ⟨link, frame, es, wrapped, frameLen, suffix, _, postRel, stamped, onTime⟩ :=
    wrapLaw s.last_now prefixBytes (by rw [room, ← linkSpan]; exact linkFits)
      (by rw [room, ← linkSpan]; exact packetSpan)
  exact ⟨link, frame, es, wrapped, frameLen.trans room,
    by simpa only [linkSpan] using suffix,
    by simpa only [linkSpan] using postRel, stamped, onTime⟩

theorem link_now_wrap_leaf {c : _root_.Link.Calls.Config}
    (s : Stack) (plan : tx.IpOnlyPlan) (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    {l h} (related : LinkLayerTop.TopRel c s.link l h)
    (header : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link plan.request = ok (.Now hd))
    (linkSpan : plan.link_len = hd.len)
    (packetSpan : plan.total.val - plan.link_len.val = plan.request.bytes.val)
    (linkFits : plan.link_len.val ≤ plan.total.val) :
    ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
      ∃ link frame,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          LinkLayerState.Mem s.link s.last_now plan.request prefixBytes = ok (link, frame) ∧
        frame.length = plan.total.val ∧
        frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val := by
  intro prefixBytes room
  obtain ⟨link, frame, es, wrapped, frameLen, suffix, _⟩ :=
    link_now_wrap_leaf_with_rel s plan hd related header linkSpan packetSpan linkFits prefixBytes room
  exact ⟨link, frame, wrapped, frameLen, suffix⟩

/-- A real fresh IP plan and current Link resolution supply the positive callback. -/
theorem prepare_ip_emit_owned_rel {linkConfig : _root_.Link.Calls.Config}
    (s settled : Stack) (c : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (q : FictionetSpec.Ip.Host.Whole.State)
    (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device)
    {l h} (related : LinkLayerTop.TopRel linkConfig s.link l h)
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (inv6 : IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s.ip s.last_now = ok (some ipHeader, settled.ip))
    (resolved : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link ipHeader.requested = ok (.Now linkHeader))
    (sumFits : linkHeader.len.val + ipHeader.len.val ≤ Usize.max) :
    ∃ (plan : tx.IpOnlyPlan) (ready : Stack) (head : StackBoundary.Frame)
      (rest : List StackBoundary.Frame) (qReady : FictionetSpec.Ip.Host.Whole.State),
      tx.Stack.prepare_ip s = ok (some (.Emit plan), ready) ∧
      IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 ready.ip qReady ∧
      qReady.owed = head :: rest ∧
      IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 ready.ip.host.icmp (head :: rest) ∧
      plan.request = ipHeader.requested ∧
      IpLayerWire.addrOf plan.request.next_hop = head.nextHop ∧
      ∀ out : Slice U8, out.length = plan.frame_len.val →
        ∃ (next : Stack) (written packet : Slice U8)
          (qAfter : FictionetSpec.Ip.Host.Whole.State) (events : List _root_.Link.Calls.Ev),
          tx.Stack.emit_ip ready plan out = ok (next, written) ∧
          IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 next.ip.host.icmp rest ∧
          next.ip.host.now.val = max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val ∧
          written.length = plan.frame_len.val ∧
          IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
          IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 next.ip qAfter ∧ qAfter.owed = rest ∧
          FictionetSpec.Ip.Host.Whole.Step (IpLayerHost.hostOf c e4 e6 g4 g6) IpLayerHost.ipChoices
            qReady (.out (max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val) head) qAfter ∧
          packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
          LinkLayerTop.TopRel linkConfig next.link (l ++ events)
            (h ++ [.above (.unit plan.request packet.val), .down (.unit linkHeader.requested written.val)]) ∧
          (_root_.Link.Calls.rfc linkConfig).At ((_root_.Link.Calls.rfc linkConfig).clock l ready.last_now) events ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc linkConfig) l events
            ((_root_.Link.Calls.rfc linkConfig).clock l ready.last_now)
            ((_root_.Link.Calls.rfc linkConfig).clock l ready.last_now) := by
  obtain ⟨head, rest, qReady, readyInv, readyOwed, owed, ipSpan, hop, requestBytes, _, ipLeaf⟩ :=
    ip_prepared_emit_leaf_with_inv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip settled.ip q s.last_now s.last_now
      ipHeader inv inv6 unfinished prepared
  obtain ⟨plan, ready, planned, request, linkSpan, totalSpan, frameSpan, ipState, linkState, clock⟩ :=
    prepare_ip_ready_from_current_header s settled.ip ipHeader linkHeader prepared resolved sumFits
  refine ⟨plan, ready, head, rest, qReady, planned, ?_, readyOwed, ?_, request, ?_, ?_⟩
  · simpa only [ipState] using readyInv
  · simpa only [ipState] using owed
  · simpa only [request] using hop
  · intro out room
    have packetSpan : plan.total.val = plan.link_len.val + head.bytes.length := by
      rw [totalSpan, linkSpan, ipSpan]
    have frameFits : plan.total ≤ plan.frame_len := by
      change plan.total.val ≤ plan.frame_len.val
      rw [frameSpan]
      exact Nat.le_max_left _ _
    have currentHeader : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        LinkLayerState.Mem ready.link plan.request = ok (.Now linkHeader) := by
      simpa only [linkState, request] using resolved
    have currentRel : LinkLayerTop.TopRel linkConfig ready.link l h := by
      simpa only [linkState] using related
    have wrappedWithRel := link_now_wrap_leaf_with_rel ready plan linkHeader currentRel currentHeader linkSpan
      (by rw [request, requestBytes, packetSpan]; omega)
      (by rw [packetSpan]; omega)
    have wrapped : ∀ prefixBytes : Slice U8, prefixBytes.length = plan.total.val →
        ∃ link frame,
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
            LinkLayerState.Mem ready.link ready.last_now plan.request prefixBytes = ok (link, frame) ∧
          frame.length = plan.total.val ∧
          frame.val.drop plan.link_len.val = prefixBytes.val.drop plan.link_len.val := by
      intro prefixBytes room
      obtain ⟨link, frame, events, called, frameLen, suffix, _⟩ := wrappedWithRel prefixBytes room
      exact ⟨link, frame, called, frameLen, suffix⟩
    rw [← ipState, ← clock] at ipLeaf
    have emittedLeaf : ∀ body : Slice U8, body.length = head.bytes.length →
        ∃ ip packet,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
            IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 ready.ip ready.last_now body = ok (ip, packet) ∧
          packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
          ip.host.now.val = max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val ∧
          IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 ip.host.icmp rest := by
      intro body bodyRoom
      obtain ⟨ip, packet, called, packetLen, packetBytes, postClock, remaining, _⟩ := ipLeaf body bodyRoom
      exact ⟨ip, packet, called, packetLen, packetBytes, postClock, remaining⟩
    obtain ⟨next, written, body, packet, prefixBytes, frame, emitted, _, postClock, remaining,
      writtenLen, frameLen, writtenVal, packetLen, packetBytes, framePacket, writtenBytes,
      bodyRoom, ipEmit, linkWrap, prefixRoom⟩ :=
      emit_ip_ready_source_with_prefix ready plan head rest out packetSpan frameFits room emittedLeaf wrapped
    obtain ⟨ip', packet', leafEmit, _, _, _, _, qAfter, afterInv, afterOwed, ipStep⟩ := ipLeaf body bodyRoom
    have alignedIp : ip' = next.ip ∧ packet' = packet :=
      Prod.mk.inj (Result.ok_injective (leafEmit.symm.trans ipEmit))
    rw [alignedIp.1] at afterInv
    obtain ⟨link', frame', events, leafWrap, _, suffix, postRel, stamped, onTime⟩ :=
      wrappedWithRel prefixBytes prefixRoom
    have alignedLink : link' = next.link ∧ frame' = frame :=
      Prod.mk.inj (Result.ok_injective (leafWrap.symm.trans linkWrap))
    rw [alignedLink.1, alignedLink.2] at postRel
    rw [alignedLink.2] at suffix
    have prefixPacket : prefixBytes.val.drop plan.link_len.val = packet.val := suffix.symm.trans framePacket
    have physical : written.val = Machines.Calls.pad linkHeader.least.val frame.val := by
      rw [writtenVal, Machines.Calls.pad]
      have frameValLen : frame.val.length = plan.total.val := by simpa only [Slice.length] using frameLen
      rw [frameValLen, frameSpan]
      congr 2
      omega
    rw [prefixPacket, ← physical] at postRel
    exact ⟨next, written, packet, qAfter, events, emitted, remaining, postClock, writtenLen,
      writtenBytes, afterInv, afterOwed, ipStep, packetLen, packetBytes, postRel, stamped, onTime⟩

theorem prepare_ip_emit_owned_source {linkConfig : _root_.Link.Calls.Config}
    (s settled : Stack) (c : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (q : FictionetSpec.Ip.Host.Whole.State)
    (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device)
    {l h} (related : LinkLayerTop.TopRel linkConfig s.link l h)
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (inv6 : IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s.ip s.last_now = ok (some ipHeader, settled.ip))
    (resolved : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link ipHeader.requested = ok (.Now linkHeader))
    (sumFits : linkHeader.len.val + ipHeader.len.val ≤ Usize.max) :
    ∃ (plan : tx.IpOnlyPlan) (ready : Stack) (head : StackBoundary.Frame)
      (rest : List StackBoundary.Frame),
      tx.Stack.prepare_ip s = ok (some (.Emit plan), ready) ∧
      IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 ready.ip.host.icmp (head :: rest) ∧
      plan.request = ipHeader.requested ∧
      IpLayerWire.addrOf plan.request.next_hop = head.nextHop ∧
      ∀ out : Slice U8, out.length = plan.frame_len.val →
        ∃ (next : Stack) (written : Slice U8),
          tx.Stack.emit_ip ready plan out = ok (next, written) ∧
          IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 next.ip.host.icmp rest ∧
          next.ip.host.now.val = max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val ∧
          written.length = plan.frame_len.val ∧
          IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes := by
  obtain ⟨plan, ready, head, rest, qReady, planned, _, _, owed, request, hop, callback⟩ :=
    prepare_ip_emit_owned_rel s settled c e4 e6 g4 g6 q ipHeader linkHeader related inv inv6
      unfinished prepared resolved sumFits
  refine ⟨plan, ready, head, rest, planned, owed, request, hop, ?_⟩
  intro out room
  obtain ⟨next, written, packet, qAfter, events, emitted, remaining, clock, writtenLen, writtenBytes, _⟩ :=
    callback out room
  exact ⟨next, written, emitted, remaining, clock, writtenLen, writtenBytes⟩

/-- Without an actual IPv6 reconfiguration, the callback prefix retains
its initial IP context through quiet reentry and the real settled IP emit.
The native calls, header resolution and each callback's room are inputs. -/
theorem native_link_prefix_ip_emit_unchanged_sync (linkConfig : _root_.Link.Calls.Config) :
    ∃ burst : LinkLayerState.ArrayLink → Nat,
      ∀ (count : Nat) (states : Nat → Stack) (quietState synchronized settled : Stack)
        (c : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
        (e6 : List fictionet_layer_ip.Cidr6) (g4 : List U32) (g6 : List U128)
        (q : FictionetSpec.Ip.Host.Whole.State)
        (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
        (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device) {l h},
        LinkLayerTop.TopRel linkConfig (states 0).link l h →
        (states 0).link.owed_up_len = 0#usize → 0 < (states 0).ip.host.icmp.len.val →
        IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 (states 0).ip q →
        IpLayerV6.ReasmV6Inv (IpLayerHost.hostOf c e4 e6 g4 g6) q.reasm →
        (∀ e ∈ q.reasm, ¬ ∃ n z, FictionetSpec.Ip.Host.Finished e.2 n z) →
        (∀ k, k < count →
          max (states k).last_now.val (states k).link.now.val <
            min (states k).link.due.val (states k).link.arp_due.val ∧
          ∃ (selected : Stack) (plan : tx.LinkPlan) (out written : Slice U8),
            tx.Stack.prepare_link (states k) = ok (some plan, selected) ∧
            out.length = plan.frame_len.val ∧
            tx.Stack.emit_link selected plan out = ok (states (k + 1), written)) →
        max (states count).last_now.val (states count).link.now.val <
            min (states count).link.due.val (states count).link.arp_due.val →
        tx.Stack.prepare_link (states count) = ok (none, quietState) →
        Stack.sync6 quietState = ok (false, synchronized) →
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 synchronized.ip synchronized.last_now = ok (some ipHeader, settled.ip) →
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
          LinkLayerState.Mem synchronized.link ipHeader.requested = ok (.Now linkHeader) →
        linkHeader.len.val + ipHeader.len.val ≤ Usize.max →
        ∃ (events quietEvents : List _root_.Link.Calls.Ev), ∃ controls, ∃
          (plan : tx.IpOnlyPlan) (ready : Stack) (head : StackBoundary.Frame)
          (rest : List StackBoundary.Frame) (qReady : FictionetSpec.Ip.Host.Whole.State),
          controls.length = count ∧ count + burst (states count).link ≤ burst (states 0).link ∧
          synchronized.ip = (states 0).ip ∧
          tx.Stack.has_link_owed synchronized = ok false ∧ tx.Stack.needs_ip_drain synchronized = ok true ∧
          tx.Stack.prepare_ip synchronized = ok (some (.Emit plan), ready) ∧
          qReady.owed = head :: rest ∧
          ∀ out : Slice U8, out.length = plan.frame_len.val →
            ∃ (next : Stack) (written packet : Slice U8)
              (qAfter : FictionetSpec.Ip.Host.Whole.State) (emitEvents : List _root_.Link.Calls.Ev),
              tx.Stack.emit_ip ready plan out = ok (next, written) ∧
              IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 next.ip qAfter ∧ qAfter.owed = rest ∧
              FictionetSpec.Ip.Host.Whole.Step (IpLayerHost.hostOf c e4 e6 g4 g6) IpLayerHost.ipChoices
                qReady (.out (max (min ready.last_now.val (U64.max - 1)) ready.ip.host.now.val) head) qAfter ∧
              packet.length = head.bytes.length ∧ IpLayerWire.wire packet.val = head.bytes ∧
              written.length = plan.frame_len.val ∧
              IpLayerWire.wire ((written.val.drop plan.link_len.val).take head.bytes.length) = head.bytes ∧
              LinkLayerTop.TopRel linkConfig next.link (l ++ (events ++ quietEvents ++ emitEvents))
                (h ++ (controls ++ [.above (.unit plan.request packet.val),
                  .down (.unit linkHeader.requested written.val)])) ∧
              (_root_.Link.Calls.rfc linkConfig).At
                ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now)
                (events ++ quietEvents ++ emitEvents) ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc linkConfig) l
                (events ++ quietEvents ++ emitEvents)
                ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now)
                ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now) := by
  obtain ⟨burst, prefixFacts⟩ := native_link_callback_prefix linkConfig
  refine ⟨burst, ?_⟩
  intro count states quietState synchronized settled c e4 e6 g4 g6 q ipHeader linkHeader l h
    initial empty owed inv inv6 unfinished visits terminalEarly quiet synced ipPrepared resolved sumFits
  obtain ⟨events, controls, related, length, budget, sameIp, sameClock, noUp, stamped, onTime⟩ :=
    prefixFacts count states initial empty visits
  obtain ⟨quietEvents, quietRelated, quietAt, quietOn⟩ :=
    native_link_quiet_rel related terminalEarly noUp quiet
  have keptRelated := related
  obtain ⟨linkState, _, _, linkInv, _, _⟩ := keptRelated
  obtain ⟨_, quietIp, quietClock⟩ :=
    native_link_quiet_source (states count) quietState linkState linkInv terminalEarly noUp quiet
  have syncState : synchronized = quietState :=
    (sync6_queue_clock quietState synchronized false inv.memLaws synced).2.1 rfl
  have synchronizedIp : synchronized.ip = (states 0).ip := by rw [syncState, quietIp, sameIp]
  have synchronizedClock : synchronized.last_now = (states 0).last_now := by
    rw [syncState, quietClock, sameClock]
  have synchronizedInv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 synchronized.ip q := by
    rw [synchronizedIp]
    exact inv
  have synchronizedRel : LinkLayerTop.TopRel linkConfig synchronized.link
      (l ++ (events ++ quietEvents)) (h ++ controls) := by
    rw [syncState]
    simpa only [List.append_assoc] using quietRelated
  have stillOwed : 0 < (states count).ip.host.icmp.len.val := by rw [sameIp]; exact owed
  obtain ⟨_, _, noLink, needed, _⟩ := quiet_link_sync6_ip_reentry_guards
    (states count) quietState synchronized linkState false inv.memLaws linkInv terminalEarly noUp
      stillOwed quiet synced (fun h => Bool.noConfusion h)
  have quietTick : (_root_.Link.Calls.rfc linkConfig).clock (l ++ events) (states count).last_now =
      (_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now := by
    rw [sameClock]
    exact Machines.Calls.clock_append_at stamped
  rw [quietTick] at quietAt quietOn
  have initialAt : (_root_.Link.Calls.rfc linkConfig).At
      ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now) (events ++ quietEvents) := by
    intro e member
    rcases List.mem_append.mp member with old | added
    · exact stamped e old
    · exact quietAt e added
  have initialOn : Machines.Calls.OnTime (_root_.Link.Calls.rfc linkConfig) l (events ++ quietEvents)
      ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now)
      ((_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now) := by
    intro recoverable
    simpa only [List.append_assoc] using quietOn (onTime recoverable)
  obtain ⟨plan, ready, head, rest, qReady, planned, _, readyOwed, _, _, _, callback⟩ :=
    prepare_ip_emit_owned_rel synchronized settled c e4 e6 g4 g6 q ipHeader linkHeader
      synchronizedRel synchronizedInv inv6 unfinished ipPrepared resolved sumFits
  obtain ⟨plan', ready', planned', _, _, _, _, _, _, readyClock'⟩ :=
    prepare_ip_ready_from_current_header synchronized settled.ip ipHeader linkHeader ipPrepared resolved sumFits
  have same : some (tx.IpStep.Emit plan') = some (tx.IpStep.Emit plan) ∧ ready' = ready :=
    Prod.mk.inj (Result.ok_injective (planned'.symm.trans planned))
  have readyClock : ready.last_now = (states 0).last_now := by
    rw [← same.2, readyClock', synchronizedClock]
  refine ⟨events, quietEvents, controls, plan, ready, head, rest, qReady, length, budget,
    synchronizedIp, noLink, needed, planned, readyOwed, ?_⟩
  intro out room
  obtain ⟨next, written, packet, qAfter, emitEvents, emitted, _, _, writtenLen, writtenBytes,
    afterInv, afterOwed, ipStep, packetLen, packetBytes, postRel, emittedAt, emittedOn⟩ := callback out room
  have emitTick : (_root_.Link.Calls.rfc linkConfig).clock (l ++ (events ++ quietEvents)) ready.last_now =
      (_root_.Link.Calls.rfc linkConfig).clock l (states 0).last_now := by
    rw [readyClock]
    exact Machines.Calls.clock_append_at initialAt
  rw [emitTick] at emittedAt emittedOn
  refine ⟨next, written, packet, qAfter, emitEvents, emitted, afterInv, afterOwed, ipStep,
    packetLen, packetBytes, writtenLen, writtenBytes, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using postRel
  · intro e member
    rcases List.mem_append.mp member with old | added
    · exact initialAt e old
    · exact emittedAt e added
  · intro recoverable
    simpa only [List.append_assoc] using emittedOn (initialOn recoverable)

end StackDifftest
