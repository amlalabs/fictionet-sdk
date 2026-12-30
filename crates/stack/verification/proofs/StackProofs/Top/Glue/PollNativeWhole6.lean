import IpLayer.Top.Form.NamesProtocol
import IpLayer.Top.Routed.Echo6
import IpLayer.Top.Routed.Icmp6
import IpLayer.Top.Routed.Transport6
import IpLayer.Top.Routed.Wrong6
import StackProofs.Top.Glue.PollNativeArrived6
import StackProofs.Top.Glue.PollNativeTells

/-! # Any IPv6 packet that is not a fragment arrives

IP has a theorem on each kind of packet. Here is what the stack reads of them all: the call takes the packet in
(`Took6`), or leaves it unanswered since the ring of owed messages is full (`Unanswered6`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerId4 IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ : Config} {hosted : Hosted} {s s' : StackDriven.IpState im} {st st0 st' : IpEvolvedState}
  {now : U64} {p : Slice U8} {group : Bool} {ev : Whole.Ev}
  {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}

/-- With no route the host takes in no address. -/
theorem takenFor6_free (free : st.tried6 = []) (at_ : U64) {p : List UInt8} : st.takenFor6 c₀ at_ p = {} := by
  have takes : ∀ d, st.takes6 at_ d = false := fun d => by simp [IpEvolvedState.takes6, free, selectRoute6_nil]
  simp [IpEvolvedState.takenFor6, takes]

/-- What a layer above may refuse is a record IP gives: a datagram the host accepts at `now`, or an error. -/
def Handed6 (c₀ : Config) (host : HostConfig) (st : IpEvolvedState) (now : U64) (above : RfcFormIpReading.IpLayerUp) :
    Prop :=
  (∃ record, above = .Upward record) ∧ ∀ protocol d, above = .Upward (.Transport protocol d) →
    ∃ position, Accepted6 (hostConfigTaking host (st.takenFor6 c₀ now (wire d.packet.val))) (wire d.packet.val)
      protocol.val position ∧ protocol.val ≠ 58

/-- Its header names its protocol. -/
theorem Handed6.named {host : HostConfig} {above : RfcFormIpReading.IpLayerUp} (handed : Handed6 c₀ host st now above)
    (ipsec : host.upper6 51 = false := by rfl) : UpNamed above := by
  obtain ⟨⟨record, rfl⟩, datagram⟩ := handed
  cases record with
  | Error => trivial
  | Transport protocol d =>
    obtain ⟨_, accepted, -⟩ := datagram protocol d rfl
    exact .inr ⟨hostConfigTaking host _, _, ipsec, accepted⟩

/-- So it is in a state that takes in the same addresses. -/
theorem Handed6.of_same {host : HostConfig} {above : RfcFormIpReading.IpLayerUp} (handed : Handed6 c₀ host st now above)
    (same : ∀ p, st'.takenFor6 c₀ now p = st.takenFor6 c₀ now p) : Handed6 c₀ host st' now above :=
  ⟨handed.1, fun protocol d is_ => by rw [same]; exact handed.2 protocol d is_⟩

/-- The packet asks the host for a message: it is an Echo Request to it, or has an error that ends its processing. -/
def Asks6 (host : HostConfig) (p : List UInt8) : Prop :=
  (Addressed6 host p ∧ EchoRequest6 host p) ∨ ∃ e, Stops6 host p e

/-- So it is a control message. -/
theorem Asks6.control {host : HostConfig} {p : List UInt8} (asks : Asks6 host p) (group : Bool) :
    Whole.controlOnly host [] (.input (.ipv6 p group)) := by
  rcases asks with ⟨addressed, position, walk, whole, -⟩ | ⟨e, error, -⟩
  exacts [.inl ⟨position, whole, addressed, walk⟩, .inr ⟨e, error⟩]

/-- The call takes the packet `p` in by the steps `es`, after the calls `h`, and answers `a`: it is done, or hands up
what the steps show. The clock is that of the call; on a host with no IPv6 route it may stay, and then nothing
changes. -/
structure Took6 (c₀ : Config) (hosted : Hosted) (now : U64) (s : StackDriven.IpState im) (st : IpEvolvedState)
    (h : List IpEv) (p : Slice U8) (group : Bool)
    (a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState im) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop where
  run : ReasonedRun c₀ st (hostIds s.host) es st' (hostIds s'.host)
  events : ∀ e ∈ es, Arrived6 now e
  tells : Tells c₀ h (.below (.Packet (.Ipv6 p group)) :: answer a) es
  untold : ∀ e ∈ es, ipNativeRoutedAbove c₀ e = []
  timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some now.val
  left : RoutedAt (ipMem im) c₀ hosted s' st'
  same : st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six
  redirect : redirOf s'.host = redirOf s.host
  gives : a = .Done ∨ ∃ above, a = .Up above ∧
    Handed6 c₀ hosted.host st now above
  clock : (hosted.routes6 = [] ∧ s'.host.now = s.host.now ∧ st' = st ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨
    s'.host.now = now

/-- One event of the rules takes the packet in, and shows what goes up. -/
theorem _root_.IpLayerTop.Answered6.took {router : Option U128} {taken : TakenAddress}
    (answered : Answered6 (ipMem im) c₀ hosted now s st ev taken router st0 s' st') (h : List IpEv)
    (takes : (∃ out, ev = .recv6 (wire p.val) group out) ∨
      (∃ out act owe, ev = .icmp6 now.val (wire p.val) group out act owe) ∨
      ∃ e owe, ev = .reject6 now.val (wire p.val) group e owe)
    (told : (a = .Done ∧ ipNativeRoutedUp c₀ (.evolved (.normal ev)) = []) ∨ ∃ above up, a = .Up above ∧
      ReadUp6 above up ∧ ipNativeRoutedUp c₀ (.evolved (.normal ev)) = [up] ∧
      Handed6 c₀ hosted.host st now above) :
    ∃ es, Took6 c₀ hosted now s st h p group a s' es st' := by
  obtain ⟨before, first, quiet, clock⟩ := answered.first
  obtain ⟨ordinary, packet, silent, sends, stamped⟩ : (¬ ev.Reconfig ∧ ¬ sendsOrRoutes ev) ∧
      ipNativeRoutedBelow c₀ (.evolved (.normal ev)) = [.input (.ipv6 (wire p.val) group)] ∧
      ipNativeRoutedAbove c₀ (.evolved (.normal ev)) = [] ∧ ipNativeRoutedDown c₀ (.evolved (.normal ev)) = [] ∧
      (ipNativeRoutedTime c₀ (.evolved (.normal ev)) = none ∨
        ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some now.val) := by
    rcases takes with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨⟨id, id⟩, rfl, rfl, rfl, .inl rfl⟩
    · exact ⟨⟨id, id⟩, rfl, rfl, rfl, .inr rfl⟩
    · exact ⟨⟨id, id⟩, rfl, rfl, rfl, .inr rfl⟩
  obtain ⟨below, above, up, down, time⟩ := routedEv_shows (c₀ := c₀) ev now taken router
  have shown : Shows6 c₀ now.val before [] := shows_all fun e member => (quiet e member).shows
  refine ⟨before ++ [routedEv ev now taken router], {
    run := first.snoc answered.step (routedEv_ids answered.step.1 (by
      rcases takes with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | exact .inl rfl | exact .inr trivial))
    events := fun e member => (List.mem_append.mp member).imp (quiet e) fun last =>
      ⟨ev, taken, router, ordinary, List.mem_singleton.mp last⟩
    tells := ⟨?_, ?_, ?_, ?_⟩
    untold := fun e member => (List.mem_append.mp member).elim (shown.above e) fun last => by
      rw [List.mem_singleton.mp last, above, silent]
    timed := fun e member => (List.mem_append.mp member).elim (shown.timed e) fun last => by
      rw [List.mem_singleton.mp last, time]; exact stamped
    left := answered.left
    same := ⟨answered.same.1, answered.same.2.1, answered.same.2.2.1⟩
    redirect := answered.redirect
    gives := told.imp And.left fun ⟨above, _, up, _, _, handed⟩ => ⟨above, up, handed⟩
    clock := clock.imp_left fun ⟨routes, same, none_, still, untimed⟩ =>
      ⟨routes, same, still, by simpa [none_] using untimed⟩ }⟩
  · rw [List.flatMap_append, shown.below, List.flatMap_singleton, below, packet]
    rcases told with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
      simp [answer, tookBelow, RfcFormIpReading.ipReading, RfcFormIpReading.ipWire, wire]
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr shown.above, List.flatMap_singleton, above, silent]
    rcases told with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr shown.up, List.flatMap_singleton, up]
    rcases told with ⟨rfl, none_⟩ | ⟨above, given, rfl, reads, gives, -⟩
    · rw [none_]; exact .nil
    · rw [gives]; exact .cons (readUp6_to_reading above given reads) .nil
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr shown.down, List.flatMap_singleton, down, sends]
    rcases told with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact .nil

/-- **Any IPv6 packet that is not a fragment arrives**, after any calls `h`. -/
theorem _root_.IpLayerTop.RoutedAt.arrive_whole6 (at_ : RoutedAt (ipMem im) c₀ hosted s st)
    (forward : s.host.now.val ≤ callTime now) (p : Slice U8) (group : Bool) (h : List IpEv)
    {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok decoded) (whole : ∀ header offset, decoded = .Ok header → header.tail ≠ .Fragment offset) :
    ∃ a s', (ipTakes im).arrive s now (.Packet (.Ipv6 p group)) = ok (a, s') ∧
      ((∃ es st', Took6 c₀ hosted (callNow now) s st h p group a s' es st') ∨
        a = .Done ∧ ∃ st', Unanswered6 (ipMem im) c₀ hosted (callNow now) s st s' st'
          (Asks6 (hostConfigTaking hosted.host (st.takenFor6 c₀ (callNow now) (wire p.val))) (wire p.val))) := by
  replace forward : s.host.now.val ≤ (callNow now).val := (callNow_val now).symm ▸ forward
  by_cases ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_
  · obtain ⟨s', actual, ⟨_, _, _, answered, kind⟩ | ⟨_, waits⟩⟩ := arrive_wrong6 at_ now forward p group decode ipsec
    · refine ⟨.Done, s', actual, .inl ((answered.took h ?_ (.inl ⟨rfl, ?_⟩)).imp fun _ took => ⟨_, took⟩)⟩ <;>
        rcases kind with rfl | ⟨_, _, _, rfl⟩
      exacts [.inl ⟨_, rfl⟩, .inr (.inr ⟨_, _, rfl⟩), rfl, rfl]
    · exact ⟨.Done, s', actual, .inr ⟨rfl, _, { waits with asks := .inr (by rw [← at_.host]; exact waits.asks) }⟩⟩
  obtain ⟨header, rfl, plain⟩ : ∃ header, decoded = .Ok header ∧ ∀ protocol at_, header.tail ≠ .Ipsec protocol at_ := by
    simpa using ipsec
  by_cases control : ∃ offset, header.tail = .Upper 58#u8 offset
  swap
  · obtain ⟨a, s', _, _, actual, answered, told⟩ := arrive_transport6 at_ now forward p group decode (by
      cases tail : header.tail with
      | Fragment => exact absurd tail (whole header _ rfl)
      | Ipsec => exact absurd tail (plain _ _)
      | NoNext => exact .inl ⟨_, rfl⟩
      | Upper => exact .inr ⟨_, _, rfl, fun is_ => control ⟨_, is_ ▸ tail⟩⟩)
    refine ⟨a, s', actual, .inl ((answered.took h (.inl ⟨_, rfl⟩) ?_).imp fun _ took => ⟨_, took⟩)⟩
    rcases told with ⟨rfl, rfl⟩ | ⟨protocol, d, record, rfl, rfl, other, reads, there, position, accepted⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨_, _, rfl, reads, rfl, ⟨⟨_, rfl⟩, fun _ _ same => by
        cases same
        rw [takenFor6_same rfl rfl rfl rfl there]
        exact ⟨_, accepted, fun is_ => other (UScalar.eq_of_val_eq is_)⟩⟩⟩
  obtain ⟨offset, tail⟩ := control
  by_cases request : byteAt (wire p.val) offset.val = 128
  · obtain ⟨s', actual, ⟨_, _, _, _, answered, kind⟩ | ⟨_, waits⟩⟩ :=
      arrive_echo6 at_ now forward p group decode tail request
    · refine ⟨.Done, s', actual, .inl ((answered.took h ?_ (.inl ⟨rfl, ?_⟩)).imp fun _ took => ⟨_, took⟩)⟩ <;>
        rcases kind with rfl | ⟨_, _, rfl⟩
      exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, _, _, rfl⟩), rfl, rfl]
    · exact ⟨.Done, s', actual, .inr ⟨rfl, _, { waits with asks := .inl (by rw [← at_.host]; exact waits.asks) }⟩⟩
  obtain ⟨a, s', _, _, _, _, actual, answered, -, told⟩ := arrive_icmp6 at_ now forward p group decode tail request
  refine ⟨a, s', actual, .inl ((answered.took h ?_ ?_).imp fun _ took => ⟨_, took⟩)⟩ <;>
    rcases told with ⟨rfl, rfl | ⟨_, rfl⟩⟩ | ⟨protocol, e, out, act, rfl, reads, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, _, _, rfl⟩)
  · exact .inr (.inl ⟨_, _, _, rfl⟩)
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · refine .inr ⟨_, _, rfl, reads, ?_, ⟨⟨_, rfl⟩, nofun⟩⟩
    cases out with
    | error => rfl
    | none | transport => exact reads.elim

end StackGlue.Poll
