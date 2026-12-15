import StackProofs.Top.Glue.PollEntryPrefix
import StackProofs.Top.Glue.PollClosingSweep
import StackProofs.Top.Glue.PollHistoryAssembly

/-! Apply the entry and closing proofs to the returned public poll. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls
open StackDriven.Prepare (networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The real entry and closing routines supply the prefix and suffix of
the ordered poll history. Configuration and internal maintenance receipts
are supplied by the corresponding layer proofs. -/
theorem public_poll_history_of_live_receipts
    {Q A : Type} {api : Api Layers Q A} {rfc : Layers → Prop} {initial joined : Layers}
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (entry : PrefixConfigBridge tcp udp api initial live)
    (inv : Input → Point → Prop)
    (entered : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      inv input ⟨input.state, control', joined'⟩)
    (egress : ∀ input tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressQueueChoice tcp input.state input.udpEmpty tcpIdle →
      EgressHistorySpec driver input.now tcp udp input.isIp input.udpEmpty tcpIdle api initial (inv input))
    (related : Related start.ifaceState start.sockets control joined)
    (prior : PollReach tcp udp api initial joined)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : facade.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (startLive : live start.ifaceState start.sockets control joined)
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    (closingRelated : ∀ (input : Input) (point : Point), inv input point →
      RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (networkIdle : ∀ (input : Input) (point : Point), inv input point →
      point.concrete.sockets.tcp.touched = true → point.concrete.sockets.tcp.pending = true →
      point.concrete.sockets.tcp.host.reports_owed = true →
      (networkTakes R MB).pull point.joined.lower point.concrete.sockets.tcp.now =
        ok (.Nothing, point.joined.lower))
    (udpNoop : ∀ (input : Input) (point : Point), inv input point →
      point.concrete.sockets.tcp.touched = true → point.concrete.sockets.tcp.pending = true →
      point.concrete.sockets.tcp.host.reports_owed = true →
      ∃ report, (StackDriven.udpTakes Udp).pull point.joined.upper.second point.concrete.sockets.tcp.now =
        ok (report, point.joined.upper.second))
    (settleCall : ∀ (j : Layers) (i : Usize) (nextHost : fictionet_layer_tcp.Tcp TM B G C O),
      PollReach tcp udp api initial j →
      fictionet_layer_tcp.Tcp.settle Tcp j.upper.first i = ok (true, nextHost) →
      PollReach tcp udp api j { j with upper := { j.upper with first := nextHost } })
    (headline : ∀ final, PollReach tcp udp api initial final → rfc final)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ input rx tx controlOut final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      PollReach tcp udp api initial final ∧
      RelatedByRows rowOps out.ifaceState out.sockets controlOut final ∧ rfc final := by
  refine public_poll_history_and_rfc inv headline returned ?_ egress ?_
  · intro input run
    obtain ⟨_, controlOut, joinedOut, _, _, reached, ready⟩ :=
      poll_before_egress_prefix driver tcp udp live entry prior related lastNowLeMax
        clockMicros linkDue quiet startLive run
    exact ⟨⟨input.state, controlOut, joinedOut⟩, rfl, reached, entered ready⟩
  · intro input point swept _ invariant reach sweep ifaceEq _
    obtain ⟨final, _, reached, afterRelated, _⟩ :=
      finish_egress_poll_reaches rowsLaw reach (closingRelated input point invariant) sweep ifaceEq
        (networkIdle input point invariant) (udpNoop input point invariant) settleCall
    exact ⟨point.control, final, reached, afterRelated⟩

#print axioms public_poll_history_of_live_receipts

end StackGlue.Poll
