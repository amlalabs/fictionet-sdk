import StackProofs.Top.Glue.PollUdpRetryOperations
import StackProofs.Top.Glue.PollUdpFullOperations
import StackProofs.Top.Glue.PollTcpFallbackPrep
import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import IpLayer.Top.Pads
import LinkLayer.Effect.Discovery.Resolving

/-! # The native calls of a `udp_step` that sent nothing

`udp_step_no_send_of_run` inverts every successful `InterfaceOf.udp_step` whose
result is not `.Sent`, on bare IP and on Ethernet. `UdpNoSendCalls` lists the UDP
calls it made, in order. `UdpRetryOps` and `UdpFullOps` hold the IP, Link and
device side. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

abbrev udpWaitingV6 (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem

/-- The UDP calls of a step at `now` from `u` to `u'` that sent nothing, for each
result of the step. -/
inductive UdpNoSendCalls (mem : memory.Memory UM U P Rows Addr) (isIp : Bool) (now : U64)
    (u u' : UdpState) : iface.Went → Prop
  /-- `prepare` had nothing to send. -/
  | quiet (prepare : udpPrepare mem u now = ok (none, u')) : UdpNoSendCalls mem isIp now u u' .Nothing
  /-- The device had no room. -/
  | full {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (prepare : udpPrepare mem u now = ok (some header, u')) : UdpNoSendCalls mem isIp now u u' .Full
  /-- IP, or Link without an IPv6 lookup to wait for, answered "later". -/
  | deferred {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {ready : UdpState}
      (prepare : udpPrepare mem u now = ok (some header, ready))
      (deferred : udpDeferred mem ready now = ok u') : UdpNoSendCalls mem isIp now u u' .Retry
  /-- Link has to resolve the IPv6 next hop. `hop` names its lookup. -/
  | waits {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {ready marked : UdpState} {hop : U128}
      (ethernet : isIp = false) (ipv6 : ∃ address, header.requested.destination = .V6 address)
      (prepare : udpPrepare mem u now = ok (some header, ready))
      (waiting : udpWaitingV6 mem ready hop = ok marked)
      (deferred : udpDeferred mem marked now = ok u') : UdpNoSendCalls mem isIp now u u' .Retry
  /-- IP or Link can never send it, for the reason `why`. -/
  | refused {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {ready : UdpState}
      {why : fictionet_interface_datagrams.SendRefusal}
      (prepare : udpPrepare mem u now = ok (some header, ready))
      (unsent : udpUnsent mem ready now why = ok u') : UdpNoSendCalls mem isIp now u u' .Retry

/-- The IP, Link and device side of a step that sent nothing. -/
def UdpNoSendLower (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (isIp : Bool) (s s' : iface.InterfaceOf R MB)
    (ts : time.Instant) (dev dev' : D) (set set' : Sockets) : iface.Went → Prop
  | .Nothing => s' = s ∧ dev' = dev
  | .Retry => UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | .Full => UdpFullOps driver tcp udp isIp s s' ts dev dev' set set'
  | .Sent => False

/-- A ready IPv4 header names an IPv4 next hop. -/
theorem ip_ready_v4_next_hop {ip next : StackDriven.IpState R MB}
    {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {header : layer.Header (fictionet_interface_packets.Frame U32)} {destination : Std.Array U8 4#usize}
    (family : request.destination = .V4 destination)
    (ready : (StackDriven.Prepare.ipLayer R MB).header ip request = ok (.Now header, next)) :
    ∃ octets, header.requested.next_hop = .V4 octets :=
  IpLayerPads.ipv4_header_hop (StackEffect.Tx.ipMem R MB) ip next request header family ready

theorem udp_step_no_send_of_run {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went} (noSend : went ≠ .Sent)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set = ok (went, s', dev', set')) :
    UdpNoSendCalls udp.fictionet_layer_udpmemoryMemoryInst isIp s.stack.last_now
      set.udp.udp set'.udp.udp went ∧
    set' = { set with udp := { set.udp with udp := set'.udp.udp } } ∧
    UdpNoSendLower driver tcp udp isIp s s' ts dev dev' set set' went := by
  cases went with
  | Sent => exact (noSend rfl).elim
  | Nothing =>
    obtain ⟨rfl, rfl, idle, prepare, rfl⟩ := udp_step_nothing_inv step
    exact ⟨.quiet prepare, rfl, rfl, rfl⟩
  | Full =>
    have ops := udp_step_full_operations isIp driver tcp udp step
    refine ⟨?_, ?_, ops⟩
    · cases ops with
      | bareIp _ _ _ _ prepared _ _ _ taken _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sockets =>
        subst sockets; exact .full taken
      | ethernet _ _ _ _ _ _ _ prepared _ _ _ _ _ taken _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sockets =>
        subst sockets; exact .full taken
    · cases ops with
      | bareIp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sockets => subst sockets; rfl
      | ethernet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sockets => subst sockets; rfl
  | Retry =>
    have ops := udp_step_retry_operations isIp driver tcp udp step
    refine ⟨?_, ?_, ops⟩
    · cases ops with
      | ipWait _ _ _ _ taken _ _ deferred _ _ _ _ sockets => subst sockets; exact .deferred taken deferred
      | ipRefused _ _ _ _ taken _ unsent _ _ _ _ sockets => subst sockets; exact .refused taken unsent
      | bareDisabled _ _ _ _ _ taken _ _ _ _ _ unsent _ _ _ _ sockets =>
        subst sockets; exact .refused taken unsent
      | ethLinkRefused _ _ _ _ _ _ _ taken _ _ _ _ _ unsent _ _ _ _ sockets =>
        subst sockets; exact .refused taken unsent
      | ethLinkWait ethernet unit _ _ _ hdr linkWaiting token taken ipHeader _ _ _ _ resolving wait
          deferred _ _ _ _ sockets =>
        subst sockets
        cases token with
        | none => obtain rfl := Library.ok_inj wait; exact .deferred taken deferred
        | some hop =>
          refine .waits ethernet ?_ taken wait deferred
          obtain ⟨answer, read, found⟩ := LinkEffect.resolving_v6_read linkWaiting hdr.requested
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (read.symm.trans resolving))
          obtain ⟨_, _, _, next, _⟩ := found hop rfl
          cases family : unit.requested.destination with
          | V6 address => exact ⟨address, rfl⟩
          | V4 _ =>
            obtain ⟨_, v4⟩ := ip_ready_v4_next_hop family ipHeader
            rw [next] at v4; cases v4
      | ethLookupPutOff ethernet unit _ _ _ hdr token taken ipHeader _ _ _ resolving wait
          deferred _ _ _ _ _ sockets =>
        subst sockets
        cases token with
        | none => obtain rfl := Library.ok_inj wait; exact .deferred taken deferred
        | some hop =>
          refine .waits ethernet ?_ taken wait deferred
          obtain ⟨answer, read, found⟩ := LinkEffect.resolving_v6_read s.stack.link hdr.requested
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (read.symm.trans resolving))
          obtain ⟨_, _, _, next, _⟩ := found hop rfl
          cases family : unit.requested.destination with
          | V6 address => exact ⟨address, rfl⟩
          | V4 _ =>
            obtain ⟨_, v4⟩ := ip_ready_v4_next_hop family ipHeader
            rw [next] at v4; cases v4
    · cases ops with
      | ipWait _ _ _ _ _ _ _ _ _ _ _ _ sockets | ipRefused _ _ _ _ _ _ _ _ _ _ _ sockets
      | bareDisabled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sockets
      | ethLinkRefused _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sockets
      | ethLinkWait _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sockets
      | ethLookupPutOff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sockets => subst sockets; rfl

end StackGlue.Poll
