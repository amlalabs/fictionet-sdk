import StackProofs.Top.Glue.PollUdpPublicResolvingWholePollTrace
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeOrigin

/-! # What one public poll did to the histories, the device and the waiting wildcards -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr E : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Trace" => PublicResolvingPollTrace R MB D TM UM TE UE B G C O U P Rows Addr E
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {tcp : sockets.TcpMemory TM TE B G C O} {driver : device.Device D}
variable {linkBase : StackDriven.LinkState} {mtu : U32}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : StartSix} {ctor : Whole.State → Prop} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {Round : EgressRoundKind R MB D TM UM TE UE B G C O U P Rows Addr}
variable {Pull : EgressPullKind R MB D TM UM TE UE B G C O U P Rows Addr}
variable {start finish : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
variable {timestamp : time.Instant} {answer : iface.PollResult} {history : ColdWildcardResolvingHistory}
variable {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
variable {t : PublicResolvingPollTrace R MB D TM UM TE UE B G C O U P Rows Addr E}

/-- The logs at the end are the old ones, then what the calls before egress added,
then what each egress call added. -/
theorem PublicResolvingWholePoll.logs
    (whole : PublicResolvingWholePoll driver tcp udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n Round Pull start
      timestamp answer finish history ll lh il ih t) :
    t.last.base.events = history.base.events.append (t.added.append (coldWildcardResolvingAdded t.calls)) ∧
      t.last.log = history.log ++ (t.lookupAdded ++ t.calls.flatMap (·.lookupAdded)) := by
  have later := whole.sent.calls.logs
  constructor
  · rw [later.1, whole.entered.follows.events, ColdWildcardEgressEvents.append_assoc]
  · rw [later.2, whole.entered.follows.log, List.append_assoc]

/-- The device over the whole poll: the frames taken, then the frames sent. The
Link history names the same frames in the same order, except that a bare IP
frame is sent without Link. -/
theorem PublicResolvingWholePoll.device
    (whole : PublicResolvingWholePoll driver tcp udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n Round Pull start
      timestamp answer finish history ll lh il ih t) :
    RxDeviceTrace driver t.input.now start.dev t.received t.input.state.dev ∧
      LinkDeviceTransmitTrace driver t.input.now t.input.state.dev finish.dev t.sentLinkEvents t.sent ∧
      linkDeviceFrames (t.linkEvents ++ t.sentLinkEvents) =
        t.received.map (fun frame => .received frame.val) ++ t.sent.filterMap DeviceTransmitFrame.linkFrame := by
  exact ⟨whole.entered.device, whole.sent.device,
    linkDeviceFrames_receive_then_transmit whole.entered.linkFrames whole.sent.device⟩

/-- A wildcard that waited for a token when the poll began waits for it at the end
and after every egress call, or one thing ended the wait: Link gave the lookup up
before egress, its row reported a `DoesNotFit` before egress, or one named egress call,
with every call before it keeping the wait. -/
theorem PublicResolvingWholePoll.waits_to
    (whole : PublicResolvingWholePoll driver tcp udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n Round Pull start
      timestamp answer finish history ll lh il ih t)
    {occ : ColdWildcardOccurrence} {hop : U64} (waits : history.WaitsFor occ hop) :
    (t.entry.WaitsFor occ hop ∧ t.last.WaitsFor occ hop ∧ ∀ seen ∈ t.calls, seen.final.WaitsFor occ hop) ∨
      .failed occ hop ∈ t.lookupAdded ∨
      (∃ destination, .udp (.Unsent occ.slot .DoesNotFit destination) ∈ t.entryReports) ∨
      (t.entry.WaitsFor occ hop ∧ ∃ earlier seen later, t.calls = earlier ++ seen :: later ∧
        seen.place ≠ .ended ∧ (∀ changed, seen.place ≠ .drain changed) ∧
        (∀ r ∈ earlier, r.final.WaitsFor occ hop) ∧ seen.history.WaitsFor occ hop ∧ ¬ seen.final.WaitsFor occ hop) := by
  rcases whole.entered.follows.waits waits with entry | failed | unfit
  · rcases whole.sent.calls.token_to entry with ⟨last, every⟩ | ended
    · exact .inl ⟨entry, last, every⟩
    · exact .inr (.inr (.inr ⟨entry, ended⟩))
  · exact .inr (.inl failed)
  · exact .inr (.inr (.inl unfit))

/-- A wildcard that waits for a token when the poll returns has that token in its
native row. It waited for it when the poll began and all the way through, or one
named egress call started the wait and every later call kept it. -/
theorem PublicResolvingWholePoll.waits_from
    (whole : PublicResolvingWholePoll driver tcp udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n Round Pull start
      timestamp answer finish history ll lh il ih t)
    (initial : history.At udp c₀ facts₀ n start.sockets)
    {occ : ColdWildcardOccurrence} {hop : U64} (waits : t.last.WaitsFor occ hop) :
    (∃ sock, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      finish.sockets.udp.udp.rows occ.slot = ok (some sock) ∧ sock.wait_v6 = .Resolving hop) ∧
    ((history.WaitsFor occ hop ∧ t.entry.WaitsFor occ hop ∧ ∀ seen ∈ t.calls, seen.final.WaitsFor occ hop) ∨
      ∃ earlier seen later, t.calls = earlier ++ seen :: later ∧ seen.place ≠ .ended ∧
        (∀ changed, seen.place ≠ .drain changed) ∧
        ¬ seen.history.WaitsFor occ hop ∧ seen.final.WaitsFor occ hop ∧ ∀ r ∈ later, r.final.WaitsFor occ hop) := by
  refine ⟨whole.sent.stage.sockets.native_token waits, ?_⟩
  rcases whole.sent.calls.token_from waits with ⟨entry, every⟩ | started
  · exact .inl ⟨whole.entered.follows.waited initial whole.entered.stage.sockets entry, entry, every⟩
  · exact .inr started

#print axioms PublicResolvingWholePoll.logs
#print axioms PublicResolvingWholePoll.device
#print axioms PublicResolvingWholePoll.waits_to
#print axioms PublicResolvingWholePoll.waits_from

end StackGlue.Poll
