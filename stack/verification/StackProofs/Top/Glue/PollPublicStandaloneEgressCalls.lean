import StackProofs.Top.Glue.PollPublicStandaloneEgress
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeFinish
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeOrigin
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeRounds

/-! # The loop calls, reports and lookup tokens of the public `poll_egress`

The calls before the loop come with their reports, and the loop comes as the list
of its native calls, each with the history on both sides and what UDP handed up. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Seen" => ColdWildcardResolvingSeen R MB D TM UM TE UE B G C O U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {tcp : sockets.TcpMemory TM TE B G C O} {driver : device.Device D}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The loop and the sweep of one `poll_egress` as 149's list of calls, for any
conditions its laws hold for. `final` describes the sockets the caller gets back. -/
theorem StandaloneEgressRun.resolving_calls
    {timestamp eff : time.Instant} {start entry mid out : State} {timed cfg : iface.InterfaceOf R MB} {synced : Socks}
    {isIp changed swept : Bool} {answer : iface.PollResult} {ready turnReady : State → Prop}
    {Round : Bool → State → Bool → ColdWildcardResolvingHistory → EgressAdvance State →
      ColdWildcardResolvingHistory → List Ab → Prop}
    {Pull : State → ColdWildcardResolvingHistory → Socks → ColdWildcardResolvingHistory → List Ab → Prop}
    (run : StandaloneEgressRun driver tcp udp timestamp start eff timed cfg synced isIp entry mid changed swept
      answer out)
    (laws : ColdWildcardResolvingResumeLaws driver eff tcp udp isIp false c₀ facts₀ n ready turnReady Round Pull)
    {reached : ColdWildcardResolvingHistory} (entryReady : ready entry)
    (at_ : reached.At udp c₀ facts₀ n entry.sockets) :
    ∃ tcpIdle calls final, EgressQueueChoice tcp entry false tcpIdle ∧
      ColdWildcardResolvingCalls driver eff tcp udp isIp false tcpIdle c₀ facts₀ n ready turnReady Round Pull
        (.drain false) entry reached calls .ended mid final ∧
      EgressPollSwept tcp mid.sockets swept out.sockets ∧ ready out ∧ final.At udp c₀ facts₀ n out.sockets := by
  obtain ⟨tcpIdle, calls, final, choice, list, midReady, atMid⟩ :=
    coldWildcardResolving_egress_loop_run laws run.loop entryReady at_
  have sweep := egress_poll_swept_of_run run.sweep
  refine ⟨tcpIdle, calls, final, choice, list, sweep, ?_, ?_⟩
  · rw [run.final]; exact laws.finish run.sweep midReady
  · unfold ColdWildcardResolvingHistory.At at atMid ⊢
    rw [sweep.frame]; exact atMid

/-- The wait for `hop` at the front of a row, over a whole call: the entry calls
with `reports` and `lookupAdded`, then the loop's `calls`. -/
inductive StandaloneEgressWait (occ : ColdWildcardOccurrence) (hop : U64) (reached final : ColdWildcardResolvingHistory)
    (lookupAdded : List ColdWildcardLookupEvent) (reports : List TransportReport) (calls : List Seen) : Prop where
  /-- Every call kept it. -/
  | kept (entry : reached.WaitsFor occ hop) (each : ∀ seen ∈ calls, seen.final.WaitsFor occ hop)
      (last : final.WaitsFor occ hop)
  /-- Link gave the lookup up before the loop. -/
  | failed (lost : .failed occ hop ∈ lookupAdded)
  /-- Its row reported a datagram that does not fit before the loop. -/
  | unfit {destination : addresses.Address} (reported : .udp (.Unsent occ.slot .DoesNotFit destination) ∈ reports)
  /-- One call of the loop ended it, and every earlier one kept it. -/
  | ended {earlier later : List Seen} {seen : Seen} (entry : reached.WaitsFor occ hop)
      (here : calls = earlier ++ seen :: later) (before : ∀ r ∈ earlier, r.final.WaitsFor occ hop)
      (waited : seen.history.WaitsFor occ hop) (over : ¬ seen.final.WaitsFor occ hop)

/-- One successful `poll_egress`, call by call, from any reached lookups: the
calls before the loop with their reports, each native call of the loop with what
it added and reported, and the sweep. No premise on the loop. -/
theorem public_resolving_poll_egress_calls
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {start out : State} {history : ColdWildcardResolvingHistory}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (live : history.At udp c₀ facts₀ n start.sockets)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (lower : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor start.ifaceState.stack target ll lh il ih)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (ready : LowerStackReady start.ifaceState.stack)
    (configured : ∀ {eff : time.Instant} {timed cfg : iface.InterfaceOf R MB},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) → timed.changed = true →
      iface.InterfaceOf.routes_due timed = ok cfg →
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor timed.stack target ll lh il ih →
      StackUdpSourcesValid timed.stack → LowerStackReady timed.stack →
      ColdWildcardConfigured pack laws ipCfg e4 g4 g6 six ctor timed cfg ll lh il ih)
    (called : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ eff timed cfg synced isIp, ∃ (entry mid : State), ∃ changed swept,
    ∃ reached reports added lookupAdded tcpIdle calls final,
      StandaloneEgressRun driver tcp udp timestamp start eff timed cfg synced isIp entry mid changed swept answer out ∧
      StandaloneEgressResolving tcp udp c₀ facts₀ n cfg history (clockedSockets start.sockets timed.stack.last_now)
        synced entry.ifaceState entry.sockets
        reached reports ∧
      ColdWildcardResolvingFollows history reached added lookupAdded reports ∧
      EgressQueueChoice tcp entry false tcpIdle ∧
      ColdWildcardResolvingCalls driver eff tcp udp isIp false tcpIdle c₀ facts₀ n (fun _ => True) (fun _ => True)
        (fun idle => ColdWildcardResolvingGuardedRound driver eff tcp udp isIp false idle c₀ facts₀ n fun _ => True)
        (ColdWildcardResolvingGuardedReports udp c₀ facts₀ n fun _ => True)
        (.drain false) entry reached calls .ended mid final ∧
      EgressPollSwept tcp mid.sockets swept out.sockets ∧
      final.At udp c₀ facts₀ n out.sockets ∧
      final.base.events = history.base.events.append (added.append (coldWildcardResolvingAdded calls)) ∧
      final.log = history.log ++ (lookupAdded ++ calls.flatMap (·.lookupAdded)) ∧
      (∀ occ hop, history.WaitsFor occ hop →
        StandaloneEgressWait occ hop reached final lookupAdded reports calls) ∧
      (∀ occ hop, final.WaitsFor occ hop →
        (history.WaitsFor occ hop ∧ ∀ seen ∈ calls, seen.final.WaitsFor occ hop) ∨
          ∃ earlier seen later, calls = earlier ++ seen :: later ∧ ¬ seen.history.WaitsFor occ hop ∧
            seen.final.WaitsFor occ hop ∧ ∀ r ∈ later, r.final.WaitsFor occ hop) := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, reached, reports, added, lookupAdded, _, _, _, _,
    _, run, before, at_, follows, _⟩ :=
    public_resolving_poll_egress storage entries addresses pack laws hands ipMtu live layerFacts lower valid ready
      configured called
  have plain : ColdWildcardResolvingGuardedNativeLaws driver eff tcp udp isIp c₀ facts₀ n fun _ : State => True :=
    { clock := fun _ _ => trivial
      lowerStep := fun _ _ => trivial
      expire := fun _ _ => trivial
      turn := fun run _ at_ => ColdWildcardResolvingGuardedTransportLaws.turn
        ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩ storage
        layerFacts.send_facts run trivial at_
      pull := fun _ _ _ _ => trivial
      textWaits := fun _ _ => trivial
      finish := fun _ _ => trivial }
  obtain ⟨tcpIdle, calls, final, choice, list, sweep, _, atOut⟩ :=
    run.resolving_calls (plain.toResumeLaws storage layerFacts.send_facts) trivial at_
  obtain ⟨events, log⟩ := list.logs
  refine ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, reached, reports, added, lookupAdded, tcpIdle,
    calls, final, run, before, follows, choice, list, sweep, atOut, ?_, ?_, fun occ hop waits => ?_,
    fun occ hop waits => ?_⟩
  · rw [events, follows.events, ColdWildcardEgressEvents.append_assoc]
  · rw [log, follows.log, List.append_assoc]
  · rcases follows.waits waits with stays | lost | ⟨_, unfit⟩
    · rcases list.token_to stays with ⟨last, each⟩ | ⟨_, _, _, here, _, _, earlier, waited, over⟩
      · exact .kept stays each last
      · exact .ended stays here earlier waited over
    · exact .failed lost
    · exact .unfit unfit
  · rcases list.token_from waits with ⟨stays, each⟩ | ⟨earlier, seen, later, here, _, _, fresh, now_, rest⟩
    · exact .inl ⟨follows.waited live at_ stays, each⟩
    · exact .inr ⟨earlier, seen, later, here, fresh, now_, rest⟩

#print axioms StandaloneEgressRun.resolving_calls
#print axioms public_resolving_poll_egress_calls

end StackGlue.Poll
