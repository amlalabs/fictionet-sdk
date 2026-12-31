import LinkLayer.Top.HeaderNever
import StackProofs.Top.Glue.PathWaits6
import StackProofs.Top.Glue.PathsWaitSockets
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollTcpEgressSpecCore
import StackProofs.Top.Glue.PollTcpFullOperations
import StackProofs.Top.Glue.PollTcpRetryOperations
import StackProofs.Top.Glue.PollTcpStepCalls
import StackProofs.Top.Glue.StillPutOff
import StackProofs.Top.Glue.TransportProtocolNumbers

/-! # The paths of the segments TCP put off still wait

`PathsMayWait`: every segment that TCP put off, and that it has not offered again since the clock of the stack moved, is on
a path that waits for the next hop it has then, or has none. `PathsWait` says also that TCP put off nothing at an earlier
time that it has not seen pass: so it is once TCP was asked for its reports at the clock of the stack.

`PathsWait.tcp_step` is TCP's step: a segment that the layers below do not take is put off, and its path waits from then on. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_tcp (Owed)
open IpLayerTop (IpReads)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- A segment between the addresses `network` waits for the hop it had at `t`: the reset `who`, or a connection's, which has to
be for an address that IP carries to. -/
def SegmentWaits {im : IpMemory} (a : stackOn! lm im) (t : U64) (who : Option Owed) (network : fictionet_proto_tcp.segment.Network)
    (tos : U8) : Prop :=
  match network with
  | .V4 source destination => (who = none → Away4 destination) → PathWaits4 a t source destination tos
  | .V6 source destination => (who = none → Away6 destination) → PathWaits6 a t source destination

/-- `Q` holds of all that TCP put off up to the clock of the stack, at the time it was put off. -/
def PutOffUpToNow (p : PublicProfile)
    (Q : stackOn! p.link p.ip → U64 → Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop) (a : stackOn! p.link p.ip) (ss : p.Sockets) : Prop :=
  ∀ t : U64, t.val ≤ a.last_now.val → SegmentsPutOff p t.val (Q a t) ss

/-- A segment put off at the clock of the stack waits, and the layers below still put it off. -/
def MayWait {p : PublicProfile} (a : stackOn! p.link p.ip) (t : U64) (who : Option Owed) (network : fictionet_proto_tcp.segment.Network)
    (tos : U8) : Prop := t = a.last_now → SegmentWaits a t who network tos ∧ StillPutOff a who network

/-- And none was put off before. -/
def WaitsNow {p : PublicProfile} (a : stackOn! p.link p.ip) (t : U64) (who : Option Owed) (network : fictionet_proto_tcp.segment.Network)
    (tos : U8) : Prop := Machines.callTime a.last_now ≤ t.val ∧ MayWait a t who network tos

abbrev PathsMayWait (p : PublicProfile) := PutOffUpToNow p MayWait
abbrev PathsWait (p : PublicProfile) := PutOffUpToNow p WaitsNow

variable {p : PublicProfile} {a b : stackOn! p.link p.ip} {ss : p.Sockets}

local notation "tcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

theorem SegmentWaits.untold {t : U64} {who network tos} (waits : SegmentWaits a t who network tos)
    (untold : Untold a b) : SegmentWaits b t who network tos := by
  cases network <;> exact fun away => (waits away).untold untold

theorem MayWait.untold {t : U64} {who network tos} (waits : MayWait a t who network tos)
    (untold : Untold a b) : MayWait b t who network tos := fun now_ =>
  (waits (now_.trans untold.clock)).imp (·.untold untold) (·.untold untold)

theorem WaitsNow.untold {t : U64} {who network tos} (waits : WaitsNow a t who network tos)
    (untold : Untold a b) : WaitsNow b t who network tos := ⟨untold.clock ▸ waits.1, waits.2.untold untold⟩

theorem PathsWait.untold (waits : PathsWait p a ss) (untold : Untold a b) : PathsWait p b ss :=
  fun t past => (waits t (untold.clock ▸ past)).weaker fun _ _ _ waits => waits.untold untold

private theorem asks4 {source destination : U32} {tos : U8} {who request} (asks : TcpTop.AsksFor who (.V4 source destination) tos request) :
    AsksPath4 source destination tos request :=
  ⟨(asks.four rfl).1, (asks.four rfl).2, asks.tos, asks.lives⟩

private theorem asks6 {source destination : U128} {tos : U8} {who request} (asks : TcpTop.AsksFor who (.V6 source destination) tos request) :
    AsksPath6 source destination request :=
  ⟨(asks.six rfl).1, (asks.six rfl).2, asks.protocol.trans tcp_protocol_number⟩

/-- IP does not carry the segment, and not because it is too large: its path has no hop. -/
private theorem SegmentWaits.no_hop {m : PublicModel p} {i : p.Iface} (at_ : LowerAt m (unlimitedStack i.stack))
    (routes : IpRoutesNow i.stack) {who network tos request} (asks : TcpTop.AsksFor who network tos request) {answer ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (answer, ip))
    (carried : answer ≠ .Never .Arguments ∨ who = none) (no : ∀ header, answer ≠ .Now header)
    (small : ∀ most, answer ≠ .Never (.TooLarge most)) : SegmentWaits i.stack i.stack.last_now who network tos := by
  cases network with
  | V4 => exact fun away => .no_hop at_ routes (asks4 asks) ran (carried.imp_right away) no small
  | V6 => exact fun away => .no_hop at_ routes (asks6 asks) ran (carried.imp_right away) no small

/-- An address the host does not have has no path here. -/
private theorem SegmentWaits.foreign {m : PublicModel p} (at_ : LowerAt m (unlimitedStack a)) {t : U64} {who network tos request}
    (asks : TcpTop.AsksFor who network tos request)
    (foreign : fictionet_layer_ip.Host.takes_local (StackEffect.Tx.ipMem p.ip) a.ip.host request.source = ok false) :
    SegmentWaits a t who network tos := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := at_.ip
  have unheld {view} (reads : IpReads (StackEffect.Tx.ipMem p.ip) a.ip view) : view.takesLocal request.source = false :=
    Library.ok_inj (((atSt.inv.routed.admission_reads reads).takes_local_run _).symm.trans foreign)
  cases network with
  | V4 =>
    intro _ view _ reads held
    have unheld := unheld reads
    rw [(asks.four rfl).1, IpLayerTop.IpAdmissionView.takesLocal, AddressOctets.u32_from_to, held] at unheld
    cases unheld
  | V6 =>
    intro _ view _ reads held
    have unheld := unheld reads
    rw [(asks.six rfl).1, IpLayerTop.IpAdmissionView.takesLocal, AddressOctets.u128_from_to, held] at unheld
    cases unheld

/-- What TCP offers at a reached state, and what it asks IP for. -/
theorem PublicTurnState.tcp_offers {s : p.State} {isIp : Bool} (here : PublicTurnState p isIp s) {header host}
    (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some header, host))
    {t Q} (putOff : TcpTop.PutOffOnly tcpMem t Q host) :
    (∃ config key cookieKey mtu, TcpLive tcpMem p.storage.tcpLayer config key cookieKey mtu host) ∧
      ∃ who network tos, TcpTop.Offers tcpMem s.ifaceState.stack.last_now who network tos host ∧ TcpTop.AsksFor who network tos
          header.requested := by
  obtain ⟨_, there, turn⟩ := here
  obtain ⟨_, _, top, _⟩ := (there.tcpLive turn.synced).1
  obtain ⟨_, _, next⟩ := (tcp_prepare_some_egressWork_le ⟨_, _, top⟩ prepare).2
  exact ⟨⟨_, _, _, _, _, _, next⟩, TcpTop.prepare_offers top.toRel next.toRel putOff.plain prepare⟩

/-- **One step of TCP**, where Link and IP have nothing more to send and the segment does not stay inside. -/
theorem PathsWait.tcp_step {s after : p.State} {isIp : Bool} {now : time.Instant} {went : iface.Went}
    (here : PublicTurnState p isIp s) (none_ : LinkLayerForm.NoneDue s.ifaceState.stack.link s.ifaceState.stack.last_now)
    (routes : IpRoutesNow s.ifaceState.stack) (waits : PathsWait p s.ifaceState.stack s.sockets)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple))
    (away : ¬(went = .Sent ∧ StackEffect.Iface.TcpStayed p.tcp p.udp s.ifaceState s.sockets .Sent after.ifaceState after.sockets)) :
    PathsWait p after.ifaceState.stack after.sockets := by
  intro t past
  obtain ⟨m, there, turn⟩ := id here
  have laws := p.storage.tcpLayer
  have untold : Untold s.ifaceState.stack after.ifaceState.stack :=
    (Untold.tcp_step there.lower.ready ran).resolve_right away
  have later := waits.untold untold t past
  have fresh (at_ : Machines.callTime s.ifaceState.stack.last_now ≤ t.val) {who network tos}
      (waits : SegmentWaits after.ifaceState.stack s.ifaceState.stack.last_now who network tos)
      (below : StillPutOff after.ifaceState.stack who network) : WaitsNow after.ifaceState.stack t who network tos :=
    have now_ : t = s.ifaceState.stack.last_now :=
      UScalar.eq_of_val_eq (Nat.le_antisymm (untold.clock ▸ past) (callTime_eq_val_of_lt_max routes.1 ▸ at_))
    ⟨untold.clock ▸ at_, fun _ => ⟨now_ ▸ waits, below⟩⟩
  have prepared {offer host} (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now =
      ok (offer, host)) : TcpTop.PutOffOnly tcpMem t.val (WaitsNow after.ifaceState.stack t) host :=
    TcpTop.PutOffOnly.prepare laws later prepare
  -- What TCP offered, and what it asked IP for.
  have offered {header host} (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now =
      ok (some header, host)) : ∃ who network tos, TcpTop.Offers tcpMem s.ifaceState.stack.last_now who network tos host ∧
        TcpTop.AsksFor who network tos header.requested := (here.tcp_offers prepare (prepared prepare)).2
  -- A segment that the layers below put off now, or do not carry.
  have still {who network tos request} (asks : TcpTop.AsksFor who network tos request)
      (apart : Apart s.ifaceState.stack request.source request.destination)
      (waits : ∀ owed ∈ who, ∃ request, TcpTop.OwedRequest owed request ∧ ReplyWaitsBelow s.ifaceState.stack request) :
      StillPutOff after.ifaceState.stack who network :=
    .untold ⟨_, ⟨⟨m, turn.ready.lowerAt⟩, routes, ⟨_, _, there.lower.called⟩, (stays_out_iff asks).mpr apart, waits⟩, .refl _,
      (Nat.eq_zero_or_pos _).symm.imp_right (.start there.lower none_)⟩ untold
  -- IP does not carry it.
  have ip_refused {header host why last ip}
      (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some header, host))
      (never : (ipTakes p.ip).LayerInst.header s.ifaceState.stack.ip header.requested = ok (.Never why, ip))
      (unsent : (tcpLayer tcpMem).unsent host s.ifaceState.stack.last_now why = ok last)
      (away : tx.Stack.turns_back p.link.mem p.ip.mem s.ifaceState.stack header.requested.destination = ok false) :
      TcpTop.PutOffOnly tcpMem t.val (WaitsNow after.ifaceState.stack t) last := by
    obtain ⟨_, _, _, offers, asks⟩ := offered prepare
    refine TcpTop.PutOffOnly.unsent laws (prepared prepare) offers (fun why at_ row => ?_) unsent
    subst row
    exact fresh at_ ((SegmentWaits.no_hop turn.ready.lowerAt routes asks never (.inr rfl) nofun
      (fun _ is => by rcases why with rfl | rfl <;> cases is)).untold untold) (still asks (.inl away) nofun)
  have ip_later {header host last ip}
      (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some header, host))
      (later : (ipTakes p.ip).LayerInst.header s.ifaceState.stack.ip header.requested = ok (.Later, ip))
      (deferred : (tcpLayer tcpMem).deferred host s.ifaceState.stack.last_now = ok last) :
      TcpTop.PutOffOnly tcpMem t.val (WaitsNow after.ifaceState.stack t) last := by
    obtain ⟨_, _, _, offers, asks⟩ := offered prepare
    refine TcpTop.PutOffOnly.deferred laws (prepared prepare) offers (fun at_ => ?_) deferred
    obtain ⟨headed, rfl⟩ := IpLayerTop.header_ready.mp later
    exact fresh at_ ((SegmentWaits.no_hop turn.ready.lowerAt routes asks later (.inl nofun) nofun nofun).untold untold)
      (still asks (.inr (turn.ready.lowerAt.foreign_source asks (.inl (IpLayerTop.header_local_later headed))))
        fun owed is => ⟨_, asks.reset owed is, .inl later⟩)
  have unsent {header host why last}
      (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some header, host))
      (other : why = .LocalNetwork ∨ ∃ most, why = .TooLarge most)
      (unsent : (tcpLayer tcpMem).unsent host s.ifaceState.stack.last_now why = ok last) :
      TcpTop.PutOffOnly tcpMem t.val (WaitsNow after.ifaceState.stack t) last := by
    obtain ⟨_, _, _, offers, -⟩ := offered prepare
    exact TcpTop.PutOffOnly.unsent laws (prepared prepare) offers
      (fun why => by rcases other with rfl | ⟨_, rfl⟩ <;> rcases why with is | is <;> cases is) unsent
  -- The segment has to wait for a lookup.
  have put_off {header host token marked last}
      (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some header, host))
      (told : (match (generalizing := false) token with
        | none => ok host
        | some hop => (tcpLayer tcpMem).waiting_for_v6 host hop) = ok marked)
      (deferred : (tcpLayer tcpMem).deferred marked s.ifaceState.stack.last_now = ok last)
      (same : after.sockets = { s.sockets with tcp := { s.sockets.tcp with host := last } })
      (below : ReplyWaitsBelow s.ifaceState.stack header.requested)
      (away : tx.Stack.turns_back p.link.mem p.ip.mem s.ifaceState.stack header.requested.destination = ok false)
      (waits : ∀ {who network tos}, TcpTop.AsksFor who network tos header.requested →
        SegmentWaits after.ifaceState.stack s.ifaceState.stack.last_now who network tos) :
      SegmentsPutOff p t.val (WaitsNow after.ifaceState.stack t) after.sockets := by
    obtain ⟨_, _, _, offers, asks⟩ := offered prepare
    have waits (at_ : Machines.callTime s.ifaceState.stack.last_now ≤ t.val) :=
      fresh at_ (waits asks) (still asks (.inl away) fun owed is => ⟨_, asks.reset owed is, below⟩)
    unfold SegmentsPutOff
    rw [same]
    cases token with
    | none =>
      cases Library.ok_inj told
      exact TcpTop.PutOffOnly.deferred laws (prepared prepare) offers waits deferred
    | some =>
      exact TcpTop.PutOffOnly.deferred laws (TcpTop.PutOffOnly.waiting_for_v6 laws (prepared prepare) told)
        (offers.waiting laws told) waits deferred
  unfold SegmentsPutOff
  cases went with
  | Sent =>
    have sent {header host} (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now =
        ok (some header, host)) (wrote : after.sockets.tcp.host = host ∨ ∃ now room out,
          (tcpLayer tcpMem).emit host now room = ok (after.sockets.tcp.host, out)) :
        SegmentsPutOff p t.val (WaitsNow after.ifaceState.stack t) after.sockets := by
      rcases wrote with same | ⟨_, _, _, wrote⟩
      · unfold SegmentsPutOff; rw [same]; exact prepared prepare
      · obtain ⟨_, _, _, offers, -⟩ := offered prepare
        exact TcpTop.PutOffOnly.emit laws (prepared prepare) offers wrote
    cases isIp with
    | true =>
      obtain ⟨_, _, _, _, _, _, _, prepare, -, -, -, emit, -⟩ :=
        (tcp_ip_step_sent_operations p.driver p.tcp p.udp ran).resolve_left fun stays => away ⟨rfl, stays.1⟩
      exact sent prepare (emit_tcp_ip_host emit)
    | false =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, prepare, -, -, -, -, -, emit, -⟩ :=
        (tcp_eth_step_sent_operations p.driver p.tcp p.udp ran).resolve_left fun stays => away ⟨rfl, stays.1⟩
      exact sent prepare (emit_tcp_eth_host emit)
  | Nothing =>
    obtain ⟨-, -, _, prepare, same⟩ := tcp_step_nothing_inv ran
    rw [same]; exact prepared prepare
  | Full =>
    cases tcp_step_full_operations isIp p.driver p.tcp p.udp ran with
    | inside stays =>
      obtain ⟨prepare, -, -, -, back⟩ := stays
      cases after
      cases back
      exact prepared prepare
    | bareIp _ _ _ _ _ _ _ _ prepare | ethernet _ _ _ _ _ _ _ _ _ _ _ _ _ prepare =>
      rename_i same
      rw [same]; exact prepared prepare
  | Retry =>
    cases tcp_step_retry_operations ran with
    | inside unheaded =>
      cases after
      cases unheaded with
      | waits prepare headed _ _ deferred =>
        exact ip_later prepare (turn.ready.lowerAt.header_of_local headed) deferred
      | refused prepare never home refused =>
        obtain rfl | long := IpLayerTop.header_local_never never
        · obtain ⟨_, _, _, offers, asks⟩ := offered prepare
          have foreign := turn.ready.lowerAt.foreign_source asks (.inr ⟨home, never⟩)
          refine TcpTop.PutOffOnly.unsent laws (prepared prepare) offers (why := .Arguments) (fun _ at_ row => ?_) refused
          subst row
          exact fresh at_ ((SegmentWaits.foreign turn.ready.lowerAt asks foreign).untold untold) (still asks (.inr foreign) nofun)
        · exact unsent prepare (.inr long) refused
    | ipWait prepare later _ deferred _ _ _ same => rw [same]; exact ip_later prepare later deferred
    | ipRefused prepare never refused _ _ _ same _ away => rw [same]; exact ip_refused prepare never refused away
    | familyDisabled prepare _ _ _ _ _ refused _ _ _ same => rw [same]; exact unsent prepare (.inl rfl) refused
    | ethLinkRefused prepare _ _ _ _ never said refused _ _ _ same =>
      rw [same]
      refine unsent prepare ?_ refused
      unfold tx.transport_refusal at said
      obtain rfl | ⟨_, rfl⟩ := LinkLayerTop.header_never never
      · exact .inl (Library.ok_inj said).symm
      · obtain ⟨_, -, said⟩ := Library.bind_ok_inv said
        obtain ⟨_, -, said⟩ := Library.bind_ok_inv said
        exact .inr ⟨_, (Library.ok_inj said).symm⟩
    | ethLinkWait prepare carried ready _ _ hop asked resolving told deferred stack _ _ same _ away =>
      have ethernet : s.ifaceState.stack.link.medium = .Ethernet := by
        have medium := turn.medium
        rw [← turn.ready.lowerAt.medium] at medium
        cases is : s.ifaceState.stack.link.medium with
        | Ethernet => rfl
        | Ip => rw [show (unlimitedStack s.ifaceState.stack).link.medium = _ from is] at medium; cases medium
      refine put_off prepare told deferred same (.inr ⟨_, _, ready, ethernet, carried, hop, away⟩) away fun {_ network _} asks => ?_
      rw [stack]
      obtain ⟨_, want, rfl⟩ | rfl := StackEffect.Tx.ask_ran asked
      · cases network with
        | V4 =>
          exact fun _ => .refused there.lower turn.ready.lowerAt none_ routes (asks4 asks) ready hop want resolving ⟨rfl, rfl⟩
        | V6 =>
          exact fun _ => .refused there.lower turn.ready.lowerAt none_ routes (asks6 asks) ready hop (.inl want) resolving
            ⟨rfl, rfl, rfl⟩
      · cases network with
        | V4 => exact fun _ _ _ _ _ _ => .inr rfl
        | V6 =>
          exact fun _ => .refused there.lower turn.ready.lowerAt none_ routes (asks6 asks) ready hop (.inr ⟨rfl, rfl⟩) resolving
            ⟨rfl, rfl, rfl⟩

#print axioms PathsWait.tcp_step

end StackGlue.Poll
