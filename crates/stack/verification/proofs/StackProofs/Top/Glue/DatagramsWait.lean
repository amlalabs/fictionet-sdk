import IpLayer.Top.HeaderReady
import IpLayer.Top.HeaderReplay6
import StackProofs.Top.Glue.DatagramLeaves
import StackProofs.Top.Glue.DatagramPathWaits6
import StackProofs.Top.Glue.DatagramTakenWait4
import StackProofs.Top.Glue.DatagramsOffered
import StackProofs.Top.Glue.DatagramsPutOff
import StackProofs.Top.Glue.LimitedNeverWaits
import StackProofs.Top.Glue.PathHop4
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollTcpFallbackPrep
import StackProofs.Top.Glue.PollUdpFullOperations
import StackProofs.Top.Glue.PollUdpRetryOperations

/-! # The paths of the datagrams UDP put off still wait

`DatagramsWait`: UDP put off every datagram at the clock of the stack, and its path has a next hop and waits for it, or,
over IPv6, its source is still tentative. Before UDP is asked for its reports at a new clock, some may have been put off
earlier (`DatagramsMayWait`).

`DatagramsWait.udp_step` is UDP's step: a datagram that has to wait for a lookup is put off, and its path waits from then on.
What IP or Link refuses is dropped, and its sender is told.

The two address families share the same walk of the UDP queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_core.addresses fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipTakes)
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- A datagram between these addresses has the next hop it had at `t`, and waits for it. -/
def DatagramWaits {im : IpMemory} (a : stackOn! lm im) (t : U64) (source destination : Address) (tos : U8) : Prop :=
  ∀ from_ to_ : U32, source = .V4 (core.num.U32.to_be_bytes from_) → destination = .V4 (core.num.U32.to_be_bytes to_) →
    from_ ≠ 0#u32 → PathWaits4 a t from_ to_ tos ∧ HasHop4 a t from_ to_ tos

/-- The exact IPv6 deferral of a datagram with a named source. -/
def DatagramDelays6 {im : IpMemory} (a : stackOn! lm im) (t : U64) (source destination : Address) : Prop :=
  ∀ from_ to_ : U128, source = .V6 (core.num.U128.to_be_bytes from_) →
    destination = .V6 (core.num.U128.to_be_bytes to_) → from_ ≠ 0#u128 → DatagramDelay6 a t from_ to_

/-- An unheld named IPv4 source uses the hop that IP's any-IP admission gives. -/
def DatagramTakenWaits4 {im : IpMemory} (a : stackOn! lm im) (t : U64) (source destination : Address) (tos : U8) : Prop :=
  ∀ from_ to_ : U32, source = .V4 (core.num.U32.to_be_bytes from_) → destination = .V4 (core.num.U32.to_be_bytes to_) →
    from_ ≠ 0#u32 → DatagramTakenWait4 a t from_ to_ tos

/-- The path of the datagram in either address family. -/
structure DatagramPathWaits {im : IpMemory} (a : stackOn! lm im) (t : U64) (source destination : Address) (tos : U8) : Prop where
  held4 : DatagramWaits a t source destination tos
  taken4 : DatagramTakenWaits4 a t source destination tos
  six : DatagramDelays6 a t source destination
  leaves : DatagramLeaves a source destination
  /-- What goes to every station on the link waits for nothing. -/
  not_limited : destination ≠ .V4 (core.num.U32.to_be_bytes core.num.U32.MAX)

/-- UDP put it off at the clock of the stack, and it waits. -/
def DatagramWaitsNow {im : IpMemory} (a : stackOn! lm im) (t : U64) (source destination : Address) (tos : U8) : Prop :=
  t = a.last_now ∧ DatagramPathWaits a t source destination tos

/-- UDP did not put it off later, and it waits if UDP put it off then. -/
def DatagramMayWait {im : IpMemory} (a : stackOn! lm im) (t : U64) (source destination : Address) (tos : U8) : Prop :=
  t.val ≤ a.last_now.val ∧ (t = a.last_now → DatagramPathWaits a t source destination tos)

/-- `Q` holds of every datagram UDP put off, at the time it was put off. -/
def EachPutOff (p : PublicProfile) (Q : stackOn! p.link p.ip → U64 → Address → Address → U8 → Prop) (a : stackOn! p.link p.ip)
    (ss : p.Sockets) : Prop := ∀ t : U64, DatagramsPutOff p t.val (Q a t) ss.udp

abbrev DatagramsWait (p : PublicProfile) := EachPutOff p DatagramWaitsNow
abbrev DatagramsMayWait (p : PublicProfile) := EachPutOff p DatagramMayWait

local macro "pop " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h:ident)

local macro "pop2 " h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h:ident; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {p : PublicProfile} {a b : stackOn! p.link p.ip} {ss : p.Sockets}

local notation "udpMem" => p.udp.fictionet_layer_udpmemoryMemoryInst

theorem DatagramWaits.untold {t : U64} {source destination tos} (waits : DatagramWaits a t source destination tos)
    (untold : Untold a b) : DatagramWaits b t source destination tos := fun _ _ from_ to_ some_ =>
  have ⟨path, hop⟩ := waits _ _ from_ to_ some_
  ⟨path.untold untold, hop.untold untold⟩

theorem DatagramPathWaits.untold {t : U64} {source destination tos}
    (waits : DatagramPathWaits a t source destination tos) (untold : Untold a b) :
    DatagramPathWaits b t source destination tos :=
  { held4 := waits.held4.untold untold
    taken4 := fun _ _ from_ to_ named => (waits.taken4 _ _ from_ to_ named).untold untold
    six := fun _ _ from_ to_ named => (waits.six _ _ from_ to_ named).untold untold
    leaves := waits.leaves.untold untold
    not_limited := waits.not_limited }

theorem DatagramWaitsNow.untold {t : U64} {source destination tos} (waits : DatagramWaitsNow a t source destination tos)
    (untold : Untold a b) : DatagramWaitsNow b t source destination tos :=
  ⟨waits.1.trans untold.clock.symm, waits.2.untold untold⟩

theorem DatagramMayWait.untold {t : U64} {source destination tos} (waits : DatagramMayWait a t source destination tos)
    (untold : Untold a b) : DatagramMayWait b t source destination tos :=
  ⟨untold.clock ▸ waits.1, fun now_ => (waits.2 (now_.trans untold.clock)).untold untold⟩

theorem DatagramWaitsNow.may {t : U64} {source destination tos} (waits : DatagramWaitsNow a t source destination tos) :
    DatagramMayWait a t source destination tos := ⟨(congrArg _ waits.1).le, fun _ => waits.2⟩

theorem EachPutOff.weaker {Q Q' : stackOn! p.link p.ip → U64 → Address → Address → U8 → Prop} (put : EachPutOff p Q a ss)
    (weaker : ∀ {t source destination tos}, Q a t source destination tos → Q' b t source destination tos) : EachPutOff p Q' b ss :=
  fun t => (put t).weaker fun _ _ _ => weaker

private theorem emit_udp_ip_host {s after : stackOn! p.link p.ip} {u u' : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    {plan out out'} (ran : tx.Stack.emit_udp_ip p.link.mem p.ip.mem udpMem s u plan out = ok (after, u', out')) :
    u' = u ∨ ∃ now room written, (udpLayer udpMem).emit u now room = ok (u', written) := by
  unfold tx.Stack.emit_udp_ip at ran; dsimp only at ran; split at ran
  · pop2 ran; obtain ⟨⟨_, _⟩, emit, ran⟩ := Library.bind_ok_inv ran
    pop2 ran; pop2 ran; cases Library.ok_inj ran; exact .inr ⟨s.last_now, _, _, emit⟩
  · cases Library.ok_inj ran; exact .inl rfl

private theorem emit_udp_eth_host {s after : stackOn! p.link p.ip} {u u' : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    {plan out out'} (ran : tx.Stack.emit_udp_eth p.link.mem p.ip.mem udpMem s u plan out = ok (after, u', out')) :
    u' = u ∨ ∃ now room written, (udpLayer udpMem).emit u now room = ok (u', written) := by
  unfold tx.Stack.emit_udp_eth at ran; dsimp only at ran; split at ran
  · pop2 ran; obtain ⟨⟨_, _⟩, emit, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    iterate 5 pop2 ran
    pop ran; split at ran
    · pop2 ran; pop ran; cases Library.ok_inj ran; exact .inr ⟨s.last_now, _, _, emit⟩
    · cases Library.ok_inj ran; exact .inr ⟨s.last_now, _, _, emit⟩
  · cases Library.ok_inj ran; exact .inl rfl

/-- UDP writes the datagram it has ready. -/
private theorem wrote_kept {host last header at_ now room out} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    (offered : (udpLayer udpMem).prepare u at_ = ok (some header, host))
    (wrote : (udpLayer udpMem).emit host now room = ok (last, out)) : SendsKept udpMem u last :=
  (prepare_kept (udpRowsOkOfLawful p.storage.udpLayer.rows) offered).trans (emit_kept (now := now)
    (UdpLayerRfc.Lawful.of_chain p.storage.udpLayer.metas) (UdpLayerRfc.Lawful.of_chain p.storage.udpLayer.payload)
    (udpRowsOkOfLawful p.storage.udpLayer.rows) wrote)

/-- A datagram that stays inside is written: what was put off waits. -/
theorem DatagramsWait.wrote {s : p.State} (waits : DatagramsWait p s.ifaceState.stack s.sockets)
    {header host room last out}
    (offered : (udpLayer udpMem).prepare s.sockets.udp.udp s.ifaceState.stack.last_now = ok (some header, host))
    (wrote : (udpLayer udpMem).emit host s.ifaceState.stack.last_now room = ok (last, out)) :
    DatagramsWait p s.ifaceState.stack { s.sockets with udp := { s.sockets.udp with udp := last } } := fun t =>
  (waits t).kept rfl (wrote_kept offered wrote)

/-- **One step of UDP**, where Link and IP have nothing more to send and the datagram does not stay inside. -/
theorem DatagramsWait.udp_step {s after : p.State} {isIp : Bool} {now : fictionet_core.Time} {went : iface.Went}
    (here : PublicTurnState p isIp s) (none_ : LinkLayerForm.NoneDue s.ifaceState.stack.link s.ifaceState.stack.last_now)
    (routes : IpRoutesNow s.ifaceState.stack) (waits : DatagramsWait p s.ifaceState.stack s.sockets)
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple))
    (away : ¬(went = .Sent ∧ StackEffect.Iface.UdpStayed p.tcp p.udp s.ifaceState s.sockets .Sent after.ifaceState after.sockets)) :
    DatagramsWait p after.ifaceState.stack after.sockets := by
  intro t
  obtain ⟨m, there, turn⟩ := here
  have metas := UdpLayerRfc.Lawful.of_chain p.storage.udpLayer.metas
  have payloads := UdpLayerRfc.Lawful.of_chain p.storage.udpLayer.payload
  have laws := udpRowsOkOfLawful p.storage.udpLayer.rows
  have untold : Untold s.ifaceState.stack after.ifaceState.stack :=
    (Untold.udp_step there.lower.ready ran).resolve_right away
  have later : DatagramsPutOff p t.val (DatagramWaitsNow after.ifaceState.stack t) s.sockets.udp :=
    (waits t).weaker fun _ _ _ waits => waits.untold untold
  have timed := (waits t).timed
  have wrote {u} (same : after.sockets = { s.sockets with udp := { s.sockets.udp with udp := u } })
      (kept : SendsKept udpMem s.sockets.udp.udp u) : DatagramsPutOff p t.val (DatagramWaitsNow after.ifaceState.stack t) after.sockets.udp :=
    later.kept (by rw [same]) (by rw [same]; exact kept)
  have prepared {offer host} (prepare : (udpLayer udpMem).prepare s.sockets.udp.udp s.ifaceState.stack.last_now =
      ok (offer, host)) : SendsKept udpMem s.sockets.udp.udp host := prepare_kept laws prepare
  have refused {header host why last}
      (prepare : (udpLayer udpMem).prepare s.sockets.udp.udp s.ifaceState.stack.last_now = ok (some header, host))
      (unsent : (udpLayer udpMem).unsent host s.ifaceState.stack.last_now why = ok last) :
      SendsKept udpMem s.sockets.udp.udp last :=
    (prepared prepare).trans (unsent_kept (now := s.ifaceState.stack.last_now) metas payloads laws unsent)
  have sent {header host}
      (prepare : (udpLayer udpMem).prepare s.sockets.udp.udp s.ifaceState.stack.last_now = ok (some header, host))
      (wrote : after.sockets.udp.udp = host ∨ ∃ now room out,
        (udpLayer udpMem).emit host now room = ok (after.sockets.udp.udp, out)) :
      SendsKept udpMem s.sockets.udp.udp after.sockets.udp.udp := by
    rcases wrote with same | ⟨_, _, _, emit⟩
    · exact same ▸ prepared prepare
    · exact wrote_kept prepare emit
  -- The datagram has to wait for a lookup.
  have put_off {header host token marked last answer ip}
      (prepare : (udpLayer udpMem).prepare s.sockets.udp.udp s.ifaceState.stack.last_now = ok (some header, host))
      (carried : (ipTakes p.ip).LayerInst.header s.ifaceState.stack.ip header.requested = ok (answer, ip))
      (takes : ∀ why, answer ≠ .Never why)
      (below : ∀ ready, answer = .Now ready → ∃ headed,
        p.link.takes.LayerInst.header s.ifaceState.stack.link ready.requested = ok (.Later, headed))
      (told : (match (generalizing := false) token with
        | none => ok host
        | some hop => (udpLayer udpMem).waiting_for_v6 host hop) = ok marked)
      (deferred : (udpLayer udpMem).deferred marked s.ifaceState.stack.last_now = ok last)
      (same : after.sockets = { s.sockets with udp := { s.sockets.udp with udp := last } })
      (waits : ∀ {from_ to_ tos}, AsksPath4 from_ to_ tos header.requested →
        PathWaits4 after.ifaceState.stack s.ifaceState.stack.last_now from_ to_ tos)
      (waits6 : ∀ {from_ to_ : U128},
        header.requested.source = .V6 (core.num.U128.to_be_bytes from_) →
        header.requested.destination = .V6 (core.num.U128.to_be_bytes to_) → from_ ≠ 0#u128 →
        DatagramDelay6 after.ifaceState.stack s.ifaceState.stack.last_now from_ to_)
      (taken4 : ∀ {from_ to_ tos}, AsksPath4 from_ to_ tos header.requested → from_ ≠ 0#u32 →
        DatagramTakenWait4 after.ifaceState.stack s.ifaceState.stack.last_now from_ to_ tos)
      (leaves : tx.Stack.turns_back p.link.mem p.ip.mem s.ifaceState.stack header.requested.destination = ok false ∨
        (∃ octets, header.requested.destination = .V6 octets) ∧
          ∀ own : U128, header.requested.source = .V6 (core.num.U128.to_be_bytes own) → UnderTest s.ifaceState.stack own) :
      DatagramsPutOff p t.val (DatagramWaitsNow after.ifaceState.stack t) after.sockets.udp := by
    obtain ⟨some_, source, destination, tos, offers, to_, octet, from4, from6⟩ := there.udp.offers timed prepare
    have put := PutOffOnly.kept later (prepared prepare).putsOffNone
    have holds (now_ : s.ifaceState.stack.last_now.val = t.val) :
        s.sockets.udp.count ≠ 0#usize ∧ DatagramWaitsNow after.ifaceState.stack t source destination tos := by
      obtain rfl := UScalar.eq_of_val_eq now_
      have asks4 (a b : U32) (named : source = .V4 (core.num.U32.to_be_bytes a))
          (goes : destination = .V4 (core.num.U32.to_be_bytes b)) (specified : a ≠ 0#u32) :
          AsksPath4 a b tos header.requested :=
        ⟨(from4 a named specified).trans named, to_.trans goes, octet,
          asks_live4 turn.ready.lowerAt (to_.trans goes) carried (takes _)⟩
      exact ⟨some_, untold.clock.symm,
        { held4 := fun a b named goes specified =>
            have asks := asks4 a b named goes specified
            ⟨waits asks, (HasHop4.carried turn.ready.lowerAt routes asks carried takes).untold untold⟩
          taken4 := fun a b named goes specified => taken4 (asks4 a b named goes specified) specified
          six := fun a _ named goes specified =>
            waits6 ((from6 a named specified).trans named) (to_.trans goes) specified
          leaves := LeavesAt.since (start := s.ifaceState.stack) ⟨⟨_, _, _, _, _, _, _, _, turn.ready.lowerAt.ip⟩, routes,
              to_ ▸ leaves.imp_right (.imp_right fun test a named some_ => test a ((from6 a named some_).trans named))⟩ untold
          not_limited := to_ ▸ waits_not_limited turn.ready.lowerAt carried takes below }⟩
    unfold DatagramsPutOff
    rw [same]
    cases token with
    | none => cases Library.ok_inj told; exact PutOffOnly.deferred laws put offers holds deferred
    | some =>
      obtain ⟨kept, still⟩ := waiting_kept metas laws told
      exact PutOffOnly.deferred laws (put.kept kept.putsOffNone) (still offers) holds deferred
  have ip_later {header host last ip}
      (prepare : (udpLayer udpMem).prepare s.sockets.udp.udp s.ifaceState.stack.last_now = ok (some header, host))
      (later : (ipTakes p.ip).LayerInst.header s.ifaceState.stack.ip header.requested = ok (.Later, ip))
      (deferred : (udpLayer udpMem).deferred host s.ifaceState.stack.last_now = ok last)
      (same : after.sockets = { s.sockets with udp := { s.sockets.udp with udp := last } }) :=
    put_off (token := none) prepare later nofun nofun rfl deferred same
      (fun asks => (PathWaits4.no_hop turn.ready.lowerAt routes asks later (.inl nofun) nofun nofun).untold untold)
      (fun from_ to_ _ => (DatagramDelay6.of_ip_later turn.ready.lowerAt from_ to_ later).untold untold)
      (fun asks named => (DatagramTakenWait4.of_ip_later turn.ready.lowerAt asks named later).untold untold)
      (by
        obtain ⟨headed, rfl⟩ := IpLayerTop.header_ready.mp later
        obtain ⟨_, six, _⟩ := IpLayerTop.header_later headed
        obtain ⟨_, _, _, _, _, _, atSt⟩ := turn.ready.lowerAt.ip
        exact .inr ⟨⟨_, six⟩, fun own from_ view reads => by
          simpa only [AddressOctets.u128_from_to] using atSt.inv.routed.header_later_source6 reads from_ six headed⟩)
  cases went with
  | Sent =>
    cases isIp with
    | true =>
      obtain ⟨_, _, _, _, _, _, _, prepare, -, -, -, emit, -, -, same⟩ :=
        (udp_ip_step_sent_operations p.driver p.tcp p.udp ran).resolve_left fun stays => away ⟨rfl, stays.1⟩
      exact wrote same (sent prepare (emit_udp_ip_host emit))
    | false =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, prepare, -, -, -, -, -, emit, -, -, same⟩ :=
        (udp_eth_step_sent_operations p.driver p.tcp p.udp ran).resolve_left fun stays => away ⟨rfl, stays.1⟩
      exact wrote same (sent prepare (emit_udp_eth_host emit))
  | Nothing =>
    obtain ⟨-, -, _, prepare, same⟩ := udp_step_nothing_inv ran
    exact wrote same (prepared prepare)
  | Full =>
    cases udp_step_full_operations isIp p.driver p.tcp p.udp ran with
    | inside stays =>
      obtain ⟨prepare, -, -, -, back⟩ := stays
      cases after
      cases back
      exact wrote rfl (prepared prepare)
    | bareIp => exact wrote (by assumption) (prepared (by assumption))
    | ethernet => exact wrote (by assumption) (prepared (by assumption))
  | Retry =>
    cases udp_step_retry_operations isIp p.driver p.tcp p.udp ran with
    | inside unheaded =>
      cases after
      cases unheaded with
      | waits prepare headed _ _ deferred =>
        exact ip_later prepare (turn.ready.lowerAt.header_of_inside headed) deferred rfl
      | refused prepare _ _ unsent => exact wrote rfl (refused prepare unsent)
    | ipWait _ _ _ _ udpOffer ipHeader _ udpDeferred _ _ _ _ socketsWrite =>
      exact ip_later udpOffer ipHeader udpDeferred socketsWrite
    | ipRefused _ _ _ _ udpOffer _ udpUnsent _ _ _ _ socketsWrite => exact wrote socketsWrite (refused udpOffer udpUnsent)
    | bareDisabled _ _ _ _ _ udpOffer _ _ _ _ _ udpUnsent _ _ _ _ socketsWrite =>
      exact wrote socketsWrite (refused udpOffer udpUnsent)
    | ethLinkRefused _ _ _ _ _ _ _ udpOffer _ _ _ _ _ udpUnsent _ _ _ _ socketsWrite =>
      exact wrote socketsWrite (refused udpOffer udpUnsent)
    | ethLinkWait _ _ _ _ _ _ _ _ udpOffer ipHeader _ _ linkHeader linkWant resolving waitV6 udpDeferred _ _ _ stateWrite
        socketsWrite away =>
      refine put_off udpOffer ipHeader nofun (fun | _, rfl => ⟨_, linkHeader⟩) waitV6 udpDeferred socketsWrite ?_ ?_ ?_ (.inl away)
      · intro _ _ _ asks
        rw [show after.ifaceState = _ from stateWrite]
        exact .refused there.lower turn.ready.lowerAt none_ routes asks ipHeader linkHeader linkWant resolving ⟨rfl, rfl⟩
      · intro _ _ from_ to_ named
        rw [show after.ifaceState = _ from stateWrite]
        exact .of_link_later there.lower turn.ready.lowerAt none_ routes from_ to_ named ipHeader linkHeader (.inl linkWant) resolving
          ⟨rfl, rfl, rfl⟩
      · intro _ _ _ asks named
        rw [show after.ifaceState = _ from stateWrite]
        exact .of_link_later there.lower turn.ready.lowerAt none_ routes asks named ipHeader linkHeader linkWant resolving
          ⟨rfl, rfl⟩
    | ethLookupPutOff _ _ _ _ _ _ _ udpOffer ipHeader _ _ linkHeader resolving waitV6 udpDeferred _ _ _ stateWrite _ socketsWrite
        away =>
      refine put_off udpOffer ipHeader nofun (fun | _, rfl => ⟨_, linkHeader⟩) waitV6 udpDeferred socketsWrite ?_ ?_ ?_ (.inl away)
      · intro _ _ _ _
        rw [show after.ifaceState = _ from stateWrite]
        exact fun _ _ _ _ _ => .inr rfl
      · intro _ _ from_ to_ named
        rw [show after.ifaceState = _ from stateWrite]
        exact .of_link_later there.lower turn.ready.lowerAt none_ routes from_ to_ named ipHeader linkHeader (.inr ⟨rfl, rfl⟩)
          resolving ⟨rfl, rfl, rfl⟩
      · intro _ _ _ asks named
        rw [show after.ifaceState = _ from stateWrite]
        exact .of_lookup_put_off turn.ready.lowerAt routes asks named ipHeader rfl rfl

#print axioms DatagramsWait.udp_step

end StackGlue.Poll
