import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.PollLinkDeviceFramesEgressTurns

/-! # Native steps that write frames, one after the other, and the transport turn -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem PublicPollRan.weaken {a b : p.State} {m : PublicModel p} {d d' : List (PublicDeviceEvent p.D) → Prop}
    {e e' : PublicModel p → Prop} (ran : PublicPollRan p a b m d e) (device : ∀ x, d x → d' x)
    (extra : ∀ next, next.base = m.base → PublicPollAt p b next → e next → e' next) : PublicPollRan p a b m d' e' := by
  obtain ⟨next, seen, follows, took, frames, bypass, read, over, limit, at_, here⟩ := ran
  exact ⟨next, seen, follows, device _ took, frames, bypass, read, over, limit, at_, extra next follows.base at_ here⟩

/-- Steps that write frames, at one clock of the poll. -/
abbrev PublicSent (p : PublicProfile) (now : time.Instant) (a b : p.State) (m : PublicModel p)
    (extra : PublicModel p → Prop) : Prop := PublicPollRan p a b m (PublicDeviceSent p now a b) extra

theorem PublicNoDevice.sent {now : time.Instant} {a b : p.State} {events : List (PublicDeviceEvent p.D)}
    (none_ : PublicNoDevice a b events) : PublicDeviceSent p now a b events :=
  ⟨[], by rw [none_.2]; exact .nil _, none_.1⟩

theorem PublicSent.then {now : time.Instant} {a b c : p.State} {m : PublicModel p} {e₁ e₂ : PublicModel p → Prop}
    (first : PublicSent p now a b m e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' → PublicSent p now b c m' e₂) :
    PublicSent p now a c m e₂ := by
  have first' := first.weaken (fun _ h => h) (e' := fun n => n.base = m.base ∧ e₁ n) fun _ base _ h => ⟨base, h⟩
  refine PublicPollRan.then first' (fun m' at_ h => next m' h.1 at_ h.2) ?_
  rintro x y ⟨w₁, t₁, rfl⟩ ⟨w₂, t₂, rfl⟩
  exact ⟨w₁ ++ w₂, by rw [List.map_append]; exact t₁.append t₂, by rw [List.map_append]⟩

theorem PublicSent.quiet {now : time.Instant} {a b : p.State} {m : PublicModel p} {e : PublicModel p → Prop}
    (ran : PublicPollRan p a b m (PublicNoDevice a b) e) : PublicSent p now a b m e :=
  ran.weaken (fun _ h => h.sent) fun _ _ _ h => h

theorem PublicSent.still {now : time.Instant} {a : p.State} {m : PublicModel p} {e : PublicModel p → Prop}
    (at_ : PublicPollAt p a m) (extra : e m) : PublicSent p now a a m e := .quiet (.still at_ extra)

/-- The TCP table around the layer may change at any time: its clock, its wake and the
marks of a turn. -/
theorem PublicPollAt.tcpFacade {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    {next : p.TcpTable} (host : next.host = state.sockets.tcp.host) : PublicPollAt p (state.withTcp next) m where
  lower := at_.lower
  tcp := by have := at_.tcp; unfold PublicTcpReached at this ⊢; rw [← host] at this; exact this
  udp := ⟨⟨at_.udp.carrier.rows, at_.udp.carrier.table, at_.udp.carrier.eligible, at_.udp.carrier.aligned⟩,
    at_.udp.aligned, at_.udp.ledger, at_.udp.rooms⟩
  crossed := at_.crossed
  synced := by rw [show (state.withTcp next).sockets.tcp.host = state.sockets.tcp.host from host]; exact at_.synced

/-- A write of that table alone. -/
theorem PublicPollAt.tcpFacade_ran {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    {next : p.TcpTable} (host : next.host = state.sockets.tcp.host) {e : PublicModel p → Prop} (extra : e m) :
    PublicPollRan p state (state.withTcp next) m (PublicNoDevice state (state.withTcp next)) e :=
  ⟨m, [], .refl m, ⟨rfl, rfl⟩, rfl, (fun _ here => nomatch here), (fun _ here => nomatch here), (fun _ here => nomatch here), rfl,
    at_.tcpFacade host, extra⟩

/-- What holds at a transport turn, besides the state. -/
structure PublicAtTurn (p : PublicProfile) (isIp : Bool) (state : p.State) (m : PublicModel p) : Prop where
  synced : PublicSynced p state m
  ready : PublicTurnReady p state m
  medium : isIp = isIpMediumBool m.base.medium

/-- The end of a TCP turn writes the table's marks and its wake, and not the layer. -/
theorem public_egress_done_host {before after : p.TcpTable} {active : Bool}
    (done : sockets.tcp.TcpSockets.egress_done p.tcp before active = ok after) : after.host = before.host := by
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · rw [← Library.ok_inj done]
  · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
    rw [← Library.ok_inj done]

section Turn

/-- A Link event for each frame written through Link. The turn's fold asks for a Link
history; it is not the one of the model. -/
private def sentEvents (writes : List (DeviceTransmitFrame p.D)) : List PollLinkEv :=
  writes.filterMap fun
    | .throughLink op => some (.down (.unit () op.emitted.val))
    | .fromIp _ => none

private theorem sentEvents_frames (writes : List (DeviceTransmitFrame p.D)) :
    linkDeviceFrames (sentEvents writes) = writes.filterMap DeviceTransmitFrame.linkFrame := by
  unfold linkDeviceFrames sentEvents
  rw [List.filterMap_filterMap]
  exact List.filterMap_congr fun write _ => by cases write <;> rfl

private def Since (p : PublicProfile) (now : time.Instant) (isIp : Bool) (start : p.State) (m : PublicModel p)
    (s : p.State) (_ : List PollLinkEv) : Prop := PublicSent p now start s m (PublicAtTurn p isIp s)

private theorem reached {now : time.Instant} {isIp : Bool} {start a b : p.State} {m : PublicModel p}
    {h : List PollLinkEv} (before : Since p now isIp start m a h)
    (step : ∀ m', PublicPollAt p a m' → PublicAtTurn p isIp a m' → PublicSent p now a b m' (PublicAtTurn p isIp b)) :
    EgressLinkDeviceReached p.driver now (Since p now isIp start m) a b h := by
  have whole := PublicSent.then before fun m' _ at_ turn => step m' at_ turn
  obtain ⟨m', _, _, _, _, _, _, _, _, at_, turn⟩ := before
  obtain ⟨_, _, _, ⟨writes, trace, _⟩, _⟩ := step m' at_ turn
  exact ⟨sentEvents writes, writes, whole, ⟨trace, sentEvents_frames writes⟩⟩

/-- One native transport turn: any number of steps of both transports. -/
theorem public_turn_sent (laws : PublicPollStepLaws p) {start after : p.State} {now : time.Instant}
    {isIp due waits changed marked : Bool} {went : iface.Went} {m : PublicModel p}
    (run : iface.egress.InterfaceOf.turn isIp p.driver p.tcp p.udp start.ifaceState now start.dev start.sockets
      (due, waits) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked))
    (at_ : PublicPollAt p start m) (turn : PublicAtTurn p isIp start m) :
    PublicSent p now start after m (PublicAtTurn p isIp after) := by
  have medium {a : p.State} {m' : PublicModel p} (at_ : PublicPollAt p a m') (turn : PublicAtTurn p isIp a m') :
      isIp = isIpMediumBool a.ifaceState.stack.link.medium := turn.medium.trans (by rw [at_.lower.medium])
  have step {a b : p.State} {m' : PublicModel p} (turn : PublicAtTurn p isIp a m')
      (ran : PublicPollRan p a b m' (PublicDeviceSent p now a b)
        (fun next => PublicSynced p b next ∧ PublicTurnReady p b next)) :
      PublicSent p now a b m' (PublicAtTurn p isIp b) :=
    ran.weaken (fun _ h => h) fun next base _ h => ⟨h.1, h.2, by rw [base]; exact turn.medium⟩
  have folded : EgressTransportLinkDeviceLaws p.driver now p.tcp p.udp isIp (Since p now isIp start m) := {
    tcpStep := fun ran before => reached before fun _ at_ turn =>
      step turn (laws.tcpStep (after := ⟨_, _, _⟩) (medium at_ turn) ran _ at_ turn.synced turn.ready).first
    udpStep := fun ran before => reached before fun _ at_ turn =>
      step turn (laws.udpStep (after := ⟨_, _, _⟩) (medium at_ turn) ran _ at_ turn.synced turn.ready).first
    tcpWake := fun {a wake _} _ _ before => PublicSent.then before fun _ _ at_ turn =>
      .quiet (at_.tcpFacade_ran (next := { a.sockets.tcp with due_at := wake }) rfl
        ⟨turn.synced, turn.ready, turn.medium⟩)
    tcpDone := fun done before => PublicSent.then before fun _ _ at_ turn => by
      have host := public_egress_done_host done
      exact .quiet (at_.tcpFacade_ran host
        ⟨by unfold PublicSynced at *; rw [← turn.synced]; exact congrArg _ host, turn.ready, turn.medium⟩) }
  have whole := folded.turn (s' := after.ifaceState) (dev' := after.dev) (set' := after.sockets) run
    (history := []) (PublicSent.still at_ turn)
  obtain ⟨_, _, out, _⟩ := whole
  exact out

end Turn

#print axioms public_turn_sent

end StackGlue.Poll
