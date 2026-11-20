import TcpEngineRefines.View.Send
import TcpEngineRefines.View.Board
import TcpEngineSpec.ShellWitness
import TcpEngineSpec.Positions

/-! # The relation between the engine and the machine spec

`Rel W s a` says the translated engine `s` (`TcpConnection`) is the spec machine
state `a` (`TcpSpec.Shell`, `TcpEngineSpec/Shell.lean`) in the world `W`.
It is the one relation every step theorem of the engine keeps
(`Machines.Refines`). It is built from the views:

- `TcbRel` (`View/Tcb.lean`): every number and flag of `control.Tcb`;
- `WindowView` (below): the receive window as `ready`, `rcvNext`, `held`;
- `RangesView` and `SentView` (`View/Send.lean`): the retained text, the
  retransmission queue and the timestamp records;
- `BoardView` (`View/Board.lean`): the SACK scoreboard;
- the deferred segments, the retained SYN, both output queues, the choices,
  the capacities, the pair, `owed`, and the world's services.

`Rel` holds no `Wf` or `Fits`: those come with the machine's `Inv` in each
step theorem. It does hold the clock bound (`Body.clock`), because the
wake (`WakeRefines`) has the relation as its only premise. `Mid` is the relation in the middle of an
event: the spec TCB so far, the deferred segments the event released, and
the effects staged so far in `fx`. `Body` is what both share; E10's
`stale` is only in `Rel` (it fails in the middle of an event).

The receive window's held text is the spec's `held` up to order: the spec
does not fix the order of `held` (`Tcb.HeldWf` keeps its keys distinct),
and the engine reads it in window order (`heldList`).

The timestamp history (spec issue E10). The engine keeps one record per
queue entry, keyed by the entry's end. The spec keeps a list and drops
records at or below SND.UNA only at its next transmission with a found
entry end (`finishEffects`), so after SYN-SENT takes the ACK of its SYN the
SYN's record (key ISS + 1) stays until the first data or FIN is sent.
`SentView` relates the records above SND.UNA; `Rel.stale` says a record at
or below SND.UNA exists only while SND.UNA = SND.NXT, when no ACK can
advance SND.UNA, so `takeTimestampSample` never reads one. Between the
event's core and `finishEffects` that can fail (the first send after the
handshake moves SND.NXT before the prune), so it is a between-steps fact
only, recovered after `finishEffects` from `EStamp`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The receive window holds the spec's `ready`, `rcvNext` and `held`. -/
structure WindowView {N WORDS : Usize} (w : receive.Window N WORDS) (t : TcpSpec.Tcb) : Prop where
  shape : Shape w
  runs : RunsExact w
  /-- RFC 9293 sections 3.4 and 3.10.7.4: the peer's FIN takes the
  sequence number after its last data octet. RCV.NXT moves past it
  (`take_fin`, `TcpSpec.takeFin`) and the window's byte cursor does not. -/
  next : nextPos w + (if t.peerFin then 1 else 0) = t.rcvNext
  ready : readyList w = t.ready
  held : t.held.Perm (heldList w)

/-- The spec records the engine keeps: those above SND.UNA. -/
def liveStamps (t : TcpSpec.Tcb) : List (UInt32 × TcpSpec.Tick × Int) :=
  t.tsHistory.filter fun h => decide (t.sndUna < h.2.2)

/-- The send cursor: where the retained text from `base` ends in sequence
space. While the connection holds sequence space (RFC 9293 section 3.3.1)
the text, then our FIN once it is sent (`sendFin`, RFC 9293 section
3.10.4), ends where the unsent octets end. With no FIN sent the unsent
text starts at SND.NXT; once it is sent (no unsent text is left) the FIN
is the one position after the text. A SEND grows both sides by its
length, so the equation needs no fact about which states have sent a FIN. -/
def SendCursor (base : Int) (text : List UInt8) (t : TcpSpec.Tcb) : Prop :=
  TcpSpec.holdsSequence t.state = true →
    base + (text.length : Int) + (if t.finSeq.isSome then 1 else 0) =
      t.sndNext + (t.unsent.length : Int)

/-- With no FIN sent, the unsent text starts at SND.NXT. -/
theorem SendCursor.unsent_at {base : Int} {text : List UInt8} {t : TcpSpec.Tcb}
    (c : SendCursor base text t) (holds : TcpSpec.holdsSequence t.state = true)
    (fin : t.finSeq = none) : base + (text.length : Int) = t.sndNext + (t.unsent.length : Int) := by
  have h := c holds
  simp only [fin, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at h
  exact h

/-- With the FIN sent and no unsent text, it is the position after the text. -/
theorem SendCursor.fin_at {base : Int} {text : List UInt8} {t : TcpSpec.Tcb}
    (c : SendCursor base text t) (holds : TcpSpec.holdsSequence t.state = true) {f : Int}
    (fin : t.finSeq = some f) (empty : t.unsent = []) :
    base + (text.length : Int) + 1 = t.sndNext := by
  have h := c holds
  simp only [fin, Option.isSome_some, ↓reduceIte, empty, List.length_nil, Nat.cast_zero,
    add_zero] at h
  exact h

/-- The outstanding text lies from `base` on, one entry after another: a
SYN only first, a FIN only last (RFC 9293 sections 3.3.1 and 3.8.1). -/
def Packed : Int → List TcpSpec.Sent → Prop
  | _, [] => True
  | b, s :: rest => s.start + (if s.syn then 1 else 0) = b ∧ (rest ≠ [] → s.fin = false) ∧
      Packed (b + s.data.length) rest

/-- The shape of the send side on the retained text from `base`:
- `cursor`: where that text ends in sequence space (`SendCursor`);
- `packed`: the outstanding entries carry it from `base` on (`Packed`);
- `fin`: our FIN goes out only after a CLOSE and once every queued octet
  has (RFC 9293 sections 3.10.4 and 3.6, `sendFin`'s `finReady`), and a
  SEND is taken only before a CLOSE (`stepCore`'s `writable ∧
  ¬closeQueued`), so no unsent text follows a sent FIN;
- `quiet`: a state that holds no sequence space (CLOSED, LISTEN, the
  pending request) has sent no FIN. Every way into those states goes
  through `initial`, `flush` or `returnToListen`, which clear `finSeq`, or
  starts from one of them (passive OPEN, the request, `accept`, `takeFin`
  outside the synchronized states), and `sendFin` sends only from a
  synchronized state.
The cores keep it together (`SendShape.keep` for an edit of none of the
fields it reads). -/
structure SendShape (base : Int) (text : List UInt8) (t : TcpSpec.Tcb) : Prop where
  cursor : SendCursor base text t
  packed : Packed base t.outstanding
  fin : t.finSeq.isSome = true → t.closeQueued = true ∧ t.unsent = []
  quiet : TcpSpec.holdsSequence t.state = false → t.finSeq = none

/- Decision 1 (machine limits): the positions and sizes the event cores
compute with in 64-bit words are the spec's `TcpSpec.Positions`
(`TcpEngineSpec/Positions.lean`, audit D1). The cores read them as one
premise (`Rel.positions` at the event's start); a step keeps them by the
machine's margin (`TcpSpec.positions_step`, audit D2). -/
export TcpSpec (Positions)

/-- A payload whose length field counts exactly the octets its view shows:
true of every segment the engine builds (a range inside its buffer, or no
range). -/
def PayloadExact (view : B → Slice U8) (p : types.Payload B) : Prop :=
  (OctetsProofs.length (payloadOctets p)).val = (payload view p).length

/-- A segment before `decorate`: no SACK option yet. -/
def Raw (p : types.Segment B) : Prop :=
  p.options.sack_permitted = false ∧ p.options.sack_len.val = 0

/-- A segment as the engine builds it, before `finish_segment` decorates
it: its payload is exact and it carries no SACK option yet. Every staged
and every deferred segment is one (`Mid.staged`, `Body.deferredExact`). -/
def Built (view : B → Slice U8) (p : types.Segment B) : Prop :=
  PayloadExact view p.payload ∧ Raw p

/-- The engine's connection state, less its outputs, is the spec TCB `t`. -/
structure Body (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (t : TcpSpec.Tcb) : Prop where
  tcb : TcbRel s.tcb t
  window : WindowView s.window t
  /-- The retained text from `base`: the outstanding entries' text, then
  the `unsent` octets at its end, placed in sequence space by `SendShape`. -/
  send : ∃ (base : Int) (text : List UInt8), RangesView W s.ranges base text ∧
    SentView s.sent base text t.outstanding (liveStamps t) ∧
    s.unsent.val = t.unsent.length ∧ t.unsent = text.drop (text.length - s.unsent.val) ∧
    text = t.outstanding.flatMap (·.data) ++ t.unsent ∧ SendShape base text t
  /-- The gather ring is the send buffer, allocated once at setup
  (`Ranges::new(send_capacity)`) and never resized: a write the spec takes
  fits it even once every range slot is taken (Astra TCP-H1, 14:41). -/
  gather : s.ranges.gather.val.length = t.sendCapacity
  board : BoardView s.peer t
  deferredLen : s.deferred_len.val ≤ DEFER.val
  /-- While nothing is being released every deferred slot is filled. The
  release loop of `finish_effects` takes the slots one by one. -/
  deferredFull : s.releasing.val = 0 → ∀ o ∈ s.deferred.val.take s.deferred_len.val, o.isSome
  /-- The deferred segments of a reception batch. Once `hold_acks(false)`
  releases them (`releasing > 0`, in the middle of an event) the spec has
  moved them to the event's effects (`TcpSpec.holdAcks false`) and its list
  is empty; `Mid.released` relates them there. -/
  deferred : t.deferredSegments =
    if s.releasing.val = 0 then (taken s.deferred s.deferred_len).map (segment W.view) else []
  /-- Every deferred segment is as the engine built it. -/
  deferredExact : ∀ p ∈ taken s.deferred s.deferred_len, Built W.view p
  retained : t.retainedSyn = s.retained_syn.map (segment W.view)
  /-- The retained SYN's payload is exact (audit D6): a reset answering it
  reads its length (`reset_reply_spec`). -/
  retainedExact : ∀ x, s.retained_syn = some x → PayloadExact W.view x.payload
  /-- The retained SYN arrived clipped: its payload's range lies inside
  its buffer (`receive_data` reads it when the handshake
  completes). -/
  retainedFormed : ∀ x, s.retained_syn = some x → Formed W.view (payloadOctets x.payload)
  /-- RFC 9293 sections 3.7.1 and 3.9.2.1: the world's option costs. -/
  options : t.ipOptionOctets = W.optionOctets
  /-- `valid` makes the retransmission queue `SENT` entries long. -/
  sentCapacity : t.sentCapacity = SENT.val
  /-- Decision 1: the clock stays inside the domain. `time` stops it at
  `control::LAST` (`horizon - 1`) and the machine's `Clock` at the same
  place (`shell_bounded`). The wake reads it: a deadline stored as
  `min d 2^63` is due exactly when the spec's is (`stored_due`). -/
  clock : t.now < TcpSpec.horizon
  /-- `TcpConnection::new`'s storage check (`StorageOk`): the receive buffer fits the
  window's slots, so text the spec takes has a slot (Astra 21:07 must-fix 4). -/
  recvFits : t.receiveCapacity ≤ RECV.val
  /-- The same check: the scoreboard covers the send buffer and a SYN and a
  FIN, so the flight after a send has its bits (Astra 21:07 must-fix 4). -/
  sackFits : t.sendCapacity + 2 ≤ 64 * SACK_WORDS.val

/-- What does not change within a step: the pair, capacities, choices and
the world's services. -/
structure Frame (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell) : Prop where
  pair : a.engine.pair = W.pair
  ipCapacity : a.engine.ipCapacity = IPQ.val
  userCapacity : a.engine.userCapacity = USERQ.val
  batchReserve : a.engine.batchReserve = s.batch_reserve.val
  choice : choice s.choice = a.choice
  serves : W.Serves s.services
  /-- The receive window's size, checked by `TcpConnection::new` (`StorageOk`). -/
  recv : RECV.val < 2 ^ 32
  /-- The same check: every IP place has a deferred slot, so a batch's
  deferred segments fit (Astra 21:07 must-fix 4). -/
  deferFits : IPQ.val ≤ DEFER.val

/-- The two output queues hold the spec's, oldest first. -/
structure Outlets (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell) : Prop where
  ip : ∃ xs, QueueProofs.Holds s.ip xs ∧ a.engine.ipQueue = xs.map (ipOutput W.view W.pair)
  user : ∃ xs, QueueProofs.Holds s.user xs ∧ a.engine.userQueue = xs.map (notice W.view)

/-- What the engine keeps between events instead of reading it again: the
value `TcpConnection::refresh_cached` stored at the end of the last event is the
machine's, as of now. Only an event moves what each value reads, so the
values stay right between events: a pull from an outlet and the clock's
move leave them. -/
structure Cached (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell) : Prop where
  /-- `spent_cached` answers `Engine.Spent`, which the room checks read. -/
  spent : s.spent_cached = true ↔ a.engine.Spent

/-- The engine is the machine state `a`, between steps. -/
structure Rel (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell) : Prop where
  body : Body W s a.engine.tcb
  outlets : Outlets W s a
  frame : Frame W s a
  /-- Between steps nothing is staged and no range is being released. -/
  idle : s.fx_len.val = 0 ∧ s.releasing.val = 0
  owed : s.owed = a.owed
  /-- Spec issue E10, between steps: a record at or below SND.UNA exists
  only while SND.UNA = SND.NXT. It does not hold in the middle of an event
  (the spec prunes records only in `finishEffects`; `TcpSpec.Stamps.Pending`
  is the mid-event form), so `Mid` does not carry it. -/
  stale : ∀ h ∈ a.engine.tcb.tsHistory, h.2.2 ≤ a.engine.tcb.sndUna →
    a.engine.tcb.sndUna = a.engine.tcb.sndNext
  /-- Between steps the positions are inside the engine's 64-bit words. -/
  positions : Positions a.engine.tcb
  /-- Between steps the values the engine keeps are the machine's. -/
  cached : Cached s a

/-- The deferred segments `hold_acks(false)` has released, as spec effects
(their ACK and window already rewritten). -/
def releasedFx (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    List TcpSpec.Effect :=
  (taken s.deferred s.releasing).map (fun x => .segment (segment W.view x))

/-- The middle of a transition: `a` is the machine state before the event,
`t` the spec TCB so far, and the spec's effects so far (oldest first) are
`rel ++ fx`: `rel` the deferred segments the event released
(`TcpSpec.holdAcks false`, the first `releasing` deferred slots, which
`finish_effects` queues first), `fx` the effects staged in `fx` after
them. The queues are still `a`'s; the effects reach them at `enqueue`. -/
structure Mid (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell) (t : TcpSpec.Tcb) (rel fx : List TcpSpec.Effect) : Prop where
  body : Body W s t
  outlets : Outlets W s a
  frame : Frame W s a
  staged : s.fx_len.val ≤ 24 ∧ (∀ o ∈ s.fx.val.take s.fx_len.val, o.isSome) ∧
    fx = (taken s.fx s.fx_len).map (effect W.view) ∧
    ∀ p, rules.Fx.Segment p ∈ taken s.fx s.fx_len → Built W.view p
  /-- `hold_acks(false)` releases every deferred slot at once, all filled. -/
  releasing : s.releasing.val = 0 ∨
    (s.releasing.val = s.deferred_len.val ∧
      ∀ o ∈ s.deferred.val.take s.deferred_len.val, o.isSome)
  released : rel = releasedFx W s
  owed : s.owed = a.owed

/-- Between steps the spec's deferred segments are the engine's. -/
theorem Rel.deferred {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    (rel : Rel W s a) :
    a.engine.tcb.deferredSegments = (taken s.deferred s.deferred_len).map (segment W.view) := by
  have h := rel.body.deferred
  simp only [rel.idle.2, ↓reduceIte] at h
  exact h

/-! ## The machine over the engine's items -/

/-- The spec machine started at `start`, over the engine's items. -/
noncomputable def machine (W : World B S) (start : TcpSpec.Shell) :=
  (TcpSpec.shell W.source TcpSpec.engineReserve start).over
    (below W.view) (notice W.view) (command W.view) (ipOutput W.view W.pair)

/-- The relation over `machine`'s states (the spec state and its trace). -/
def RelOver (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell × Machines.Trace (types.Below B) (types.Notice B) (types.Command B)
      (types.IpOutput B)) : Prop :=
  Rel W s a.1

/-! ## The configured start -/

/-- The spec settings a configuration names (`TcpSpec.initial` reads these). -/
def specConfig (W : World B S) (sent : Nat) (c : Config) : TcpSpec.Tcb :=
  { nagle := c.nagle, overrideTimeout := c.override_timeout.val, r1 := c.r1.val,
    r2 := c.r2.map (·.val), r2Syn := c.r2_syn.val, reportDelivery := c.report_delivery,
    challengeLimit := c.challenge_limit.val, challengeInterval := c.challenge_interval.val,
    offeredScale := c.offered_scale.val, sendCapacity := c.send_capacity.val,
    sentCapacity := sent, receiveCapacity := c.receive_capacity.val,
    deliveryLimit := UInt64.ofNat c.delivery_limit.val, holdWindow := c.hold_window,
    localMss := c.local_mss.val, mmsR := c.mms_r.val, byteCounting := c.byte_counting,
    sendFraction := (c.send_fraction.1.val : Rat) / c.send_fraction.2.val,
    receiveFraction := (c.receive_fraction.1.val : Rat) / c.receive_fraction.2.val,
    timerSlack := c.timer_slack.val, ipv6 := c.ipv6, pathMtu := c.path_mtu.val,
    ipOptionOctets := W.optionOctets, timestampsEnabled := c.timestamps_enabled,
    scaleEnabled := c.scale_enabled, tsOffset := seq c.ts_offset, initialRto := c.initial_rto.val,
    rtt := { granularity := c.granularity.val, ceiling := c.ceiling.map (·.val) },
    ecnEnabled := c.ecn_enabled, ackMitigation := c.ack_mitigation,
    sackEnabled := c.sack_enabled, diffserv := byte c.diffserv, ttl := byte c.ttl,
    sourceRoute := c.source_route.map route, routeFromUser := c.route_from_user,
    reportErrors := c.report_errors, keepAlive := c.keep_alive, keepIdle := c.keep_idle.val,
    keepInterval := c.keep_interval.val, keepLimit := c.keep_limit.val }

/-- The engine's choices for a configuration (`TcpConnection::new`): the ACK delay
it was given, every other choice at the bound RFC 5681 allows. -/
def configChoice (c : Config) : TcpSpec.Choice :=
  { ackDelay := c.ack_delay.map (·.val) }

/-- The configured machine state: `initial` of the settings, the world's
pair, the capacities `IPQ` and `USERQ`, the configured batch reserve, and
the choices. -/
def startOf (W : World B S) (IPQ USERQ SENT : Usize) (c : Config) : TcpSpec.Shell where
  engine :=
    { pair := W.pair
      tcb := TcpSpec.initial (specConfig W SENT.val c) c.recovery
      ipCapacity := IPQ.val
      userCapacity := USERQ.val
      batchReserve := c.batch_reserve.val }
  choice := configChoice c

/-- The Rust choices `new` builds are the spec's `configChoice`. -/
theorem choice_new (c : Config) :
    choice { ack_delay := c.ack_delay, initial_window := none, loss_threshold := none,
               one_segment := none, restart_window := none, growth := none,
               slow_start_at_threshold := false, close_ok := false } = configChoice c := rfl

end TcpEngineRefines
