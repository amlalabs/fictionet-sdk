import TcpEngineRefines.StartWitness
import TcpEngineRefines.WindowWitness
import TcpEngineRefines.View.TcbOf

/-! # `Rel` is inhabited by a live connection

Fable's round-10 finding 1 (round-11 finding 3): no `Rel W s a` had been
built, so every theorem over `Rel` rested on a premise with no known
inhabitant. `established_rel` builds one, for the world of any ISS source
and any connection (`plainWorld src pair`), at an ESTABLISHED connection
that uses every part of the relation:

- the receive window is the one the translated code builds
  (`WindowWitness.retain_retain_drain`: `Window::new`, two `retain`s, one
  `drain`): two octets ready and two held out of order;
- one retransmission-queue entry `[4294967396, 4294967400)` with text, carrying a
  timestamp record (RFC 7323 section 4), its four octets retained in the
  gather ring;
- one SACK range `[4294967398, 4294967400)` of the peer (RFC 2018), marked on the
  scoreboard;
- empty output queues from the translated `Queue::new`, and an empty timer
  table from the translated `TimerTable::new`.

The spec state is `tcbOf` of the engine TCB (`View/TcbOf.lean`), so
`TcbRel` comes from `tcbRel_tcbOf`, every line of it. The conclusion says
the state is ESTABLISHED with ready text, held text, one outstanding entry,
a live timestamp record and a current SACK range.

Fable's round-12 findings 1 and 2 and round-13 findings 2 and 3. The engine
has sizes and settings `new` accepts: `config` is the default configuration
with the witness TCB's buffers, batch reserve, no RTO ceiling, and neither
ECN nor window scaling offered, and `Accepts` holds for it at the engine's
sizes (two write ranges, 32 deferred segments for 32 IP places). The
machine's start for `config` (`startOf`) meets `init`, by `starts`. The spec
state has exactly `config`'s settings (`SameSettings`), meets `ValidConfig`,
and meets the invariant `Inv` of the machine that begins at that start
(`Wf`, `Fits`, `Sized engineReserve`, `Allowed`, the clock below the
horizon, the start's pair and delivery limit). The state is still built by
hand, not reached by a run: the timer table is empty while an entry is
outstanding. Its receive positions are the engine's at `RECEIVE_BASE`
(the window reset to 2^32 as `TcpConnection::new` does; spec RCV.NXT 2, engine
2^32 + 2). The reachable witness is `start_rel`
(`StartWitness.lean`); a live connection reached by a run comes with the
event cores (HANDOFF.md, the witness runs).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

namespace Witness

/-- The gather ring: four retained octets, then four free places. -/
def ring8 : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from [9#u8, 9#u8, 9#u8, 9#u8, 0#u8, 0#u8, 0#u8, 0#u8]
    (by simp only [List.length_cons, List.length_nil]; scalar_tac)

/-- No write range; the four octets `[4294967396, 4294967400)` in the gather ring. -/
def ranges8 : send.Ranges (Slice U8) 2#usize :=
  { slots := Array.repeat 2#usize none, head := 0#usize, len := 0#usize, skip := 0#usize,
    base := 4294967396#u64, bytes := 4#u64, gather := ring8, gather_head := 0#usize,
    gathered := 4#usize }

/-- The queue entry `[4294967396, 4294967400)`, sent once at time 5 with timestamp 77. -/
def entry : send.Sent :=
  { start := 4294967396#u64, len := 4#u64, syn := false, fin := false, psh := true,
    first_sent_at := 5#u64, sent_at := 5#u64, transmissions := 1#u64, timeout_sent := false,
    probe := false, probe_mtu := none, ts := some (77#u32, 5#u64) }

def ring1 : send.SentRing 1#usize :=
  { entries := Array.repeat 1#usize entry, head := 0#usize, len := 1#usize, text := 1#usize }

/-- Positions 4294967398 and 4294967399 marked: bits 38 and 39. -/
def board1 : send.Scoreboard 1#usize :=
  { words := alloc.vec.Vec.from [824633720832#u64]
      (by simp only [List.length_cons, List.length_nil]; scalar_tac),
    count := 2#u64 }

def cong0 : control.Congestion :=
  { cwnd := 4380#u64, ssthresh := 65535#u64, mss := 1460#u64, initial := 4380#u64,
    duplicate_acks := 0#u64, fast_recovery := false, timeout_recovery := false,
    limited_sent := 0#u64, limited_allowance := 0#u64, bytes_acked := 0#u64 }

def choice0 : control.Choice :=
  { ack_delay := none, initial_window := none, loss_threshold := none, one_segment := none,
    restart_window := none, growth := none, slow_start_at_threshold := false, close_ok := false }

/-- The engine TCB: ESTABLISHED, SND.UNA 4294967396, SND.NXT 4294967400, RCV.NXT at the
window's next position, timestamps and SACK on. -/
def tcb (tab : timers.TimerTable 8#usize 8#usize) : control.Tcb :=
  { snd_una := 4294967396#u64, snd_next := 4294967400#u64, rcv_next := 4294967298#u64, now := 10#u64,
    snd_window := 1000#u64, rcv_window := 62#u64, max_rcv_right := 4294967360#u64,
    last_ack_sent := 4294967298#u64, snd_wl1 := 4294967298#u64, snd_wl2 := 4294967396#u64,
    congestion := cong0,
    state := .Established, passive := false, scaling := false, timestamps_active := true,
    sack_peer := true, sack_reported := false, ecn_active := false, batch_pending := false,
    peer_fin := false,
    end_sent := false, close_queued := false, syn_retransmitted := false, send_scale := 0#u8,
    receive_scale := 0#u8, iss := 4294967395#u64, max_window := 1000#u64, peer_mss := some 1460#u16,
    snd_up := none, rcv_up := none, held_fin := none, fin_seq := none, delivered := 0#u64,
    last_sent_at := 5#u64, user_deadline := none, timers := tab, probe_interval := 1000#u64,
    unacked_bytes := 0#u64, unacked_segments := 0#u64, timing := none,
    challenge_start := 0#u64, challenge_count := 0#u64,
    rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
    rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
                    maximum := none },
    ceiling := none, ts_recent := some (55#u32, 9#u64), last_peer_timestamp := some 55#u32,
    ts_last_sent := 77#u32,
    ts_clock_start := 0#i128, echo_ce := false, cwr_pending := false,
    congestion_end := 4294967396#u64, ecn_blocked_until := none, sack_trigger := none,
    sack_history := Array.repeat 4#usize (0#u64, 0#u64), sack_history_len := 0#usize,
    keep_probes := 0#u64, last_received := 10#u64, quiet_until := none, source_route := none,
    nagle := true, hold_window := false, keep_alive := false, report_errors := true,
    report_delivery := true, route_from_user := false, byte_counting := false, ipv6 := false,
    scale_enabled := false, timestamps_enabled := true, ecn_enabled := false,
    sack_enabled := true, ack_mitigation := false, diffserv := 0#u8, ttl := 64#u8,
    offered_scale := 0#u8, override_timeout := 200#u64, r1 := 3#u64, r2 := some 300000#u64,
    r2_syn := 300000#u64, challenge_limit := 10#u64, challenge_interval := 5000#u64,
    send_capacity := 8#u64, receive_capacity := 64#u64, delivery_limit := 16384#u64,
    local_mss := 1460#u64, mms_r := 1480#u64, send_fraction := (1#u64, 2#u64),
    receive_fraction := (1#u64, 2#u64), timer_slack := 100#u64, initial_rto := 1000#u64,
    path_mtu := 1500#u64, ts_offset := 0#u32, keep_idle := 7200000#u64,
    keep_interval := 75000#u64, keep_limit := 9#u64 }

/-- The spec's queue entry. -/
def sentSpec : TcpSpec.Sent :=
  { start := 4294967396, psh := true, data := List.replicate 4 (octet 9#u8), firstSentAt := 5,
    sentAt := 5, transmissions := 1 }

/-- The spec fields `TcbRel` does not relate: the window's text, the queue,
the timestamp record, the SACK range. -/
def base {B S : Type} (W : World B S) (w : receive.Window 64#usize 1#usize) : TcpSpec.Tcb :=
  { unsent := [], outstanding := [sentSpec], held := heldList w, ready := readyList w,
    tsHistory := [(seq 77#u32, 5, 4294967400)], peerSacks := [(4294967398, 4294967400)], sentCapacity := 1,
    ipOptionOctets := W.optionOctets, deferredSegments := [], retainedSyn := none }

abbrev Engine :=
  TcpConnection (Slice U8) Unit 2#usize 1#usize 1#usize 64#usize 1#usize 32#usize 32#usize 32#usize

def engine (tab : timers.TimerTable 8#usize 8#usize) (w : receive.Window 64#usize 1#usize)
    (ip : queue.Queue (types.IpOutput (Slice U8)) 32#usize)
    (user : queue.Queue (types.Notice (Slice U8)) 32#usize) : Engine :=
  { tcb := tcb tab, unsent := 0#u64, sent := ring1, ranges := ranges8, window := w,
    peer := board1, ip := ip, user := user, fx := Array.repeat 24#usize none, fx_len := 0#usize,
    deferred := Array.repeat 32#usize none, deferred_len := 0#usize, releasing := 0#usize,
    retained_syn := none, services := (), choice := choice0, batch_reserve := 0#usize,
    owed := false, spent_cached := false }

def shell {B S : Type} (W : World B S) (tab : timers.TimerTable 8#usize 8#usize)
    (w : receive.Window 64#usize 1#usize) : TcpSpec.Shell :=
  { engine := { pair := W.pair, tcb := tcbOf (base W w) (tcb tab), ipCapacity := 32,
                userCapacity := 32, batchReserve := 0 },
    choice := choice choice0 }

set_option maxRecDepth 100000 in
theorem board_bits : ∀ i, i < 64 → bitOf [824633720832#u64] i = true → i = 38 ∨ i = 39 := by
  decide

set_option maxRecDepth 100000 in
theorem board_count :
    ((List.range 64).filter fun i => bitOf [824633720832#u64] i).length = 2 := by
  decide

/-! ## Each view, on its own -/

theorem rangesText8 (v : Slice U8 → Slice U8) : rangesText v ranges8 = [] := by
  simp [rangesText, liveSlots, ranges8]

theorem gatherText8 : gatherText ranges8 = List.replicate 4 (octet 9#u8) := by
  decide

theorem ranges8_view {S : Type} (W : World (Slice U8) S) :
    RangesView W ranges8 4294967396 (gatherText ranges8) where
  head := by decide
  len := by decide
  present := by simp [liveSlots, ranges8]
  skip := Or.inl rfl
  formed := by simp [liveSlots, ranges8]
  gatherHead := by decide
  gathered := by decide
  base := rfl
  bytes := by rw [gatherText8]; rfl
  text := by rw [rangesText8]; rfl

theorem ringEntries1 : ringEntries ring1 = [entry] :=
  rfl

theorem sent_view (live : List (UInt32 × TcpSpec.Tick × Int))
    (hl : live = [(seq 77#u32, 5, 4294967400)]) :
    SentView ring1 4294967396 (gatherText ranges8) [sentSpec] live where
  head := by decide
  len := by decide
  entries := by
    rw [ringEntries1]
    refine List.Forall₂.cons ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      List.Forall₂.nil
    · rw [gatherText8]; decide
    · decide
  texts := by rw [ringEntries1]; decide
  stamps := by
    intro h
    subst hl
    rw [ringEntries1]
    simp only [List.mem_singleton, exists_eq_left, entry, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨77#u32, 5#u64, ⟨rfl, rfl⟩, by decide⟩
    · rintro ⟨v, sent, ⟨rfl, rfl⟩, rfl⟩; decide
  keyed := by subst hl; simp

theorem board_view (t : TcpSpec.Tcb) (una : t.sndUna = 4294967396) (nxt : t.sndNext = 4294967400)
    (sacks : t.peerSacks = [(4294967398, 4294967400)]) : BoardView board1 t where
  words := by decide
  span := by rw [una, nxt]; decide
  una := by rw [una]; decide
  marked := by
    intro p lo hi
    have cb : TcpSpec.currentBoard t = [(4294967398, 4294967400)] := by
      simp [TcpSpec.currentBoard, una, nxt, sacks]
    rw [cb]
    rw [una] at lo
    rw [nxt] at hi
    have : p = 4294967396 ∨ p = 4294967397 ∨ p = 4294967398 ∨ p = 4294967399 := by omega
    simp only [covered, List.mem_singleton, exists_eq_left]
    rcases this with rfl | rfl | rfl | rfl <;> decide
  clear := by
    intro i hi h
    rcases board_bits i hi h with rfl | rfl
    · exact ⟨4294967398, by rw [una]; decide, by rw [nxt]; decide, rfl⟩
    · exact ⟨4294967399, by rw [una]; decide, by rw [nxt]; decide, rfl⟩
  count := board_count.symm

theorem heldFrom_skip {n : Nat} {l : List U64} {bytes : List U8} {base k : Nat}
    (h : bitOf l (base % n) = false) :
    heldFrom n l bytes base (k + 1) = heldFrom n l bytes (base + 1) k := by
  simp [heldFrom, h]

theorem heldFrom_hit {n : Nat} {l : List U64} {bytes : List U8} {base k : Nat}
    (h : bitOf l (base % n) = true) : heldFrom n l bytes base (k + 1) ≠ [] := by
  simp [heldFrom, h]

/-- The settings of the witness TCB: the default settings with an eight-octet
send buffer, a 64-octet receive buffer, no batch reserve, no RTO ceiling, and
neither ECN nor window scaling offered. -/
def config : Config :=
  { defaultConfig with
      send_capacity := 8#u64
      receive_capacity := 64#u64
      batch_reserve := 0#usize
      ceiling := none
      ecn_enabled := false
      scale_enabled := false
      offered_scale := 0#u8 }

/-- The engine sizes of `Witness.Engine`. -/
abbrev witnessSizes : Storage :=
  sizes 0#u64 2#usize 1#usize 1#usize 64#usize 1#usize 32#usize 32#usize 32#usize

/-- `valid` accepts `config` at the witness's sizes. -/
theorem config_accepted : RetriesOk config ∧ SettingsOk config ∧
    SegmentsOk config witnessSizes.option_octets.val ∧ StorageOk config witnessSizes := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [RetriesOk, config, defaultConfig, rttOfConfig]
    decide
  · simp only [SettingsOk, config, defaultConfig]
    decide
  · simp only [SegmentsOk, config, defaultConfig, witnessSizes, sizes]
    decide
  · simp only [StorageOk, config, defaultConfig, witnessSizes, sizes]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    show (8 : Nat) ≤ Usize.max
    scalar_tac

/-- `new` accepts `config` at the witness's sizes, in the world of any ISS
source and pair. -/
theorem config_accepts (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    Accepts (plainWorld src pair) 2#usize 1#usize 1#usize 64#usize 1#usize 32#usize 32#usize
      32#usize config :=
  (config_iff (plainWorld src pair) 32#usize 32#usize 1#usize config witnessSizes rfl rfl rfl
    rfl).mp config_accepted

/-- The held positions do not depend on the octets. -/
theorem heldFrom_fst (n : Nat) (l : List U64) (bytes : List U8) :
    ∀ k base, (heldFrom n l bytes base k).map Prod.fst = (heldFrom n l [] base k).map Prod.fst
  | 0, _ => rfl
  | k + 1, base => by
    by_cases h : bitOf l (base % n) = true <;>
      simp [heldFrom, h, heldFrom_fst n l bytes k (base + 1)]

set_option maxRecDepth 100000 in
/-- The window holds positions 4 and 5 out of order. -/
theorem held_keys : (heldFrom 64 [48#u64] [] 4294967298 62).map Prod.fst = [4, 5] := by
  decide

end Witness

/-- `t` has the settings of `u`: every field `TcpSpec.initial` copies from
the configuration (RFC 9293 section 3.9.1.1's OPEN parameters and the
others the spec names), and the RTO's granularity and ceiling. -/
structure SameSettings (t u : TcpSpec.Tcb) : Prop where
  nagle : t.nagle = u.nagle
  overrideTimeout : t.overrideTimeout = u.overrideTimeout
  r1 : t.r1 = u.r1
  r2 : t.r2 = u.r2
  r2Syn : t.r2Syn = u.r2Syn
  reportDelivery : t.reportDelivery = u.reportDelivery
  challengeLimit : t.challengeLimit = u.challengeLimit
  challengeInterval : t.challengeInterval = u.challengeInterval
  offeredScale : t.offeredScale = u.offeredScale
  sendCapacity : t.sendCapacity = u.sendCapacity
  sentCapacity : t.sentCapacity = u.sentCapacity
  receiveCapacity : t.receiveCapacity = u.receiveCapacity
  deliveryLimit : t.deliveryLimit = u.deliveryLimit
  localMss : t.localMss = u.localMss
  mmsR : t.mmsR = u.mmsR
  byteCounting : t.byteCounting = u.byteCounting
  sendFraction : t.sendFraction = u.sendFraction
  receiveFraction : t.receiveFraction = u.receiveFraction
  timerSlack : t.timerSlack = u.timerSlack
  ipv6 : t.ipv6 = u.ipv6
  pathMtu : t.pathMtu = u.pathMtu
  ipOptionOctets : t.ipOptionOctets = u.ipOptionOctets
  timestampsEnabled : t.timestampsEnabled = u.timestampsEnabled
  scaleEnabled : t.scaleEnabled = u.scaleEnabled
  tsOffset : t.tsOffset = u.tsOffset
  initialRto : t.initialRto = u.initialRto
  granularity : t.rtt.granularity = u.rtt.granularity
  ceiling : t.rtt.ceiling = u.rtt.ceiling
  ecnEnabled : t.ecnEnabled = u.ecnEnabled
  ackMitigation : t.ackMitigation = u.ackMitigation
  sackEnabled : t.sackEnabled = u.sackEnabled
  diffserv : t.diffserv = u.diffserv
  ttl : t.ttl = u.ttl
  sourceRoute : t.sourceRoute = u.sourceRoute
  routeFromUser : t.routeFromUser = u.routeFromUser
  reportErrors : t.reportErrors = u.reportErrors
  holdWindow : t.holdWindow = u.holdWindow
  keepAlive : t.keepAlive = u.keepAlive
  keepIdle : t.keepIdle = u.keepIdle
  keepInterval : t.keepInterval = u.keepInterval
  keepLimit : t.keepLimit = u.keepLimit

/-- `ValidConfig` reads only the settings and the RTT state. -/
theorem SameSettings.validConfig {t u : TcpSpec.Tcb} (h : SameSettings t u) (rtt : t.rtt = u.rtt)
    (v : TcpSpec.ValidConfig u) : TcpSpec.ValidConfig t := by
  unfold TcpSpec.ValidConfig TcpSpec.Tcb.ipOptionBytes
  rw [rtt, h.r1, h.r2, h.r2Syn, h.overrideTimeout, h.challengeLimit, h.challengeInterval,
    h.offeredScale, h.localMss, h.mmsR, h.sendFraction, h.receiveFraction, h.timerSlack,
    h.ipOptionOctets, h.sourceRoute, h.pathMtu, h.initialRto, h.keepIdle, h.keepInterval,
    h.keepLimit, h.deliveryLimit, h.sentCapacity, h.diffserv]
  exact v

open Witness

/-- E10 and the send-side invariant at the witness state (part of the
machine's `Inv`): the one record, `(77, 5, 4294967400)`, is above SND.UNA = 4294967396 and
is the end of the one entry `[4294967396, 4294967400)`; the queue chains from SND.UNA to
SND.NXT; the SACK range `[4294967398, 4294967400)` lies in the flight. -/
theorem witness_estamp {B S : Type} (W : World B S) (tab : timers.TimerTable 8#usize 8#usize)
    (w : receive.Window 64#usize 1#usize) : TcpSpec.EStamp (shell W tab w).engine := by
  refine ⟨⟨?_, fun old h => by cases h⟩, (shell W tab w).engine.tcb.sendCapacity, 0, ?_,
    fun old h => by cases h⟩
  · refine ⟨?_, Or.inl ?_, ?_, ?_⟩ <;>
      simp [TcpSpec.Stamps.kv, TcpSpec.Stamps.Keyed, TcpSpec.Stamps.High, TcpSpec.Stamps.Ends,
        shell, tcbOf, base, tcb, sentSpec, TcpSpec.Sent.length, state]
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [TcpSpec.SendReach.view, TcpSpec.SendReach.Chain, TcpSpec.SendReach.dataCells,
        TcpSpec.SendReach.synCount, TcpSpec.SendReach.finCount, TcpSpec.holdsSequence, shell,
        tcbOf, base, tcb, sentSpec, TcpSpec.Sent.length, state]

/-- `Rel` holds between a translated engine and a machine state: an
ESTABLISHED connection with ready and held text, one outstanding entry with
a live timestamp record, and a current SACK range, in the world of any ISS
source and any connection. The engine's sizes and settings are a
configuration `c` that `new` accepts (`Accepts`), the machine's start for
`c` meets `init`, the state has exactly `c`'s settings and meets
`ValidConfig`, and it meets the invariant of the machine that begins at
that start. -/
theorem established_rel (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    ∃ (c : Config) (s : Witness.Engine) (a : TcpSpec.Shell),
      Accepts (plainWorld src pair) 2#usize 1#usize 1#usize 64#usize 1#usize 32#usize 32#usize
        32#usize c ∧
      (TcpSpec.shell src TcpSpec.engineReserve
        (startOf (plainWorld src pair) 32#usize 32#usize 1#usize c)).init
        (startOf (plainWorld src pair) 32#usize 32#usize 1#usize c) ∧
      Rel (plainWorld src pair) s a ∧ a.engine.tcb.state = .established ∧
      a.engine.tcb.ready ≠ [] ∧ a.engine.tcb.held ≠ [] ∧ a.engine.tcb.outstanding.length = 1 ∧
      liveStamps a.engine.tcb ≠ [] ∧ TcpSpec.currentBoard a.engine.tcb ≠ [] ∧
      c.send_capacity = s.tcb.send_capacity ∧ c.receive_capacity = s.tcb.receive_capacity ∧
      c.batch_reserve = s.batch_reserve ∧
      SameSettings a.engine.tcb
        (startOf (plainWorld src pair) 32#usize 32#usize 1#usize c).engine.tcb ∧
      TcpSpec.ValidConfig a.engine.tcb ∧
      (TcpSpec.shell src TcpSpec.engineReserve
        (startOf (plainWorld src pair) 32#usize 32#usize 1#usize c)).Inv a := by
  obtain ⟨tab, -, len0, slots⟩ := TimersProofs.new_spec 8#usize 8#usize
  have table := (TimersProofs.inv_of_empty len0 slots).1
  have rows : ∀ r, TimersProofs.specDeadline tab r = none := by
    intro r
    unfold TimersProofs.specDeadline
    rw [len0]
    simp
  obtain ⟨w0, wr, w1, w2, w3, t, -, -, -, -, -, -, -, -, -, ready3, -, sh3, re3, start3, held3⟩ :=
    retain_retain_drain
  obtain ⟨ipq, -, hip⟩ := QueueProofs.new_spec (types.IpOutput (Slice U8)) 32#usize
  obtain ⟨userq, -, huser⟩ := QueueProofs.new_spec (types.Notice (Slice U8)) 32#usize
  let W := plainWorld src pair
  have ok : TcbOk (tcb tab) :=
    { userDeadline := fun x h => by cases h
      ecnBlocked := fun x h => by cases h
      quietUntil := fun x h => by cases h
      rows := fun r x h => by
        unfold row at h
        rw [show (tcb tab).timers = tab from rfl, rows r] at h
        cases h
      probeInterval := by simp [tcb, far]
      table := table
      rtt := by
        refine ⟨?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
        · simp [RttProofs.config, tcb, RttSpec.Tcp.Config.Valid]
        · simp [RttProofs.tcp, tcb, RttSpec.FiniteTcp.State.Bounded, RttSpec.clockLimit]
        · simp [rttOf, tcb, RttSpec.clockLimit]
        · simp [rttOf, tcb]
        · rfl
      rttInitial := rfl
      sackHistoryLen := by simp [tcb]
      tsClockRange := by simp [tcb]
      sendFraction := by simp [tcb]
      receiveFraction := by simp [tcb] }
  have live : liveStamps (shell W tab w3).engine.tcb = [(seq 77#u32, 5, 4294967400)] := by
    simp [liveStamps, shell, tcbOf, base, tcb]
  have board : TcpSpec.currentBoard (shell W tab w3).engine.tcb = [(4294967398, 4294967400)] := by
    simp [TcpSpec.currentBoard, shell, tcbOf, base, tcb]
  have rel : Rel W (engine tab w3 ipq userq) (shell W tab w3) :=
    { body :=
        { tcb := tcbRel_tcbOf _ ok
          window := by
            refine ⟨sh3, re3, ?_, rfl, List.Perm.refl _⟩
            show nextPos w3 + (if false = true then 1 else 0) = rposOf 4294967298#u64
            simp only [nextPos, rposOf, start3, ready3, Bool.false_eq_true, ↓reduceIte, add_zero]
            rfl
          send := ⟨4294967396, gatherText ranges8, ranges8_view W, sent_view _ live, rfl,
            by rw [gatherText8]; rfl, by rw [gatherText8]; rfl,
            ⟨fun _ => by rw [gatherText8]; rfl, by simp [Packed, shell, tcbOf, base, sentSpec],
              by simp [shell, tcbOf, tcb],
              by simp [shell, tcbOf, tcb, state, TcpSpec.holdsSequence]⟩⟩
          gather := by show (alloc.vec.Vec.val ring8).length = (8#u64 : U64).val; decide
          board := board_view _ rfl rfl rfl
          deferredLen := by show (0#usize : Usize).val ≤ (32#usize : Usize).val; decide
          deferredFull := by intro _ o ho; simp [engine] at ho
          deferred := rfl
          deferredExact := fun _ h => by cases h
          retained := rfl
          retainedExact := fun _ h => by cases h
          retainedFormed := fun _ h => by cases h
          options := rfl
          sentCapacity := rfl
          recvFits := by simp [shell, tcbOf, tcb]
          sackFits := by simp [shell, tcbOf, tcb]
          clock := by simp [shell, tcbOf, tcb, TcpSpec.horizon] }
      outlets := ⟨⟨[], hip, rfl⟩, ⟨[], huser, rfl⟩⟩
      frame := ⟨rfl, rfl, rfl, rfl, rfl, trivial, by decide, by decide⟩
      idle := ⟨rfl, rfl⟩
      owed := rfl
      stale := by
        intro h hh le
        simp only [shell, tcbOf, base, List.mem_singleton] at hh
        subst hh
        simp [shell, tcbOf, tcb] at le
      positions := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [shell, tcbOf, base, tcb, rposOf, TcpSpec.honoredWindow, TcpSpec.largestWindow]
      cached := ⟨by
        show false = true ↔ _
        simp [TcpSpec.Engine.Spent, shell, tcbOf, base, tcb, cong, cong0, sentSpec, rposOf,
          TcpSpec.horizon]⟩ }
  have keys : (heldList w3).map Prod.fst = [4, 5] := by
    simp only [heldList, start3, ready3, held3]
    show (heldFrom 64 [48#u64] w3.bytes.val 4294967298 62).map Prod.fst = _
    rw [heldFrom_fst]
    exact held_keys
  have readyLen : (readyList w3).length = 2 := by simp [readyList, ready3]
  let start := startOf W 32#usize 32#usize 1#usize Witness.config
  have acc := config_accepts src pair
  have init : (TcpSpec.shell src TcpSpec.engineReserve start).init start := by
    obtain ⟨_, -, -, h⟩ :=
      (starts W 2#usize 1#usize 1#usize 64#usize 1#usize 32#usize 32#usize 32#usize Witness.config
        () trivial).1 acc
    exact h
  have same : SameSettings (shell W tab w3).engine.tcb start.engine.tcb :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  have rttEq : (shell W tab w3).engine.tcb.rtt = start.engine.tcb.rtt := by
    simp [shell, tcbOf, rttOf, tcb, start, startOf, TcpSpec.initial, specConfig, Witness.config,
      defaultConfig]
  have valid : TcpSpec.ValidConfig (shell W tab w3).engine.tcb := same.validConfig rttEq acc.1
  have inv : (TcpSpec.shell src TcpSpec.engineReserve start).Inv (shell W tab w3) := by
    have tcbEq : (shell W tab w3).engine.tcb = tcbOf (base W w3) (tcb tab) := rfl
    refine ⟨⟨?wf, (fun old h => by cases h)⟩, ?fits, ?sized, ?allowed, rfl, rfl, rfl, rfl, ?now,
      rfl, rfl, (by simp [shell]), (by simp [shell]), witness_estamp W tab w3, ?carried,
      ?limits, ?within, ?sendSize, ?receiveSize, ?words⟩
    case sendSize => simp [shell, tcbOf, base, tcb]
    case receiveSize => simp [shell, tcbOf, base, tcb]
    case words =>
      norm_num [TcpSpec.Tcb.WordsNear, TcpSpec.Tcb.WordsBelow, shell, tcbOf, base, tcb, cong, cong0,
        sentSpec]
    case limits =>
      constructor <;> simp [shell, tcbOf, base, tcb, rposOf, TcpSpec.largestWindow]
    case within =>
      norm_num [TcpSpec.Tcb.Within, TcpSpec.horizon, shell, tcbOf, base, tcb, rposOf]
    case fits => simp [TcpSpec.Engine.Fits, shell, tcbOf, base, tcb]
    case sized => simp [TcpSpec.Engine.Sized, TcpSpec.engineReserve, shell]
    case allowed =>
      intro d h
      simp [shell, choice, choice0] at h
    case now => simp [tcbEq, tcbOf, tcb, TcpSpec.horizon]
    case carried =>
      rw [tcbEq]
      refine ⟨fun h => by simp [tcbOf, tcb] at h, ⟨by simp [tcbOf, base, tcb, rposOf],
        fun _ => by simp [tcbOf, tcb]⟩, by simp [tcbOf, tcb], by simp [tcbOf, tcb],
        by simp [TcpSpec.Tcb.IssBelow, tcbOf, tcb, state, TcpSpec.holdsSequence],
        by simp [TcpSpec.Tcb.SackSafe, TcpSpec.Tcb.HistOk, TcpSpec.Tcb.DeferredNoSack,
          tcbOf, base, tcb],
        by simp [TcpSpec.Tcb.DeferredMore, tcbOf, base, tcb],
        by simp [TcpSpec.Tcb.ScaleWord, tcbOf, base, tcb],
        by simp [TcpSpec.Tcb.SynText, tcbOf, base, tcb, state],
        by simp [TcpSpec.Tcb.PendingSyn, tcbOf, base, tcb, state],
        by simp [tcbOf, base, tcb], by simp [tcbOf, base, tcb, sentSpec],
        by simp [TcpSpec.Tcb.SendFacts, TcpSpec.Tcb.SendOut, TcpSpec.Tcb.MssWord,
          TcpSpec.Tcb.TextShort, TcpSpec.Tcb.SendHigh, TcpSpec.Tcb.AllowanceWord, TcpSpec.Tcb.SentOrder,
          TcpSpec.Tcb.UpQueued, TcpSpec.beforeEstablished,
          TcpSpec.Scoreboard.Sep, tcbOf, base, tcb, sentSpec, state, cong, cong0]⟩
    case wf =>
      rw [tcbEq]
      refine ⟨⟨(by simp [tcbOf, base]), (by simp [tcbOf, base])⟩,
        ⟨(by simp [tcbOf, tcb]), ?seq, (fun _ => by simp [tcbOf, tcb])⟩,
        ⟨(by simp [tcbOf, tcb]), ?honored, ?fitsW, ?held⟩,
        (fun h => by simp [tcbOf, tcb, state, TcpSpec.beforeEstablished] at h),
        (fun h => by simp [tcbOf, tcb, state] at h)⟩
      case seq =>
        intro e he
        simp only [tcbOf, base, List.mem_singleton] at he
        subst he
        simp [tcbOf, tcb, sentSpec, TcpSpec.Sent.length]
      case honored =>
        simp [TcpSpec.honoredWindow, tcbOf, tcb, rposOf, TcpSpec.largestWindow]
      case fitsW =>
        simp only [TcpSpec.Tcb.WindowFits, TcpSpec.honoredWindow, tcbOf, base, tcb, rposOf]
        rw [readyLen]
        simp
      case held =>
        refine ⟨?_, (fun e he => ?_), (fun f h => by simp [tcbOf, tcb] at h)⟩
        · show ((heldList w3).map Prod.fst).Nodup
          rw [keys]
          decide
        · have hk : e.1 ∈ (heldList w3).map Prod.fst := List.mem_map_of_mem he
          rw [keys] at hk
          simp only [TcpSpec.honoredWindow, tcbOf, base, tcb, rposOf]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with h | h <;> rw [h] <;> simp
  refine ⟨Witness.config, engine tab w3 ipq userq, shell W tab w3, acc, init, rel, rfl, ?_, ?_,
    rfl, ?_, ?_, rfl, rfl, rfl, same, valid, inv⟩
  · show readyList w3 ≠ []
    simp [readyList, ready3]
  · show heldList w3 ≠ []
    simp only [heldList, start3, ready3, held3]
    show heldFrom 64 [48#u64] w3.bytes.val 4294967298 (61 + 1) ≠ []
    rw [heldFrom_skip (by decide), show (61 : Nat) = 60 + 1 from rfl, heldFrom_skip (by decide),
      show (60 : Nat) = 59 + 1 from rfl]
    exact heldFrom_hit (by decide)
  · rw [live]; simp
  · rw [board]; simp

#print axioms established_rel

end TcpEngineRefines
