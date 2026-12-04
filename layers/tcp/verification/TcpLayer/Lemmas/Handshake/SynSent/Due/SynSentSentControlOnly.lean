import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_noop_event)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentDue

open TcpLayerArrive (ok_inj)

/-! # SYN-SENT arrival with a due timer (`TcpLayerTopHandshakeSynSentDue`)

Proves the `synSentDue` route of
`TcpLayerTopAssemblyDischarges.connected_synSent_live`
(`TcpLayerTopHandshakeSynSentFolded.connected_synSent_of_remainder`): when a
decoded unicast transport segment arrives for a `SYN-SENT` row whose `<SYN>` has
already been sent (`row.send.iss < row.send.max`) and whose timer is due at the
stepped arrival clock (`row.timers.wake ≤ (tcpHostForm ...).clock l now` with
`row.timers.wake < seq.FAR`), `Tcp.tick_row_for_take` runs first and the arrival
then continues on the ticked host.

Because `row.state = .SynSent` and `row.send.iss < row.send.max`,
`syn_una_iss_sync` gives `row.send.una < row.send.max`, so neither the
TIME-WAIT deadline nor the ECN-release / deferred-first-send timer branches can
fire, and an R2 timeout on a `SYN-SENT` row always closes the slot immediately
(never returning to `LISTEN` or `TIME-WAIT`). The four reachable branches of
`tick_row_for_take` leave slot `slot` in one of two states:

* **Closed** (`closed = true`): idle/user-timeout close or R2 active abort. A
  second `find_for` then dispatches either to the CLOSED-port path (room, RST,
  or full-ring offered) or to a redispatched listener (ignored, full-ring
  offered, ACK→RST, accepted SYN, or zero-MSS SYN→RST).
* **SynSent** (`closed = false`, calm tick or RTO backoff): slot `slot` stays
  `SYN-SENT` with `send.iss < send.max` and no timer due at `eff`, and
  dispatches through the quiet `SYN-SENT` partition (`QuietSynSentNonProcess`
  via `arrive_synSent_quiet_taken`, `QuietSynSentFullReset` via
  `arrive_synSent_full_reset`, and the open `SynSentProcessGuard` continuation).

All new proofs live here without editing existing modules.
-/

/-! ## Section 1: Taken arrival obligations and common helpers -/

/-- The taken (`Or.inl`) branch of `ArriveObl` for a `.Done` arrival: the
segment is accepted into the host history (`.below b`) rather than left offered. -/
def TakenArriveObl {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let m := tcpTakes mem
  let r := tcpHostForm config.receive_bytes key
  ∃ s' es, m.arrive s now b = ok (.Done, s') ∧
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

/-- Any non-RST segment targeting a `SYN-SENT` row whose `<SYN>` has been sent
satisfies `HostCalls.form.controlOnly` (branch 3 via
`earliestOutstanding.isSome = true`). -/
theorem synSent_sent_controlOnly {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have wf := (rows.slot_wf slot row selected).connected four
  have hdiff := wf.send_room
  obtain ⟨inc, last, matched, _⟩ := wf.matched
  have unaEqIss : row.send.una = row.send.iss :=
    (rows.syn_una_iss_sync slot row selected four).1 (Or.inl state)
  have unaLtMax : row.send.una.val < row.send.max.val := by rw [unaEqIss]; exact sent
  have eo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
    have h0 := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four (by rw [unaEqIss])
      (Nat.le_of_lt unaLtMax) (span_of_room hdiff)
    simpa only [unaLtMax, ↓reduceIte] using h0
  have eoSome : (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true := by
    unfold earliestRtoPosition
    change ((earliestOutstanding inc.agreed inc.proto).or _).isSome = true
    rw [eo]; rfl
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net
      decoded.fields.source_port decoded.fields.destination_port slot row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ :=
    TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  have pairEq := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := Result.ok_injective read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noReset] at nativeRst
  have noRstSpec : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (Result.ok_injective nativeRst).symm
  obtain ⟨input, readBelow, dataRead, _⟩ :=
    below_transport_eq h proto dg addr network data
  have parsed : parseHeader input.bytes = spec.header := by
    rw [dataRead]
    exact (TcpLayerTopCloseArriveCommon.received_netSwap wire).2.2.2.2.2.1.symm
  let nm := slotRecordId slot row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  rw [readBelow]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [parsed]; exact noRstSpec,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pairEq ▸ local_, pairEq ▸ remote,
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [localPort],
    by rw [parsed, ← pairEq, header]; unfold endsToPair; rw [remotePort],
    Or.inr (Or.inr (Or.inl eoSome))⟩)⟩

theorem matched_conn_ends_eq {B E : Type} {r1 r2 : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (h1 : TcpLayerTopHandshakeSpecs.MatchesPeerConn r1 net sp dp)
    (h2 : TcpLayerTopHandshakeSpecs.MatchesPeerConn r2 net sp dp) :
    r1.ends = r2.ends := by
  have toEnds : ∀ r : conn.Conn B E,
      TcpLayerTopHandshakeSpecs.MatchesPeerConn r net sp dp →
      ends_of net sp dp = ok r.ends := by
    intro r hm
    obtain ⟨_, hlp, hrp, hnet⟩ := hm
    apply TcpLayerTopCloseArriveCommon.ends_of_eq_row_ends _ hrp.symm hlp.symm
    cases rn : r.ends.network <;> cases net <;> simp only [rn, NetMatches] at hnet ⊢
    all_goals exact ⟨hnet.2.symm, hnet.1.symm⟩
  exact Result.ok_injective ((toEnds r1 h1).symm.trans (toEnds r2 h2))

/-- After an RTO backoff or calm tick that keeps a `SYN-SENT` row in `SYN-SENT`
at clock `eff`, no timer on the ticked row is due at `eff`. -/
theorem synSent_stay_not_due_of_timers {B E : Type} {current : conn.Conn B E} {eff : U64}
    (hwake : current.timers.wake.val = min current.timers.retransmit.val
      (min current.timers.ack.val (min current.timers.time_wait.val
        (min current.timers.persist.val current.timers.idle.val))))
    (hrt : current.timers.retransmit = seq.FAR ∨ eff.val < current.timers.retransmit.val)
    (hak : current.timers.ack = seq.FAR ∨ eff.val < current.timers.ack.val)
    (htw : current.timers.time_wait = seq.FAR)
    (hpe : current.timers.persist = seq.FAR ∨ eff.val < current.timers.persist.val)
    (hid : current.timers.idle = seq.FAR ∨ eff.val < current.timers.idle.val) :
    ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake < seq.FAR) := by
  rintro ⟨hle, hlt⟩
  have hlt' : current.timers.wake.val < seq.FAR.val := hlt
  have allGtOrFar : ∀ x : U64, (x = seq.FAR ∨ eff.val < x.val) → eff.val < x.val ∨ x.val = seq.FAR.val := by
    intro x hx
    rcases hx with rfl | hg
    · exact Or.inr rfl
    · exact Or.inl hg
  have c1 := allGtOrFar _ hrt
  have c2 := allGtOrFar _ hak
  have c3 : current.timers.time_wait.val = seq.FAR.val := congrArg UScalar.val htw
  have c4 := allGtOrFar _ hpe
  have c5 := allGtOrFar _ hid
  rw [hwake] at hle hlt'
  omega

/-! ## Section 2: Pure Aeneas `TcpRowsEquiv` transfer for open ticks (`closed = false`) -/

theorem rowsInv_of_rowsEquiv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hrows : RowsInv mem laws config key s cs l) :
    RowsInv mem laws config key s0 cs l := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcnt, hrow⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  have hown_iff : ∀ nm inc, ActiveRowOwns mem laws s0 l nm inc ↔ ActiveRowOwns mem laws s l nm inc := by
    intro nm inc; simp only [ActiveRowOwns, hslot_iff]
  exact
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt.trans h1, h2⟩
      gen_mono := fun i r g hs => hrows.gen_mono i r g ((hslot_iff i r).mp hs)
      cold_mask_sound := fun i r hs => hrows.cold_mask_sound i r ((hslot_iff i r).mp hs)
      live_no_reset := fun i r hs => hrows.live_no_reset i r ((hslot_iff i r).mp hs)
      live_no_close_report := fun i r hs => hrows.live_no_close_report i r ((hslot_iff i r).mp hs)
      est_fin_none := fun i r hs => hrows.est_fin_none i r ((hslot_iff i r).mp hs)
      est_recv_fin := fun i r hs => hrows.est_recv_fin i r ((hslot_iff i r).mp hs)
      rx_shift_eq := fun i r hs => hrows.rx_shift_eq i r ((hslot_iff i r).mp hs)
      retrans_limits_wf := fun i r hs => hrows.retrans_limits_wf i r ((hslot_iff i r).mp hs)
      syn_una_iss_sync := fun i r hs => hrows.syn_una_iss_sync i r ((hslot_iff i r).mp hs)
      ts_offset_sync := fun i r hs => hrows.ts_offset_sync i r ((hslot_iff i r).mp hs)
      receive_shift_sync := fun i r hs => hrows.receive_shift_sync i r ((hslot_iff i r).mp hs)
      pre_sync_clean := fun i r hs => hrows.pre_sync_clean i r ((hslot_iff i r).mp hs)
      send_max_le_buf := fun i r hs => hrows.send_max_le_buf i r ((hslot_iff i r).mp hs)
      reopen_no_syn_data := hrows.reopen_no_syn_data
      listen_start_clean := hrows.listen_start_clean
      all_syns_ws := hrows.all_syns_ws
      slot_wf := fun i r hs => hrows.slot_wf i r ((hslot_iff i r).mp hs)
      closed_inc_ended := fun nm hnm inc hinc hna =>
        hrows.closed_inc_ended nm hnm inc hinc (fun h => hna ((hown_iff nm inc).mpr h))
      unique_tcb := fun i j r1 r2 hne hs1 hs2 =>
        hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
      unique_listen := fun i j r1 r2 hne hs1 hs2 =>
        hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
      reopen_saved_sync := fun i r inc ha => hrows.reopen_saved_sync i r inc ((hact_iff i r inc).mp ha) }

theorem notBeforeInv_of_rowsEquiv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s0 s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hnb : NotBeforeInv mem laws s cs l) :
    NotBeforeInv mem laws s0 cs l := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hclk, hcnt, hrow⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  exact
    { rto_floor := fun i r inc ha => hnb.rto_floor i r inc ((hact_iff i r inc).mp ha)
      persist_floor := fun i r inc ha => hnb.persist_floor i r inc ((hact_iff i r inc).mp ha)
      persist_at_una := fun i r inc ha => by rw [hclk]; exact hnb.persist_at_una i r inc ((hact_iff i r inc).mp ha)
      time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc ((hact_iff i r inc).mp ha)
      time_wait_only := fun i r hs => hnb.time_wait_only i r ((hslot_iff i r).mp hs)
      user_timeout_valid := fun i r hs => hnb.user_timeout_valid i r ((hslot_iff i r).mp hs)
      idle_positive_and_eligible := fun i r hs => hnb.idle_positive_and_eligible i r ((hslot_iff i r).mp hs)
      idle_deadlines_exact := fun i r hs => hnb.idle_deadlines_exact i r ((hslot_iff i r).mp hs)
      rtt_min_floor := fun i r hs => hnb.rtt_min_floor i r ((hslot_iff i r).mp hs)
      timers_wake_eq := fun i r hs => hnb.timers_wake_eq i r ((hslot_iff i r).mp hs) }

theorem dueInv_of_rowsEquiv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s0 s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hdue : DueInv mem laws s cs l) :
    DueInv mem laws s0 cs l := by
  obtain ⟨_, _, _, _, _, _, _, hrep, _, _, _, hclk, hcnt, hrow⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  exact
    { owed_conn_replies := fun i r inc ha => hdue.owed_conn_replies i r inc ((hact_iff i r inc).mp ha)
      active_open_syn_due := fun i r inc ha => by
        rw [hclk]; exact hdue.active_open_syn_due i r inc ((hact_iff i r inc).mp ha)
      ack_deadline_armed := fun i r inc idx rx ha => by
        rw [hclk]; exact hdue.ack_deadline_armed i r inc idx rx ((hact_iff i r inc).mp ha)
      unacked_rto_armed := fun i r inc t0 ha => by
        rw [hclk]; exact hdue.unacked_rto_armed i r inc t0 ((hact_iff i r inc).mp ha)
      unacked_retransmit_armed := fun i r inc ha => by
        rw [hclk]; exact hdue.unacked_retransmit_armed i r inc ((hact_iff i r inc).mp ha)
      zwp_armed := fun i r inc b ha => by
        rw [hclk]; exact hdue.zwp_armed i r inc b ((hact_iff i r inc).mp ha)
      fin_queued_progress := fun i r inc ha => by
        rw [hclk]; exact hdue.fin_queued_progress i r inc ((hact_iff i r inc).mp ha)
      fin_queued_ready := fun i r inc ha => hdue.fin_queued_ready i r inc ((hact_iff i r inc).mp ha)
      unsent_progress := fun i r inc ha => by
        rw [hclk]; exact hdue.unsent_progress i r inc ((hact_iff i r inc).mp ha)
      pending_reset_tracked := fun i r hs => hdue.pending_reset_tracked i r ((hslot_iff i r).mp hs)
      pending_report_pullable := fun i r inc ha hnp => by
        rw [hrep]; exact hdue.pending_report_pullable i r inc ((hact_iff i r inc).mp ha) hnp }

theorem tcpRowsEquiv_symm {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {a b : Tcp M Bf Rn Rw Ow} (h : TcpRowsEquiv mem a b) : TcpRowsEquiv mem b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, fun j => (h.2.2.2.2.2.2.2.2.2.2.2.2.2 j).symm⟩

theorem tcpRowsEquiv_with_rows {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {a b : Tcp M Bf Rn Rw Ow} {rA rB : Rw} (h : TcpRowsEquiv mem a b)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count rA =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rB)
    (hrow : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row rA j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rB j) :
    TcpRowsEquiv mem { a with rows := rA } { b with rows := rB } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, hcnt, hrow⟩

theorem row_would_owe_reset_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b) (at_ : Usize) (sg : arrive.Seg) :
    Tcp.row_would_owe_reset mem a at_ sg = Tcp.row_would_owe_reset mem b at_ sg := by
  unfold Tcp.row_would_owe_reset
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 at_]

theorem listen_syn_would_owe_reset_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b) (at_ : Usize) (sg : arrive.Seg) (mss : Option U16) :
    Tcp.listen_syn_would_owe_reset mem a at_ sg mss =
      Tcp.listen_syn_would_owe_reset mem b at_ sg mss := by
  unfold Tcp.listen_syn_would_owe_reset
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 at_]

theorem has_listen_conflict_loop_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b)
    (at_ : Usize) (port : U16) (bound : conn.Bound) (count : Usize) :
    Tcp.has_listen_conflict_loop mem a.rows at_ port bound count 0#usize =
      Tcp.has_listen_conflict_loop mem b.rows at_ port bound count 0#usize := by
  have ha : ∀ j : Usize, ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row a.rows j = ok o := by
    intro j; obtain ⟨o, _, hr, _⟩ := laws.rows.1 a.rows j; exact ⟨o, hr⟩
  have hb : ∀ j : Usize, ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row b.rows j = ok o := by
    intro j; obtain ⟨o, _, hr, _⟩ := laws.rows.1 b.rows j; exact ⟨o, hr⟩
  obtain ⟨va, hva, hiffa⟩ := TcpLayerTopHandshakeSynRecvSettle.has_listen_conflict_loop_spec
    mem a.rows at_ port bound count ha count.val 0#usize (by omega)
  obtain ⟨vb, hvb, hiffb⟩ := TcpLayerTopHandshakeSynRecvSettle.has_listen_conflict_loop_spec
    mem b.rows at_ port bound count hb count.val 0#usize (by omega)
  rw [hva, hvb]
  congr 1
  have hiff : va = true ↔ vb = true := by
    rw [hiffa, hiffb]
    unfold TcpLayerTopHandshakeSynRecvSettle.ConflictFrom
    simp only [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2]
  cases va <;> cases vb <;> simp_all

/-- Quiet-row `tick_row_for_take` lemma for `after0` when `current` is quiet
at `eff` (`¬ (wake ≤ eff ∧ wake < FAR)` and `¬ (eff = FAR ∧ tw_at_far = true)`). -/
theorem tick_row_for_take_quiet_of_open {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {after after0 : Tcp M Bf Rn Rw Ow} {slot : Usize} {current : conn.Conn Bf Rn} {eff : U64}
    (hobs : TcpRowsEquiv mem after0 after)
    (hslot : SlotSome mem after slot current)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hneClosed : current.state ≠ .Closed)
    (hrep : current.reports.pending = true → after.reports_owed = true)
    (hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true) :
    ∃ after1, Tcp.tick_row_for_take mem after0 slot eff = ok (false, after1) ∧
      TcpRowsEquiv mem after1 after := by
  obtain ⟨ho, hos, hol, hk, ht, hp, hb, hre, hae, hdm, hda, hclk, hcnt0, hrow0⟩ := hobs
  obtain ⟨_, _, _, hread⟩ := hslot
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 after0.rows slot
  have hread0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after0.rows slot = ok (some current) :=
    (hrow0 slot).trans hread
  rw [hread0] at hrd
  obtain rfl := ok_inj hrd
  have hrun : TcpLayerTopTimersTickTake.TickRun
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      current eff current := by
    unfold TcpLayerTopTimersTickTake.TickRun
    have hnot : ¬ ((current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val) ∨
        (eff = seq.FAR ∧ current.incarnation.tw_at_far = true)) :=
      fun h0 => h0.elim hnotWake hnotFar
    simp only [hnot, ↓reduceIte]
    have hlt : ¬ eff > current.now := by rw [hnow]; exact Nat.lt_irrefl _
    simp only [hlt, ↓reduceIte]
  have hback : TcpLayerTopTimersTickTake.backToListen current.state current.state = false := by
    unfold TcpLayerTopTimersTickTake.backToListen
    cases current.state <;> rfl
  have hcl : TcpLayerTopTimersTickTake.stateClosed current.state = false := by
    cases hst : current.state <;> simp only [TcpLayerTopTimersTickTake.stateClosed]
    exact absurd hst hneClosed
  have htk := TcpLayerTopTimersTickTake.tick_row_for_take_spec mem after0 slot eff current current back hmut hrun
  simp only [hback, Bool.false_eq_true, ↓reduceIte, hcl] at htk
  refine ⟨TcpLayerTopTimersTickTake.raiseFlags current { after0 with rows := back (some current) },
    htk, ?_⟩
  obtain ⟨hcnt, hrow⟩ := laws.rows.2.1 after0.rows slot current back hmut current
  have hrep0 : (current.reports.pending || after0.reports_owed) = after.reports_owed := by
    rw [hre]
    cases hp : current.reports.pending
    · rfl
    · rw [hrep hp]; rfl
  have hadv0 : (current.retrans.negative_advice_owed || after0.advice_owed) = after.advice_owed := by
    rw [hae]
    cases ha : current.retrans.negative_advice_owed
    · rfl
    · rw [hadv ha]; rfl
  refine ⟨ho, hos, hol, hk, ht, hp, hb, hrep0, hadv0, hdm, hda, hclk, hcnt.trans hcnt0, fun j => ?_⟩
  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some current)) j = _
  rw [hrow j]
  split
  · rename_i heq; subst heq; exact hread.symm
  · exact hrow0 j

/-! ## Section 4: Four-branch Phase 4 due-tick dispatch for sent `SYN-SENT` rows -/

/-- Outcome of `tick_row_for_take` on a due sent `SYN-SENT` row at `eff`. -/
inductive SynSentDueTickOutcome {Bf Rn : Type} (row : conn.Conn Bf Rn) (eff : U64) :
    Bool → conn.Conn Bf Rn → Prop where
  | closed (current : conn.Conn Bf Rn) (hst : current.state = .Closed) :
      SynSentDueTickOutcome row eff true current
  | synSent (current : conn.Conn Bf Rn)
      (hst : current.state = .SynSent)
      (hnow : current.now = eff)
      (hsent : current.send.iss.val < current.send.max.val)
      (hends : current.ends = row.ends)
      (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake < seq.FAR))
      (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true)) :
      SynSentDueTickOutcome row eff false current

/-! ## Section 6: Case B — Post-tick open `SYN-SENT` row (`closed = false`) -/

private theorem lt32_iff (a b : UInt32) :
    TcpProtoSpec.lt32 a b = true ↔
      0 < (b.toNat + 4294967296 - a.toNat) % 4294967296 ∧
      (b.toNat + 4294967296 - a.toNat) % 4294967296 < 2147483648 := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hsub : (b - a).toNat = (b.toNat + 4294967296 - a.toNat) % 4294967296 := by
    rw [UInt32.toNat_sub]; omega
  rw [hsub]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem le32_iff (a b : UInt32) :
    TcpProtoSpec.le32 a b = true ↔
      (b.toNat + 4294967296 - a.toNat) % 4294967296 < 2147483648 := by
  unfold TcpProtoSpec.le32
  rw [Bool.or_eq_true, lt32_iff]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have heq : (a == b) = true ↔ a.toNat = b.toNat := by
    simp only [beq_iff_eq, UInt32.toNat_inj]
  rw [heq]
  omega

theorem bad_ack_iff (iss ak : Nat) (hge : 4294967296 ≤ iss) (hak : ak < 4294967296) :
    (lifted iss ak ≤ iss ∨ iss + 1 < lifted iss ak) ↔
      (TcpProtoSpec.le32 (UInt32.ofNat ak) (UInt32.ofNat iss) = true ∨
       TcpProtoSpec.lt32 (UInt32.ofNat (iss + 1)) (UInt32.ofNat ak) = true) := by
  rw [le32_iff, lt32_iff]
  have h1 : (UInt32.ofNat ak).toNat = ak := UInt32.toNat_ofNat_of_lt' (by simpa using hak)
  have h2 : (UInt32.ofNat iss).toNat = iss % 4294967296 := by simp
  have h3 : (UInt32.ofNat (iss + 1)).toNat = (iss + 1) % 4294967296 := by simp
  rw [h1, h2, h3]
  unfold lifted TcpLayerAcceptable.dist
  split <;> omega

#print axioms synSent_sent_controlOnly
end TcpLayerTopHandshakeSynSentDue
