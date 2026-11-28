import TcpLayerTopHandshakeSynSentFolded
import TcpLayerTopCloseArriveTwLeaves
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopDataGeneralDefs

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1 controlOnly_of_row_would_owe_reset)
open TcpLayerTopHandshakeSpecs (step_clock_spec step_noop_event)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerTopTimersChosen (effNow stepped stepped_clock step_clock_eq)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentDue

open TcpLayerArrive (ok_inj)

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

private theorem has_flag (flags flag : U8) :
    arrive.has flags flag = ok ((flags &&& flag) != 0#u8) := by
  unfold arrive.has
  simp [lift]

private theorem slot_row_eq {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = ok b) : ∃ a, x = ok a ∧ f a = ok b :=
  TcpLayerScoreboard.bind_ok_inv h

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
  have wf := (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
  obtain ⟨_, _, _, _, _, hdiff, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, inc, last, matched, _⟩ := wf
  have unaEqIss : row.send.una = row.send.iss :=
    (rows.syn_una_iss_sync slot row selected four).1 (Or.inl state)
  have unaLtMax : row.send.una.val < row.send.max.val := by rw [unaEqIss]; exact sent
  have eo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
    have h0 := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four (by rw [unaEqIss])
      (Nat.le_of_lt unaLtMax) hdiff
    simpa only [unaLtMax, ↓reduceIte] using h0
  have eoSome : (earliestOutstanding inc.agreed inc.proto).isSome = true := by rw [eo]; rfl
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

/-- Generalization of `TcpLayerTopCloseArriveDue.time_wait_next_listener` to any
4-tuple connection state (including `SYN-SENT`): a second `find_for` match
after the selected slot closes must be a listener in a different slot. -/
theorem synSent_next_listener {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i j : Usize} {old closed listener : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {source destination : U16}
    (rows : RowsInv mem laws config key s cs l) (frame : TickFrame mem s after i)
    (oldSlot : SlotSome mem s i old) (oldFour : HasFourTuple old.state)
    (closedSlot : SlotSome mem after i closed) (closedState : closed.state = .Closed)
    (nextSlot : SlotSome mem after j listener)
    (before : Tcp.find_for mem s net source destination = ok (some i))
    (next : Tcp.find_for mem after net source destination = ok (some j)) :
    j ≠ i ∧ listener.state = .Listen := by
  obtain ⟨count, countRead, inside, oldRead⟩ := oldSlot
  have oldSlot' : SlotSome mem s i old := ⟨count, countRead, inside, oldRead⟩
  obtain ⟨afterCount, afterRead, afterInside, closedRead⟩ := closedSlot
  have closedSlot' : SlotSome mem after i closed := ⟨afterCount, afterRead, afterInside, closedRead⟩
  obtain ⟨r, read, found, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s count countRead net source destination
  rw [before] at read
  obtain rfl := (Result.ok_injective read).symm
  obtain ⟨first, firstSlot, firstMatch⟩ := found i rfl
  have firstEq := slot_row_eq firstSlot oldSlot'
  subst first
  have oldMatch : TcpLayerTopHandshakeSpecs.MatchesPeerConn old net source destination := by
    rcases firstMatch with connection | listen
    · exact connection
    · have st := listen.1.1
      rw [st] at oldFour
      exact False.elim oldFour
  obtain ⟨r, read, found, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after afterCount afterRead
      net source destination
  rw [next] at read
  obtain rfl := (Result.ok_injective read).symm
  obtain ⟨second, secondSlot, secondMatch⟩ := found j rfl
  have secondEq := slot_row_eq secondSlot nextSlot
  subst second
  have different : j ≠ i := by
    intro equal
    subst j
    have same := slot_row_eq closedSlot' nextSlot
    subst listener
    rcases secondMatch with connection | listen
    · have four := connection.1
      rw [closedState] at four
      exact four
    · have st := listen.1.1
      rw [closedState] at st
      cases st
  refine ⟨different, ?_⟩
  rcases secondMatch with connection | listen
  · have matchedEnds : ∀ row : conn.Conn Bf Rn,
        TcpLayerTopHandshakeSpecs.MatchesPeerConn row net source destination →
        ends_of net source destination = ok row.ends := by
      intro row matched
      obtain ⟨_, localPort, remotePort, sameNetwork⟩ := matched
      apply TcpLayerTopCloseArriveCommon.ends_of_eq_row_ends _ remotePort.symm localPort.symm
      cases rowsNet : row.ends.network <;> cases net <;> simp only [rowsNet, NetMatches] at sameNetwork ⊢
      all_goals exact ⟨sameNetwork.2.symm, sameNetwork.1.symm⟩
    have endsOld := matchedEnds old oldMatch
    have endsNext := matchedEnds listener connection
    rw [endsOld] at endsNext
    exact False.elim (rows.unique_tcb i j old listener (Ne.symm different) oldSlot'
      ((frame.slotSome_iff_of_ne different).mp nextSlot) oldMatch.1 connection.1
      (Result.ok_injective endsNext))
  · exact listen.1.1

private theorem matched_conn_ends_eq {B E : Type} {r1 r2 : conn.Conn B E}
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

/-- If a tick leaves slot `slot` in a 4-tuple state (`SynSent`) with the same
`ends`, `find_for` on `after` still selects `slot`. -/
theorem find_for_after_same_ends {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (rowsAfter : RowsInv mem laws config key after cs' l')
    (oldSlot : SlotSome mem s slot row) (oldFour : HasFourTuple row.state)
    (newSlot : SlotSome mem after slot current) (newFour : HasFourTuple current.state)
    (sameEnds : current.ends = row.ends)
    (before : Tcp.find_for mem s net sp dp = ok (some slot)) :
    Tcp.find_for mem after net sp dp = ok (some slot) := by
  have oldSlot' := oldSlot
  obtain ⟨count, countRead, _, _⟩ := oldSlot'
  obtain ⟨res0, hres0, hsome0, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s count countRead net sp dp
  rw [before] at hres0
  obtain rfl := (Result.ok_injective hres0).symm
  obtain ⟨r0, hs0, hm0⟩ := hsome0 slot rfl
  obtain rfl := (slot_row_eq hs0 oldSlot).symm
  have hmc0 : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net sp dp := by
    rcases hm0 with hc | hl
    · exact hc
    · rw [hl.1.1] at oldFour; exact False.elim oldFour
  have hmc1 : TcpLayerTopHandshakeSpecs.MatchesPeerConn current net sp dp :=
    ⟨newFour, by rw [sameEnds]; exact hmc0.2.1, by rw [sameEnds]; exact hmc0.2.2.1,
      by rw [sameEnds]; exact hmc0.2.2.2⟩
  have newSlot' := newSlot
  obtain ⟨count', countRead', _, _⟩ := newSlot'
  obtain ⟨res1, hres1, hsome1, hnone1⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after count' countRead' net sp dp
  cases res1 with
  | none =>
    exact False.elim ((hnone1 rfl slot current newSlot).1 hmc1)
  | some j =>
    by_cases hji : j = slot
    · subst hji; exact hres1
    · exfalso
      obtain ⟨rj, hsj, hmj⟩ := hsome1 j rfl
      rcases hmj with hcj | hlj
      · exact rowsAfter.unique_tcb j slot rj current hji hsj newSlot hcj.1 newFour
          (matched_conn_ends_eq hcj hmc1)
      · exact hlj.2 slot current newSlot hmc1

/-- Helper: from `¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)`, recover
`t = seq.FAR ∨ eff.val < t.val`. -/
private theorem far_or_gt_of_not_due {t eff : U64}
    (h : ¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)) :
    t = seq.FAR ∨ eff.val < t.val := by
  by_cases hlt : t.val < seq.FAR.val
  · right; omega
  · left
    have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    have hb : t.val < 2 ^ 64 := t.hBounds
    exact UScalar.eq_of_val_eq (by omega)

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

private theorem tcpRowsEquiv_with_rows {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {a b : Tcp M Bf Rn Rw Ow} {rA rB : Rw} (h : TcpRowsEquiv mem a b)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count rA =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rB)
    (hrow : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row rA j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rB j) :
    TcpRowsEquiv mem { a with rows := rA } { b with rows := rB } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, hcnt, hrow⟩

private theorem row_would_owe_reset_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b) (at_ : Usize) (sg : arrive.Seg) :
    Tcp.row_would_owe_reset mem a at_ sg = Tcp.row_would_owe_reset mem b at_ sg := by
  unfold Tcp.row_would_owe_reset
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 at_]

private theorem listen_syn_would_owe_reset_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b) (at_ : Usize) (sg : arrive.Seg) (mss : Option U16) :
    Tcp.listen_syn_would_owe_reset mem a at_ sg mss =
      Tcp.listen_syn_would_owe_reset mem b at_ sg mss := by
  unfold Tcp.listen_syn_would_owe_reset
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 at_]

private theorem has_listen_conflict_loop_equiv {M Bf Rn Rw Ow : Type}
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

private theorem settle_listen_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {a b b' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {closed : Bool}
    (hobs : TcpRowsEquiv mem a b)
    (hset : Tcp.settle_listen mem b at_ = ok (closed, b')) :
    ∃ a', Tcp.settle_listen mem a at_ = ok (closed, a') ∧ TcpRowsEquiv mem a' b' := by
  unfold Tcp.settle_listen at hset ⊢
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 at_]
  obtain ⟨o, ho, hset⟩ := bind_ok_inv hset
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hset)
    exact ⟨a, rfl, hobs⟩
  | some row =>
    dsimp only at hset ⊢
    obtain ⟨cfl, hcfl, hbr⟩ := bind_ok_inv hset
    have hcflA : Tcp.has_listen_conflict mem a at_ row.incarnation.ends.local_port row.bound = ok cfl := by
      unfold Tcp.has_listen_conflict at hcfl ⊢
      obtain ⟨cnt, hcnt, hloop⟩ := bind_ok_inv hcfl
      rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.1, hcnt, bind_ok]
      rw [has_listen_conflict_loop_equiv laws hobs at_ row.incarnation.ends.local_port row.bound cnt]
      exact hloop
    rw [hcflA, bind_ok]
    cases cfl with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hbr)
      exact ⟨a, rfl, hobs⟩
    | true =>
      simp only [↓reduceIte] at hbr ⊢
      obtain ⟨⟨ob, backb⟩, hmutb, hbr⟩ := bind_ok_inv hbr
      simp only [uncurry_apply_pair] at hbr
      obtain ⟨oa, backa, hrda, hmuta⟩ := laws.rows.1 a.rows at_
      have hoa_eq : oa = ob := by
        obtain ⟨ob', _, hrdb, hmutb'⟩ := laws.rows.1 b.rows at_
        rw [hmutb] at hmutb'
        have h1 : ob' = ob := (Prod.mk.inj (ok_inj hmutb')).1.symm
        have h2 := hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 at_
        rw [hrda, hrdb, h1] at h2
        exact ok_inj h2
      subst hoa_eq
      rw [hmuta, bind_ok]; simp only [uncurry_apply_pair]
      cases oa with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hbr)
        have hba : backa none = a.rows := laws.rows.2.2.2 a.rows at_ backa hmuta
        have hbb : backb none = b.rows := laws.rows.2.2.2 b.rows at_ backb hmutb
        refine ⟨{ a with rows := backa none }, rfl, ?_⟩
        rw [hba, hbb]; exact hobs
      | some row1 =>
        dsimp only at hbr ⊢
        obtain ⟨row2, hcl, hbr⟩ := bind_ok_inv hbr
        rw [hcl, bind_ok]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hbr)
        obtain ⟨hca, hra⟩ := laws.rows.2.1 a.rows at_ row1 backa hmuta row2
        obtain ⟨hcb, hrb⟩ := laws.rows.2.1 b.rows at_ row1 backb hmutb row2
        refine ⟨{ a with rows := backa (some row2) }, rfl, tcpRowsEquiv_with_rows hobs
          (hca.trans (hobs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hcb.symm)) fun j => ?_⟩
        rw [hra j, hrb j]
        split
        · rfl
        · exact hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 j

private theorem owe_with_ts_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {a b b' : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b)
    (ends : conn.Ends) (reply : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (howe : Tcp.owe_with_ts mem b ends reply tos hop ts_p ts_v ts_e = ok b') :
    ∃ a', Tcp.owe_with_ts mem a ends reply tos hop ts_p ts_v ts_e = ok a' ∧
      TcpRowsEquiv mem a' b' := by
  obtain ⟨hoved, hstart, hlen, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩ := hobs
  unfold Tcp.owe_with_ts at howe ⊢
  obtain ⟨⟨places, back⟩, hasm, howe⟩ := bind_ok_inv howe
  rw [hoved, hasm, bind_ok]; simp only [uncurry_apply_pair] at howe ⊢
  have hfull_iff : a.owed_len >= Slice.len places ↔ b.owed_len >= Slice.len places := by rw [hlen]
  by_cases hfull : b.owed_len >= Slice.len places
  · have hfullA : a.owed_len >= Slice.len places := hfull_iff.mpr hfull
    simp only [hfull, ↓reduceIte] at howe
    simp only [hfullA, ↓reduceIte]
    obtain rfl := ok_inj howe
    exact ⟨{ a with owed := back places }, rfl,
      ⟨rfl, hstart, hlen, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩⟩
  · have hfullA : ¬ (a.owed_len >= Slice.len places) := mt hfull_iff.mp hfull
    simp only [hfull, ↓reduceIte] at howe
    simp only [hfullA, ↓reduceIte]
    cases reply with
    | None =>
      dsimp only at howe ⊢
      obtain rfl := ok_inj howe
      exact ⟨{ a with owed := back places }, rfl,
        ⟨rfl, hstart, hlen, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩⟩
    | Reset seq =>
      dsimp only at howe ⊢
      obtain ⟨at0, hat0, howe⟩ := bind_ok_inv howe
      obtain ⟨at1, hat1, howe⟩ := bind_ok_inv howe
      obtain ⟨places1, hpl1, howe⟩ := bind_ok_inv howe
      obtain ⟨len1, hlen1, howe⟩ := bind_ok_inv howe
      obtain rfl := ok_inj howe
      have hat0' : a.owed_start + a.owed_len = ok at0 := by rw [hstart, hlen]; exact hat0
      have hlen1' : a.owed_len + 1#usize = ok len1 := by rw [hlen]; exact hlen1
      rw [hat0', bind_ok, hat1, bind_ok, hpl1, bind_ok, hlen1', bind_ok]
      exact ⟨{ a with owed := back places1, owed_len := len1 }, rfl,
        ⟨rfl, hstart, rfl, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩⟩
    | ResetAck ack =>
      dsimp only at howe ⊢
      obtain ⟨fl, hfl, howe⟩ := bind_ok_inv howe
      obtain ⟨at0, hat0, howe⟩ := bind_ok_inv howe
      obtain ⟨at1, hat1, howe⟩ := bind_ok_inv howe
      obtain ⟨places1, hpl1, howe⟩ := bind_ok_inv howe
      obtain ⟨len1, hlen1, howe⟩ := bind_ok_inv howe
      obtain rfl := ok_inj howe
      have hat0' : a.owed_start + a.owed_len = ok at0 := by rw [hstart, hlen]; exact hat0
      have hlen1' : a.owed_len + 1#usize = ok len1 := by rw [hlen]; exact hlen1
      rw [hfl, bind_ok, hat0', bind_ok, hat1, bind_ok, hpl1, bind_ok, hlen1', bind_ok]
      exact ⟨{ a with owed := back places1, owed_len := len1 }, rfl,
        ⟨rfl, hstart, rfl, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow⟩⟩

private theorem syn_sent_unsent_equiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {a b : Tcp M Bf Rn Rw Ow}
    (hobs : TcpRowsEquiv mem a b) (slot : Usize) :
    Tcp.syn_sent_unsent mem a slot = Tcp.syn_sent_unsent mem b slot := by
  unfold Tcp.syn_sent_unsent
  rw [hobs.2.2.2.2.2.2.2.2.2.2.2.2.2 slot]

/-- Pure Aeneas `TcpRowsEquiv` transfer across an open tick (`closed = false`):
if `tick_row_for_take mem s0 slot eff = ok (false, after)` and `after0` is
`TcpRowsEquiv` to `after` with `current` quiet at `eff`, then any run of
`Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after)`
induces `Tcp.take_general mem s0 net bytes sy ce eff = ok (res, final_s0)` with
`TcpRowsEquiv mem final_s0 final_after`. -/
theorem take_general_obsEq_of_open_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s0 after after0 final_after : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {eff : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {slot : Usize} {res : Arrived}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (hobs : TcpRowsEquiv mem after0 after)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_after0 : ∃ after1, Tcp.tick_row_for_take mem after0 slot eff = ok (false, after1) ∧
      TcpRowsEquiv mem after1 after)
    (htg_after0 : Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after)) :
    ∃ final_s0, Tcp.take_general mem s0 net bytes sy ce eff = ok (res, final_s0) ∧
      TcpRowsEquiv mem final_s0 final_after := by
  obtain ⟨after1, htick1, hobs1⟩ := htick_after0
  have hafter0_clk : Tcp.step_clock mem after0 eff = ok (eff, after0) := by
    have hc0 : after0.clock = eff := hobs.2.2.2.2.2.2.2.2.2.2.2.1.trans hafter_clk
    unfold Tcp.step_clock
    simp [hc0]
  have hfind0 : Tcp.find_for mem after0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) := by
    have hrowsSame : SameRows mem after0.rows after.rows :=
      ⟨hobs.2.2.2.2.2.2.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    exact find_for_congr_ok mem hrowsSame net _ _ hfind_after
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  unfold Tcp.take_general at htg_after0 ⊢
  rw [hafter0_clk, bind_ok] at htg_after0; simp only [uncurry_apply_pair] at htg_after0
  rw [hs0_clk, bind_ok]; simp only [uncurry_apply_pair]
  rw [hdec, bind_ok] at htg_after0 ⊢; dsimp only at htg_after0 ⊢
  rw [hseg, bind_ok, hign, bind_ok] at htg_after0 ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at htg_after0 ⊢
  rcases hmarks with ⟨hs, rfl, rfl⟩ | ⟨e0, hs, rfl⟩
  all_goals simp only [hs, bind_ok, uncurry_apply_pair] at htg_after0 ⊢
  all_goals first
    | (rw [TcpLayerTopHandshakeTakeRow.seg_stamps_none sg hs] at htg_after0 ⊢)
    | (rw [TcpLayerTopHandshakeTakeRow.seg_stamps_some sg _ hs] at htg_after0 ⊢)
  all_goals
    rw [hfind0, bind_ok] at htg_after0; dsimp only at htg_after0
    rw [htick1, bind_ok] at htg_after0
    rw [hfind_s0, bind_ok]; dsimp only
    rw [htick_s0, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at htg_after0 ⊢
    have hobsA : TcpRowsEquiv mem after after1 := tcpRowsEquiv_symm hobs1
    have howed_eq : after.owed = after1.owed := hobsA.1
    have hlen_eq : after.owed_len = after1.owed_len := hobsA.2.2.1
    have hkey_eq : after.key = after1.key := hobsA.2.2.2.1
    have hbody : ∀ (p_ts : Bool) (e_ts : U32),
        (do
          let (o, row_mut_back) ←
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut after1.rows slot
          let (t, reply, reported, rst_tos, rst_hop, rst_ts_val, relisten) ←
            match o with
            | none =>
              let t1 := row_mut_back none
              ok (t1, arrive.Reply.None, false, 0#u8, none, 0#u32, false)
            | some row =>
              let (st, was_syn_recv) ←
                match row.incarnation.state with
                | conn.State.Closed => ok (conn.State.Closed, false)
                | conn.State.Listen => ok (conn.State.Listen, false)
                | conn.State.SynSent => ok (conn.State.SynSent, false)
                | conn.State.SynReceived => ok (conn.State.SynReceived, true)
                | conn.State.Established => ok (conn.State.Established, false)
                | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                | conn.State.Closing => ok (conn.State.Closing, false)
                | conn.State.LastAck => ok (conn.State.LastAck, false)
                | conn.State.TimeWait => ok (conn.State.TimeWait, false)
              let (r1, row1) ←
                arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  { row with incarnation := { row.incarnation with state := st } }
                  after1.key decoded sg bytes net decoded.fields.source_port
                  decoded.fields.destination_port ce eff
              let (st1, b2) ←
                match row1.incarnation.state with
                | conn.State.Closed => ok (conn.State.Closed, true)
                | conn.State.Listen => ok (conn.State.Listen, true)
                | conn.State.SynSent => ok (conn.State.SynSent, false)
                | conn.State.SynReceived => ok (conn.State.SynReceived, false)
                | conn.State.Established => ok (conn.State.Established, false)
                | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                | conn.State.Closing => ok (conn.State.Closing, false)
                | conn.State.LastAck => ok (conn.State.LastAck, false)
                | conn.State.TimeWait => ok (conn.State.TimeWait, false)
              let (s2, tos, hop, ts_val) ←
                if b2 then ok (row1.settings, 0#u8, none, 0#u32)
                else do
                  let i2 ← conn.Conn.tx_tos
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst
                    row1 0#u64 0#u64 arrive.RST
                  let i3 ← conn.Conn.reset_tsval
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst
                    row1
                  ok (row1.settings, i2, row1.settings.hop_limit, i3)
              let b3 ←
                match st1 with
                | conn.State.Closed => ok false
                | conn.State.Listen => ok true
                | conn.State.SynSent => ok false
                | conn.State.SynReceived => ok false
                | conn.State.Established => ok false
                | conn.State.FinWait1 => ok false
                | conn.State.FinWait2 => ok false
                | conn.State.CloseWait => ok false
                | conn.State.Closing => ok false
                | conn.State.LastAck => ok false
                | conn.State.TimeWait => ok false
              let t1 := row_mut_back (some { row1 with settings := s2 })
              ok (t1, r1, row1.reports.pending, tos, hop, ts_val, was_syn_recv && b3)
          let self3 ←
            if relisten then do
              let (_, self4) ← Tcp.settle_listen mem { after1 with rows := t } slot
              ok self4
            else ok { after1 with rows := t }
          let self4 ←
            if reported then ok { self3 with reports_owed := true }
            else ok self3
          let b2 ←
            match reply with
            | arrive.Reply.None => ok true
            | arrive.Reply.Reset _ => ok false
            | arrive.Reply.ResetAck _ => ok false
          if b2 then ok (Arrived.Row slot, self4)
          else do
            let ends ← ends_of net decoded.fields.source_port decoded.fields.destination_port
            let self5 ← Tcp.owe_with_ts mem self4 ends reply rst_tos rst_hop p_ts rst_ts_val e_ts
            ok (Arrived.Row slot, self5)) = ok (res, final_after) →
        ∃ final_s0,
          (do
            let (o, row_mut_back) ←
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut after.rows slot
            let (t, reply, reported, rst_tos, rst_hop, rst_ts_val, relisten) ←
              match o with
              | none =>
                let t1 := row_mut_back none
                ok (t1, arrive.Reply.None, false, 0#u8, none, 0#u32, false)
              | some row =>
                let (st, was_syn_recv) ←
                  match row.incarnation.state with
                  | conn.State.Closed => ok (conn.State.Closed, false)
                  | conn.State.Listen => ok (conn.State.Listen, false)
                  | conn.State.SynSent => ok (conn.State.SynSent, false)
                  | conn.State.SynReceived => ok (conn.State.SynReceived, true)
                  | conn.State.Established => ok (conn.State.Established, false)
                  | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                  | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                  | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                  | conn.State.Closing => ok (conn.State.Closing, false)
                  | conn.State.LastAck => ok (conn.State.LastAck, false)
                  | conn.State.TimeWait => ok (conn.State.TimeWait, false)
                let (r1, row1) ←
                  arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst
                    { row with incarnation := { row.incarnation with state := st } }
                    after.key decoded sg bytes net decoded.fields.source_port
                    decoded.fields.destination_port ce eff
                let (st1, b2) ←
                  match row1.incarnation.state with
                  | conn.State.Closed => ok (conn.State.Closed, true)
                  | conn.State.Listen => ok (conn.State.Listen, true)
                  | conn.State.SynSent => ok (conn.State.SynSent, false)
                  | conn.State.SynReceived => ok (conn.State.SynReceived, false)
                  | conn.State.Established => ok (conn.State.Established, false)
                  | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                  | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                  | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                  | conn.State.Closing => ok (conn.State.Closing, false)
                  | conn.State.LastAck => ok (conn.State.LastAck, false)
                  | conn.State.TimeWait => ok (conn.State.TimeWait, false)
                let (s2, tos, hop, ts_val) ←
                  if b2 then ok (row1.settings, 0#u8, none, 0#u32)
                  else do
                    let i2 ← conn.Conn.tx_tos
                      mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst
                      row1 0#u64 0#u64 arrive.RST
                    let i3 ← conn.Conn.reset_tsval
                      mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst
                      row1
                    ok (row1.settings, i2, row1.settings.hop_limit, i3)
                let b3 ←
                  match st1 with
                  | conn.State.Closed => ok false
                  | conn.State.Listen => ok true
                  | conn.State.SynSent => ok false
                  | conn.State.SynReceived => ok false
                  | conn.State.Established => ok false
                  | conn.State.FinWait1 => ok false
                  | conn.State.FinWait2 => ok false
                  | conn.State.CloseWait => ok false
                  | conn.State.Closing => ok false
                  | conn.State.LastAck => ok false
                  | conn.State.TimeWait => ok false
                let t1 := row_mut_back (some { row1 with settings := s2 })
                ok (t1, r1, row1.reports.pending, tos, hop, ts_val, was_syn_recv && b3)
            let self3 ←
              if relisten then do
                let (_, self4) ← Tcp.settle_listen mem { after with rows := t } slot
                ok self4
              else ok { after with rows := t }
            let self4 ←
              if reported then ok { self3 with reports_owed := true }
              else ok self3
            let b2 ←
              match reply with
              | arrive.Reply.None => ok true
              | arrive.Reply.Reset _ => ok false
              | arrive.Reply.ResetAck _ => ok false
            if b2 then ok (Arrived.Row slot, self4)
            else do
              let ends ← ends_of net decoded.fields.source_port decoded.fields.destination_port
              let self5 ← Tcp.owe_with_ts mem self4 ends reply rst_tos rst_hop p_ts rst_ts_val e_ts
              ok (Arrived.Row slot, self5)) = ok (res, final_s0) ∧
          TcpRowsEquiv mem final_s0 final_after := by
      intro p_ts e_ts hrun1
      obtain ⟨⟨o1, back1⟩, hmut1, hrun1⟩ := bind_ok_inv hrun1
      simp only [uncurry_apply_pair] at hrun1
      obtain ⟨oA, backA, hrdA, hmutA⟩ := laws.rows.1 after.rows slot
      have hoEq : oA = o1 := by
        obtain ⟨o1', _, hrd1, hmut1'⟩ := laws.rows.1 after1.rows slot
        rw [hmut1] at hmut1'
        have h1 : o1' = o1 := (Prod.mk.inj (ok_inj hmut1')).1.symm
        have h2 := hobsA.2.2.2.2.2.2.2.2.2.2.2.2.2 slot
        rw [hrdA, hrd1, h1] at h2
        exact ok_inj h2
      subst hoEq
      rw [hmutA, bind_ok]; simp only [uncurry_apply_pair]
      have hfinish : ∀ {tA t1 : Rw} {reply : arrive.Reply} {reported : Bool}
          {rst_tos : U8} {rst_hop : Option U8} {rst_ts_val : U32} {relisten : Bool},
          TcpRowsEquiv mem { after with rows := tA } { after1 with rows := t1 } →
          (do
            let self3 ←
              if relisten then do
                let (_, self4) ← Tcp.settle_listen mem { after1 with rows := t1 } slot
                ok self4
              else ok { after1 with rows := t1 }
            let self4 ←
              if reported then ok { self3 with reports_owed := true }
              else ok self3
            let b2 ←
              match reply with
              | arrive.Reply.None => ok true
              | arrive.Reply.Reset _ => ok false
              | arrive.Reply.ResetAck _ => ok false
            if b2 then ok (Arrived.Row slot, self4)
            else do
              let ends ← ends_of net decoded.fields.source_port decoded.fields.destination_port
              let self5 ← Tcp.owe_with_ts mem self4 ends reply rst_tos rst_hop p_ts rst_ts_val e_ts
              ok (Arrived.Row slot, self5)) = ok (res, final_after) →
          ∃ final_s0 : Tcp M Bf Rn Rw Ow,
            (do
              let self3 ←
                if relisten then do
                  let (_, self4) ← Tcp.settle_listen mem { after with rows := tA } slot
                  ok self4
                else ok { after with rows := tA }
              let self4 ←
                if reported then ok { self3 with reports_owed := true }
                else ok self3
              let b2 ←
                match reply with
                | arrive.Reply.None => ok true
                | arrive.Reply.Reset _ => ok false
                | arrive.Reply.ResetAck _ => ok false
              if b2 then ok (Arrived.Row slot, self4)
              else do
                let ends ← ends_of net decoded.fields.source_port decoded.fields.destination_port
                let self5 ← Tcp.owe_with_ts mem self4 ends reply rst_tos rst_hop p_ts rst_ts_val e_ts
                ok (Arrived.Row slot, self5)) = ok (res, final_s0) ∧
            TcpRowsEquiv mem final_s0 final_after := by
        intro tA t1 reply reported rst_tos rst_hop rst_ts_val relisten hobsT htail
        obtain ⟨self3_1, hself3_1, htail⟩ := bind_ok_inv htail
        obtain ⟨self3_A, hself3_A, hobs3⟩ :
            ∃ self3_A, (if relisten then do
                let (_, self4) ← Tcp.settle_listen mem { after with rows := tA } slot
                ok self4
              else ok { after with rows := tA }) = ok self3_A ∧ TcpRowsEquiv mem self3_A self3_1 := by
          cases relisten with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself3_1 ⊢
            obtain rfl := ok_inj hself3_1
            exact ⟨{ after with rows := tA }, rfl, hobsT⟩
          | true =>
            simp only [↓reduceIte] at hself3_1 ⊢
            obtain ⟨⟨cl, s4_1⟩, hset1, hok4⟩ := bind_ok_inv hself3_1
            simp only [uncurry_apply_pair] at hok4
            obtain rfl := ok_inj hok4
            obtain ⟨s4_A, hsetA, hobs4⟩ := settle_listen_equiv laws hobsT hset1
            exact ⟨s4_A, by rw [hsetA, bind_ok]; rfl, hobs4⟩
        rw [hself3_A, bind_ok]
        obtain ⟨self4_1, hself4_1, htail⟩ := bind_ok_inv htail
        obtain ⟨self4_A, hself4_A, hobs4⟩ :
            ∃ self4_A, (if reported then ok { self3_A with reports_owed := true } else ok self3_A) =
                ok self4_A ∧ TcpRowsEquiv mem self4_A self4_1 := by
          cases reported with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself4_1 ⊢
            obtain rfl := ok_inj hself4_1
            exact ⟨self3_A, rfl, hobs3⟩
          | true =>
            simp only [↓reduceIte] at hself4_1 ⊢
            obtain rfl := ok_inj hself4_1
            exact ⟨{ self3_A with reports_owed := true }, rfl,
              ⟨hobs3.1, hobs3.2.1, hobs3.2.2.1, hobs3.2.2.2.1, hobs3.2.2.2.2.1, hobs3.2.2.2.2.2.1,
               hobs3.2.2.2.2.2.2.1, rfl, hobs3.2.2.2.2.2.2.2.2.1, hobs3.2.2.2.2.2.2.2.2.2.1,
               hobs3.2.2.2.2.2.2.2.2.2.2.1, hobs3.2.2.2.2.2.2.2.2.2.2.2.1,
               hobs3.2.2.2.2.2.2.2.2.2.2.2.2.1, hobs3.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
        rw [hself4_A, bind_ok]
        cases reply with
        | None =>
          simp only [bind_ok, ↓reduceIte] at htail ⊢
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htail)
          exact ⟨self4_A, rfl, hobs4⟩
        | Reset seq =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at htail ⊢
          obtain ⟨ends, hends, htail⟩ := bind_ok_inv htail
          obtain ⟨s5_1, howe1, htail⟩ := bind_ok_inv htail
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htail)
          obtain ⟨s5_A, howeA, hobs5⟩ := owe_with_ts_equiv hobs4 ends (.Reset seq) rst_tos rst_hop p_ts rst_ts_val e_ts howe1
          exact ⟨s5_A, by rw [hends, bind_ok, howeA, bind_ok], hobs5⟩
        | ResetAck ack =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at htail ⊢
          obtain ⟨ends, hends, htail⟩ := bind_ok_inv htail
          obtain ⟨s5_1, howe1, htail⟩ := bind_ok_inv htail
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htail)
          obtain ⟨s5_A, howeA, hobs5⟩ := owe_with_ts_equiv hobs4 ends (.ResetAck ack) rst_tos rst_hop p_ts rst_ts_val e_ts howe1
          exact ⟨s5_A, by rw [hends, bind_ok, howeA, bind_ok], hobs5⟩
      cases oA with
      | none =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
        have hba : backA none = after.rows := laws.rows.2.2.2 after.rows slot backA hmutA
        have hb1 : back1 none = after1.rows := laws.rows.2.2.2 after1.rows slot back1 hmut1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrun1)
        refine ⟨{ after with rows := backA none }, rfl, ?_⟩
        rw [hba, hb1]; exact hobsA
      | some row =>
        dsimp only at hrun1 ⊢
        obtain ⟨⟨t1_out, r1_out, rep1_out, tos1_out, hop1_out, ts1_out, relis1_out⟩, hmatch1, hrun1⟩ :=
          bind_ok_inv hrun1
        simp only [uncurry_apply_pair] at hrun1
        obtain ⟨⟨st, was_sr⟩, hst, hmatch1⟩ := bind_ok_inv hmatch1
        simp only [uncurry_apply_pair] at hmatch1
        obtain ⟨⟨r1, row1⟩, harr, hmatch1⟩ := bind_ok_inv hmatch1
        simp only [uncurry_apply_pair] at hmatch1
        obtain ⟨⟨st1, b2⟩, hst1, hmatch1⟩ := bind_ok_inv hmatch1
        simp only [uncurry_apply_pair] at hmatch1
        obtain ⟨⟨s2, tos, hop, tsv⟩, hs2, hmatch1⟩ := bind_ok_inv hmatch1
        simp only [uncurry_apply_pair] at hmatch1
        obtain ⟨b3, hb3, hmatch1⟩ := bind_ok_inv hmatch1
        have h0 := ok_inj hmatch1
        simp only [Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h0
        have hmatchA : (do
            let (st, was_syn_recv) ←
              match row.incarnation.state with
              | conn.State.Closed => ok (conn.State.Closed, false)
              | conn.State.Listen => ok (conn.State.Listen, false)
              | conn.State.SynSent => ok (conn.State.SynSent, false)
              | conn.State.SynReceived => ok (conn.State.SynReceived, true)
              | conn.State.Established => ok (conn.State.Established, false)
              | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
              | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
              | conn.State.CloseWait => ok (conn.State.CloseWait, false)
              | conn.State.Closing => ok (conn.State.Closing, false)
              | conn.State.LastAck => ok (conn.State.LastAck, false)
              | conn.State.TimeWait => ok (conn.State.TimeWait, false)
            let (r1, row1) ←
              arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                { row with incarnation := { row.incarnation with state := st } }
                after.key decoded sg bytes net decoded.fields.source_port
                decoded.fields.destination_port ce eff
            let (st1, b2) ←
              match row1.incarnation.state with
              | conn.State.Closed => ok (conn.State.Closed, true)
              | conn.State.Listen => ok (conn.State.Listen, true)
              | conn.State.SynSent => ok (conn.State.SynSent, false)
              | conn.State.SynReceived => ok (conn.State.SynReceived, false)
              | conn.State.Established => ok (conn.State.Established, false)
              | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
              | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
              | conn.State.CloseWait => ok (conn.State.CloseWait, false)
              | conn.State.Closing => ok (conn.State.Closing, false)
              | conn.State.LastAck => ok (conn.State.LastAck, false)
              | conn.State.TimeWait => ok (conn.State.TimeWait, false)
            let (s2, tos, hop, ts_val) ←
              if b2 then ok (row1.settings, 0#u8, none, 0#u32)
              else do
                let i2 ← conn.Conn.tx_tos
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row1 0#u64 0#u64 arrive.RST
                let i3 ← conn.Conn.reset_tsval
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row1
                ok (row1.settings, i2, row1.settings.hop_limit, i3)
            let b3 ←
              match st1 with
              | conn.State.Closed => ok false
              | conn.State.Listen => ok true
              | conn.State.SynSent => ok false
              | conn.State.SynReceived => ok false
              | conn.State.Established => ok false
              | conn.State.FinWait1 => ok false
              | conn.State.FinWait2 => ok false
              | conn.State.CloseWait => ok false
              | conn.State.Closing => ok false
              | conn.State.LastAck => ok false
              | conn.State.TimeWait => ok false
            let t1 := backA (some { row1 with settings := s2 })
            ok (t1, r1, row1.reports.pending, tos, hop, ts_val, was_syn_recv && b3)) =
            ok (backA (some { row1 with settings := s2 }), r1, row1.reports.pending, tos, hop, tsv,
              was_sr && b3) := by
          rw [hst, bind_ok]; simp only [uncurry_apply_pair]
          rw [hkey_eq, harr, bind_ok]; simp only [uncurry_apply_pair]
          rw [hst1, bind_ok]; simp only [uncurry_apply_pair]
          rw [hs2, bind_ok]; simp only [uncurry_apply_pair]
          rw [hb3, bind_ok]
        rw [hmatchA, bind_ok]; simp only [uncurry_apply_pair]
        obtain ⟨hcA, hrA⟩ := laws.rows.2.1 after.rows slot row backA hmutA { row1 with settings := s2 }
        obtain ⟨hc1, hr1⟩ := laws.rows.2.1 after1.rows slot row back1 hmut1 { row1 with settings := s2 }
        refine hfinish ?_ hrun1
        refine tcpRowsEquiv_with_rows hobsA (hcA.trans (hobsA.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hc1.symm)) fun j => ?_
        rw [hrA j, hr1 j]; split
        · rfl
        · exact hobsA.2.2.2.2.2.2.2.2.2.2.2.2.2 j
    rw [syn_sent_unsent_equiv hobsA slot]
    obtain ⟨unsent, hunsent, htg_after0⟩ := bind_ok_inv htg_after0
    rw [hunsent, bind_ok]
    cases unsent with
    | true =>
      simp only [↓reduceIte] at htg_after0 ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htg_after0)
      exact ⟨after, rfl, hobsA⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htg_after0 ⊢
      obtain ⟨places, hasr, htg_after0⟩ := bind_ok_inv htg_after0
      have hasrA : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref after.owed = ok places := by
        rw [howed_eq]; exact hasr
      rw [hasrA, bind_ok]
      have hfull_iff : after.owed_len = Slice.len places ↔ after1.owed_len = Slice.len places := by rw [hlen_eq]
      by_cases hfull : after1.owed_len = Slice.len places
      · have hfullA : after.owed_len = Slice.len places := hfull_iff.mpr hfull
        simp only [eq_true hfull, ↓reduceIte] at htg_after0
        simp only [eq_true hfullA, ↓reduceIte]
        rw [row_would_owe_reset_equiv hobsA slot sg]
        obtain ⟨wr, hwr, htg_after0⟩ := bind_ok_inv htg_after0
        rw [hwr, bind_ok]
        cases wr with
        | true =>
          simp only [↓reduceIte] at htg_after0 ⊢
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htg_after0)
          exact ⟨after, rfl, hobsA⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at htg_after0 ⊢
          rw [listen_syn_would_owe_reset_equiv hobsA slot sg decoded.options.mss]
          obtain ⟨ow, how, htg_after0⟩ := bind_ok_inv htg_after0
          rw [how, bind_ok]
          cases ow with
          | true =>
            simp only [↓reduceIte] at htg_after0 ⊢
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htg_after0)
            exact ⟨after, rfl, hobsA⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at htg_after0 ⊢
            exact hbody _ _ htg_after0
      · have hfullA : after.owed_len ≠ Slice.len places := mt hfull_iff.mp hfull
        simp only [eq_false hfull, ↓reduceIte] at htg_after0
        simp only [eq_false hfullA, ↓reduceIte]
        exact hbody _ _ htg_after0

/-- Invert `(tcpTakes mem).arrive` on a decoded unicast transport segment
targeting a non-`Established` row to recover `a = .Done` and `Tcp.take_general`. -/
theorem arrive_take_unicast_inv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {after final_after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h : List LayerEv}
    {eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn} {a : fictionet_core.layer.Arrival Ab Rf}
    (hRel : TcpTopRel mem laws config key after l' h)
    (hclk : after.clock = eff)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hfind : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot : SlotSome mem after slot current) (hnotEst : current.state ≠ .Established)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (harr : (tcpTakes mem).arrive after eff (.Upward (.Transport proto dg)) = ok (a, final_after)) :
    a = .Done ∧ ∃ res after0, TcpRowsEquiv mem after0 after ∧
      Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after) := by
  obtain ⟨facts, addressGroup⟩ := Bool.or_eq_false_iff.mp hunicast
  obtain ⟨directed, _⟩ := Bool.or_eq_false_iff.mp facts
  have link : dg.link = .Unicast := by cases hl : dg.link <;> simp [hl] at hunicast ⊢
  have readSource : (if dg.source_directed_broadcast || dg.source_anycast
      then ok Syns.Ignored else ok Syns.Taken) = ok sy := by
    rw [TcpLayerHost.syns_of_eq dg, link, directed] at hsy
    by_cases invalid : (dg.source_directed_broadcast || dg.source_anycast) = true <;>
      simpa [invalid] using hsy
  have same : { dg with link := .Unicast } = dg := by rw [← link]
  have htake_eq :
      (tcpTakes mem).arrive after eff (.Upward (.Transport proto dg)) =
        ((if ce then Tcp.take_with_ce mem after net bytes sy true eff
          else Tcp.take mem after net bytes sy eff) >>= fun p => ok (.Done, p.2)) := by
    change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem after eff (.Upward (.Transport proto dg)) = _
    simp only [Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive]
    rw [TcpLayerHost.transport_network_readback dg src dst net haddr hnet]
    split
    · exfalso
      rename_i hlg
      split at hlg
      · rename_i ht; cases net <;> exact Bool.noConfusion (ht.symm.trans addressGroup)
      · cases hlg
    · rename_i net1 hlg
      split at hlg
      · cases hlg
      · obtain rfl := Option.some.inj hlg
        rw [link]; dsimp only
        rw [bind_ok, uncurry_apply_pair]
        rw [same, directed]
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
        rw [readSource, bind_ok, hce, bind_ok]
        cases ce with
        | true =>
          simp only [↓reduceIte]
          rw [hbytes, bind_ok]
          congr 1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hbytes, bind_ok]
          congr 1
  have htake : a = .Done ∧ ∃ res,
      (if ce then Tcp.take_with_ce mem after net bytes sy true eff
       else Tcp.take mem after net bytes sy eff) = ok (res, final_after) := by
    rw [htake_eq] at harr
    obtain ⟨⟨r, s'⟩, htk, hok⟩ := bind_ok_inv harr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hok)
    exact ⟨rfl, r, htk⟩
  obtain ⟨ha, res, htk⟩ := htake
  obtain ⟨eff', after0, hstep', heq0, htg_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 eff net bytes sy ce decoded seg hRel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj
        obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        exact hnotEst)
      hrec_raw hseg_hdr
  have hstep_self : Tcp.step_clock mem after eff = ok (eff, after) := by
    unfold Tcp.step_clock; simp [hclk]
  rw [hstep_self] at hstep'
  obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hstep')
  have hclkEq : ({ after with clock := eff } : Tcp M Bf Rn Rw Ow) = after := by
    have hclk' : after.clock = eff := hclk
    cases after; simp only [Tcp.mk.injEq, true_and, and_true]; exact hclk'.symm
  rw [hclkEq] at heq0
  rw [htg_eq] at htk
  exact ⟨ha, res, after0, heq0, htk⟩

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

/-! ## Section 3: Universal open-tick lifters (`TakenArriveObl` and `0 < owed_len`) -/

/-- Lift a `TakenArriveObl` on the open-ticked host `after` (at `eff`, log `l ++ events`)
back to `ArriveObl` on `s` (at `now`, log `l`). -/
theorem arriveObl_of_open_tick_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hnotEst : current.state ≠ .Established)
    (hneClosed : current.state ≠ .Closed)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (htaken : TakenArriveObl mem laws config key after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨final_after, suffix, harr_after, hRel_final, hAt_suf, hOT_suf⟩ := htaken
  obtain ⟨_, res, after0, hobs0, htg_after0⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hrec_raw hseg_hdr harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp
    cases hro : after.reports_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after
      rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha
    cases hao : after.advice_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after
      rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hRel_s := tcpTopRel_of_rowsEquiv hobs_final hRel_final
  have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock
    rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
  rw [hclkAfter] at hAt_suf hOT_suf
  exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt_tick hOT_tick
    harr_s (by simpa only [answer] using hRel_s) hAt_suf hOT_suf

/-- When `0 < s.owed_len.val`, lift ANY `ArriveObl` (both `Taken` and `Offered`)
on the open-ticked host `after` back to `ArriveObl` on `s`. -/
theorem arriveObl_of_open_tick_owed_pos {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key s l h)
    (hfind_s : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s : SlotSome mem s slot row)
    (hss_s : row.state = .SynSent) (hsent_s : row.send.iss.val < row.send.max.val)
    (howed_pos : 0 < s.owed_len.val)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hnotEst : current.state ≠ .Established)
    (hneClosed : current.state ≠ .Closed)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (hobl : ArriveObl mem laws config key after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨a, final_after, harr_after, _, hbranch⟩ := hobl
  obtain ⟨rfl, res, after0, hobs0, htg_after0⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hrec_raw hseg_hdr harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp
    cases hro : after.reports_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after
      rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha
    cases hao : after.advice_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after
      rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock
    rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
  rcases hbranch with ⟨suffix, hRel_final, hAt_suf, hOT_suf, _, _⟩ | ⟨_, _, _, suffix, hRel_off, hAt_off, hOT_off⟩
  · have hRel_s' := tcpTopRel_of_rowsEquiv hobs_final hRel_final
    rw [hclkAfter] at hAt_suf hOT_suf
    exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt_tick hOT_tick
      harr_s (by simpa only [answer] using hRel_s') hAt_suf hOT_suf
  · have hctrl_s := synSent_sent_controlOnly (proto := proto) hRel_s hslot_s hss_s hsent_s haddr hnet hbytes hdec
      hseg hfind_s hnoRst
    have hRel_s' := tcpTopRel_of_rowsEquiv hobs_final hRel_off
    rw [hclkAfter] at hAt_off hOT_off
    refine ⟨.Done, final_s0, harr_s, trivial, Or.inr ⟨rfl, hprep howed_pos, hctrl_s,
      events ++ suffix, by simpa only [← List.append_assoc] using hRel_s', ?_, ?_⟩⟩
    · rw [← heff_clk]
      intro ev hev t ht
      rcases List.mem_append.mp hev with h1 | h2
      · exact hAt_tick ev h1 t ht
      · exact hAt_off ev h2 t ht
    · rw [← heff_clk]
      intro hrec
      simpa only [List.append_assoc] using hOT_off (hOT_tick hrec)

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
      (hstamp : current.agreed.stamps = row.agreed.stamps)
      (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake < seq.FAR))
      (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true)) :
      SynSentDueTickOutcome row eff false current

private theorem idleKept_now {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.now = now := by
  rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

theorem idleKept_stamps {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : TcpLayerTopTimersTickCalmIdle.IdleKept row row' now) :
    row'.agreed.stamps = row.agreed.stamps := by
  rcases h with rfl | ⟨_, _, _, _, _, _, hi, rfl, _⟩
  · rfl
  · rcases hi with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

private theorem idleKept_user_timeout_at {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hout : row.send.una.val < row.send.max.val)
    (hUtExact : row.idle = conn.Idle.On → row.user_timeout_at.val = userTimeoutDeadline row)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.user_timeout_at = row.user_timeout_at := by
  rcases hk with rfl | ⟨hon, r1, ka, ut, it, wt, hr1, rfl, _, hut, _⟩
  · rfl
  · apply UScalar.eq_of_val_eq
    change ut.val = row.user_timeout_at.val
    rw [hut, hUtExact hon]
    rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> simp only [userTimeoutDeadline, hout, ↓reduceIte]

private theorem runPre_of_slotInv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize} {row : conn.Conn Bf Rn}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (hft : HasFourTuple row.state) :
    TcpLayerTopTimersTickReturnRun.RunPre row := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := hinv.slot_wf
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4⟩ := hinv.idle_deadlines_exact
  exact
    { iss := fun _ => a2
      una := Nat.le_trans a3 a4
      diff := a6
      mss := a26.1
      cfg := hinv.rtt_min_floor.2
      valid := a17
      bounded := a18
      rto_lo := a19
      rto_hi := a20
      idle_exact := ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩ }

private theorem synSent_idle_not_due_after {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row row1 : conn.Conn Bf Rn} {eff : U64}
    (nb' : NotBeforeInv mem laws s' cs' l')
    (slot' : SlotSome mem s' slot row1)
    (hss1 : row1.state = .SynSent)
    (hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff)
    (hut_eq : row1.user_timeout_at = row.user_timeout_at) :
    row1.timers.idle = seq.FAR ∨ eff.val < row1.timers.idle.val := by
  obtain ⟨e1, _, e3, e4⟩ := nb'.idle_deadlines_exact slot row1 slot'
  have hut : row1.user_timeout_at = seq.FAR ∨ eff.val < row1.user_timeout_at.val := by
    rw [hut_eq]; exact far_or_gt_of_not_due hnoIdle.1
  cases hi : row1.idle with
  | Off =>
    have hka := (e3 hi).1
    have hutF := (e3 hi).2.1
    left
    apply UScalar.eq_of_val_eq
    rw [e1, hka, hutF, Nat.min_self]
  | On =>
    have hka : row1.keep_alive_at.val = seq.FAR.val := by
      rw [(e4 hi).1]; unfold keepAliveDeadline; simp [hss1]
    rcases hut with hutF | hutGt
    · left
      apply UScalar.eq_of_val_eq
      rw [e1, hka, hutF, Nat.min_self]
    · right
      have hfar := TcpLayerTopTimersTickRow.u64_val_le_far row1.user_timeout_at
      rw [e1, hka, Nat.min_eq_right hfar]
      exact hutGt

/-- Dispatch the four reachable branches of `Tcp.tick_row_for_take` on a
clock-stepped host `s0` holding a sent `SYN-SENT` row with a due timer at
`eff = s0.clock`. Never touches `TickDeferredReceipt` or `TickEcnRelease`. -/
theorem synSent_arrival_due_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hss : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row eff) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInv mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (tcpHostForm config.receive_bytes key).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val ∧
      SynSentDueTickOutcome row eff closed current := by
  subst hclk
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl ⟨hwake.1, hwake.2⟩
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := by rw [hss]; trivial
  have hunaEq : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inl hss)
  have houtstanding : row.send.una.val < row.send.max.val := by rw [hunaEq]; exact hsent
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hss] at this; cases this
  obtain ⟨row1, back, closed, after, hrun0, hmut, htick, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  by_cases hidle : (row.user_timeout_at.val ≤ s0.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock
  · -- Branch 1: idle / user-timeout close (`closed = true`).
    obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', _, onTime'⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        hR hRows hNB hDue hRel rfl hslot (Or.inr ⟨⟨hwake.1, hwake.2⟩, hnotTw, hidle⟩) htick
    obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
    obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_idle_rel_with_timing
        hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ hnotTw hidle
    have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
      rw [hrow1Cl, hss]; rfl
    have hcl_true : closed = true := by
      rw [(hdirect hnoLis).1, hrow1Cl]; rfl
    have hstClosed : cur.state = .Closed := closedIff.mp hcl_true
    subst hcl_true
    exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, kept, reads', rows',
      nb', due', atNow, onTime', .closed cur hstClosed⟩
  · have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
      ⟨fun x => hidle (Or.inl x), fun x => hidle (Or.inr x)⟩
    by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases hr2 : TcpLayerTopTimersTickRtoShape.RtoR2Hit row s0.clock
      · -- Branch 2: R2 active abort (`closed = true`).
        have hnsr : ¬ (row.state = .SynReceived ∧
            ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
              row.opened = conn.Opened.Passive)) := by
          rintro ⟨hsr, _⟩; rw [hss] at hsr; cases hsr
        obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', _, onTime'⟩ :=
          TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing
            hR hRows hNB hDue hRel rfl hslot ⟨hwake.1, hwake.2⟩ hnoIdle hret houtstanding hr2
            ((hinputs.2.1 hr2).2 l) hnsr htick
        obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
        obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
          TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing
            hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ hnoIdle
            hret houtstanding hr2 ((hinputs.2.1 hr2).2 l) hnsr
        have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
          rw [hrow1Cl, hss]; rfl
        have hcl_true : closed = true := by
          rw [(hdirect hnoLis).1, hrow1Cl]; rfl
        have hstCl : cur.state = .Closed := closedIff.mp hcl_true
        subst hcl_true
        exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, kept, reads',
          rows', nb', due', atNow, onTime', .closed cur hstCl⟩
      · -- Branch 3: RTO backoff (stays `.SynSent`).
        have hbranch : TcpLayerTopTimersTickRtoShape.TickRtoBackoff row s0.clock :=
          ⟨hnotTw, ⟨hwake.1, hwake.2⟩, hnoIdle, hret, houtstanding, hr2⟩
        obtain ⟨inc, hlast, _, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
        obtain ⟨init, hcs_last⟩ := List.getLast?_eq_some_iff.mp hlast
        obtain ⟨out, _, _, _, currentSlot, kept, atNow, _, frame, onTime', cs', reads', rows',
          nb', due', _⟩ :=
          TcpLayerTopTimersTickRtoOk.tick_row_out_backoff hRel hR hRows hNB hDue hslot hmut hcs_last
            hbranch hrun0 htick (hinputs.1 hbranch init inc hcs_last).1
            (hinputs.1 hbranch init inc hcs_last).2
        obtain ⟨_, _, _, _, _, _, cur', currentSlot', closedIff, _⟩ := out
        obtain rfl := (slot_row_eq currentSlot' currentSlot).symm
        obtain ⟨_, rowI, r2, a', at', pt', wt', ⟨hk, _, _, _, hut_r1, _⟩, _, hack_s, hpers_s, _,
          hrow1_tail, _, hrt_val, hrto_val, _, _, _, _, _, _, _, _, _, _, _, _, fields, _, _,
          keptParts⟩ :=
          TcpLayerTopTimersTickRtoShape.tick_rto_shape
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            hinv rfl hbranch hrun0
        have hstSs : row1.state = .SynSent := (keptParts .state (by decide)).trans hss
        have hclosedF : closed = false := by
          cases closed with
          | false => rfl
          | true => have := closedIff.mp rfl; rw [hstSs] at this; cases this
        subst hclosedF
        have hnowEq : row1.now = s0.clock := fields.clock_eq
        have hendsEq : row1.ends = row.ends := keptParts .ends (by decide)
        have hstampEq : row1.agreed.stamps = row.agreed.stamps :=
          congrArg (·.stamps) (keptParts .agreed (by decide))
        have hsent1 : row1.send.iss.val < row1.send.max.val := by
          have hissEq : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
          have hmaxEq : row1.send.max = row.send.max := keptParts .sendMax (by decide)
          rw [hissEq, hmaxEq]; exact hsent
        have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
          have hrto_lo : 1000 ≤ row.rtt.rto.val := hpre.rto_lo
          have hpos : 0 < row1.rtt.rto.val := by rw [hrto_val]; omega
          by_cases hltF : s0.clock.val + row1.rtt.rto.val < seq.FAR.val
          · right; rw [hrt_val, Nat.min_eq_left (Nat.le_of_lt hltF)]; omega
          · left; apply UScalar.eq_of_val_eq; rw [hrt_val, Nat.min_eq_right (Nat.le_of_not_lt hltF)]
        have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
          have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
          rw [h1]
          split at hack_s
          · exact Or.inl hack_s.2
          · rename_i hna
            rw [hack_s.2]
            exact far_or_gt_of_not_due hna
        have htwFar : row1.timers.time_wait = seq.FAR :=
          (nb'.time_wait_only slot row1 currentSlot (by rw [hstSs]; exact conn.State.noConfusion)).1
        have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
          have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
          have hr2st : r2.state = .SynSent := by
            have : row1.state = r2.state := by rw [hrow1_tail]
            rw [← this, hstSs]
          rw [h1]
          split at hpers_s
          · exact Or.inl hpers_s
          · rename_i hnp
            rw [hpers_s]
            apply far_or_gt_of_not_due
            intro hdueP
            exact hnp ⟨hdueP, Or.inr (Or.inr (Or.inl hr2st))⟩
        have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
          rw [hut_r1]
          exact idleKept_user_timeout_at houtstanding (fun hon => (hinv.idle_deadlines_exact.2.2.2 hon).2) hk
        have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
          synSent_idle_not_due_after nb' currentSlot hstSs hnoIdle hut_eq
        have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
          synSent_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
            hrtoGt hackGt htwFar hpersGt hidleGt
        have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
          intro hf
          have htf : row1.incarnation.tw_at_far = false :=
            (nb'.time_wait_only slot row1 currentSlot (by rw [hstSs]; exact conn.State.noConfusion)).2
          rw [htf] at hf; cases hf.2
        exact ⟨false, after, row1, _, cs', htick, frame, currentSlot, kept, reads', rows',
          nb', due', atNow, onTime',
          .synSent row1 hstSs hnowEq hsent1 hendsEq hstampEq hnotWake hnotFar⟩
    · -- Branch 4: Calm tick (stays `.SynSent`, logs `[]`).
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm
          { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock := by
        change TcpLayerTopTimersTickCalm.TickCalm row s0.clock
        exact ⟨hnotTw, fun _ => ⟨hnoIdle.1, hnoIdle.2, hret⟩⟩
      obtain ⟨out, kept, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          hRel hR hRows hNB hDue rfl hslot hdue hcalm htick
      obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
      have hle_b : row.now.val ≤ (if s0.clock > row.now then s0.clock else row.now).val := by
        split
        · rename_i hg; have : row.now.val < s0.clock.val := hg; omega
        · exact le_refl _
      have hclkB : (if s0.clock > row.now then s0.clock else row.now).val ≤ s0.clock.val := by
        split
        · exact le_refl _
        · exact hle_now
      obtain ⟨_, hstEq, _, hendsEq, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalm.slotInv_tick_calm _ _ _ _
          (TcpLayerTopTimersTickNow.slotInv_now_bump hinv hle_b hclkB) hft rfl hcalm hrun_bumped
      have hcurEq : cur = row1 := by
        have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
          rw [hstEq]; unfold TcpLayerTopTimersTickTake.backToListen; cases row.state <;> rfl
        have hafterEq := (hdirect hnoLis).2
        obtain ⟨_, hrowsB⟩ := laws.rows.2.1 s0.rows slot row back hmut row1
        obtain ⟨_, _, _, hreadC⟩ := currentSlot
        rw [hafterEq] at hreadC
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) slot = ok (some cur) at hreadC
        rw [hrowsB slot, ite_eq_left rfl] at hreadC
        exact (Option.some.inj (ok_inj hreadC)).symm
      subst cur
      have hstSs : row1.state = .SynSent := hstEq.trans hss
      have hclosedF : closed = false := by
        cases closed with
        | false => rfl
        | true => have := closedIff.mp rfl; rw [hstSs] at this; cases this
      subst hclosedF
      have hnowB : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        split
        · rfl
        · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock hpre.iss hpre.una hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded
        hpre.rto_lo hpre.rto_hi hpre.idle_exact
      dsimp only at hspec; rw [hnowB] at hspec
      obtain ⟨row', htick', _, _, hwakeS⟩ := hspec
      have hr1eq : row1 = row' := ok_inj (hrun0.symm.trans htick')
      subst hr1eq
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS ⟨⟨hwake.1, hwake.2⟩, hnotTw⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock hpre.iss hpre.idle_exact hnoIdle
      have hpairI : (clI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      have hclI : clI = false := (Prod.mk.inj hpairI).1
      have hrI : rowI = rI' := (Prod.mk.inj hpairI).2
      subst hclI; subst hrI
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock hpre.iss hpre.idle_exact hI'
      obtain ⟨f1, _, _, _, _, _, _, _, _, f10, _, _, _, _, f15, _, _, f18, _, _, _⟩ :=
        TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, _, hrow1_tail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [f15]; exact hret
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnoRtoI)] at hstep; exact hstep
      subst row2
      have hstampEq : row1.agreed.stamps = row.agreed.stamps := by
        rw [hrow1_tail]
        have preserved := TcpLayerTopHandshakeSynSentDue.idleKept_stamps hk
        exact preserved
      have hnowEq : row1.now = s0.clock := by
        rw [hrow1_tail]; change rowI.now = s0.clock; exact idleKept_now hk
      have hsent1 : row1.send.iss.val < row1.send.max.val := by
        have hsendEq : row1.send = row.send := by rw [hrow1_tail]; exact f10
        rw [hsendEq]; exact hsent
      have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
        have hrtEq : row1.timers.retransmit = row.timers.retransmit := by rw [hrow1_tail]; exact f15
        rw [hrtEq]; exact far_or_gt_of_not_due hret
      have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
        have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
        rw [h1]
        split at hack_s
        · exact Or.inl hack_s.2
        · rename_i hna; rw [hack_s.2]; exact far_or_gt_of_not_due hna
      have htwFar : row1.timers.time_wait = seq.FAR :=
        (nb'.time_wait_only slot row1 currentSlot (by rw [hstSs]; exact conn.State.noConfusion)).1
      have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
        have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
        have hrIst : rowI.state = .SynSent := f1.trans hss
        rw [h1]
        split at hpers_s
        · exact Or.inl hpers_s
        · rename_i hnp; rw [hpers_s]
          exact far_or_gt_of_not_due (fun hdp => hnp ⟨hdp, Or.inr (Or.inr (Or.inl hrIst))⟩)
      have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
        rw [hrow1_tail]; change rowI.user_timeout_at = row.user_timeout_at
        exact idleKept_user_timeout_at houtstanding (fun hon => (hinv.idle_deadlines_exact.2.2.2 hon).2) hk
      have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
        synSent_idle_not_due_after nb' currentSlot hstSs hnoIdle hut_eq
      have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
        synSent_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
          hrtoGt hackGt htwFar hpersGt hidleGt
      have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
        intro hf
        have htf : row1.incarnation.tw_at_far = false :=
          (nb'.time_wait_only slot row1 currentSlot (by rw [hstSs]; exact conn.State.noConfusion)).2
        rw [htf] at hf; cases hf.2
      exact ⟨false, after, row1, [], cs, htick, frame, currentSlot,
        by simpa only [List.append_nil] using kept,
        by simpa only [List.append_nil] using hR,
        by simpa only [List.append_nil] using rows',
        by simpa only [List.append_nil] using nb',
        by simpa only [List.append_nil] using due',
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun hr => by simpa only [List.append_nil] using hr,
        .synSent row1 hstSs hnowEq hsent1 hendsEq hstampEq hnotWake hnotFar⟩

/-! ## Section 5: Case A — Post-tick closed row (`closed = true`) -/

/-- Case A (`closed = true`): after the due `SYN-SENT` tick closes `slot`,
dispatch either to the CLOSED-port path or to a redispatched listener. -/
theorem finish_synSent_due_closed_case {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {cs0 : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key s l h)
    (hprepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (hfind_s : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s : SlotSome mem s slot row)
    (hss : row.state = .SynSent) (hsent : row.send.iss.val < row.send.max.val)
    (hnow_le : now.val ≤ eff.val)
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed : s0.owed = s.owed) (hs0_owed_len : s0.owed_len = s.owed_len)
    (hs0_rows : RowsInv mem laws config key s0 cs0 (l ++ (if now > s.clock then [.clockTick now.val] else [])))
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s0 : SlotSome mem s0 slot row)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (true, after))
    (hframe : TickFrame mem s0 after slot)
    (hslot_after : SlotSome mem after slot current)
    (hclosed : current.state = .Closed)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0) := by
    unfold Tcp.step_clock; simp [hs0_clk_eq]
  have hs0_clk_now : Tcp.step_clock mem s0 now = ok (eff, s0) := by
    unfold Tcp.step_clock
    have hng : ¬ now > s0.clock := by rw [hs0_clk_eq]; exact Nat.not_lt.mpr hnow_le
    split
    · rename_i hgt; exact absurd hgt hng
    · rw [hs0_clk_eq]
  have hpublic_now : ∀ r final, Tcp.take_general mem s0 net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    apply hpublic r final
    unfold Tcp.take_general at htg ⊢
    rw [hs0_clk_now, bind_ok] at htg
    rw [hs0_clk, bind_ok]
    exact htg
  have sameLen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
  have sameOwed : after.owed = s.owed := hframe.owed.trans hs0_owed
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  have hAt' : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events := by rw [← heff_clk]; exact hAt
  have hOT' : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by rw [← heff_clk]; exact hOT
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after slot current true net
      decoded.fields.source_port decoded.fields.destination_port hslot_after with
      ⟨index, listener, listenerSlot, found⟩ | ⟨_, unmatched⟩
  · -- Redispatched listener at `index ≠ slot`.
    have hfour : HasFourTuple row.state := by rw [hss]; trivial
    obtain ⟨_, listening⟩ := synSent_next_listener hs0_rows hframe hslot_s0 hfour hslot_after
      hclosed listenerSlot hfind_s0 found
    by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
        (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8)
    · exact TcpLayerTopCloseArriveDue.finish_time_wait_due_listener_ignored now eff proto dg
        haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
        listenerSlot listening ignore hafter_clk heff_clk hRel_after hAt hOT hpublic_now
    · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := not_not.mp (fun h0 => ignore (.inl h0))
      have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨ (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
        by_contra hnone
        simp only [not_or, not_not] at hnone
        exact ignore (.inr ⟨noRst, hnone.1, hnone.2⟩)
      have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index =
          ok (some listener) := by obtain ⟨_, _, _, r⟩ := listenerSlot; exact r
      have wouldReset : Tcp.row_would_owe_reset mem after index seg =
          ok ((seg.flags &&& arrive.ACK) != 0#u8) := by
        unfold Tcp.row_would_owe_reset
        rw [readRow, bind_ok, has_flag]
        simp [noRst, show listener.incarnation.state = .Listen from listening, has_flag]
      have opening := TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index listener seg
        decoded.options.mss readRow listening
      let open_ := (TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
        decoded.options.mss.any (fun m => decide (m.val + 20 ≤
          TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome)))
      by_cases offered : after.owed_len = Slice.len ((owedLaw laws).view after.owed) ∧
          (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true
      · obtain ⟨ends, readEnds, _, _, _⟩ :=
          TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port
            decoded.fields.destination_port
        obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        obtain ⟨_, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
        rw [readRow] at readAgain
        obtain rfl := Result.ok_injective readAgain
        have take := (TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_spec mem laws
          s0 net bytes sy ce eff eff decoded seg slot index s0 after listener back ends present echo
          hs0_clk hdec hseg hign_seg stamps hfind_s0 htick found mutate listening readEnds
          ((seg.flags &&& arrive.ACK) != 0#u8) open_
          (fun _ => wouldReset) (fun _ => opening)).1 offered
        have control := synSent_sent_controlOnly (proto := proto) hRel_s hslot_s hss hsent
          haddr hnet hbytes hdec hseg hfind_s (by simp [noRst])
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ hRel_s
          (fullBefore offered.1) hprepare control (hpublic _ _ take) hRel_after hAt' hOT'
      · have roomOf (owes : (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true) :
            after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := hRel_after.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same
            apply offered
            refine ⟨UScalar.eq_of_val_eq ?_, owes⟩
            rw [Slice.len_val]; exact same
          omega
        by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
        · exact TcpLayerTopCloseArriveTwListener.finish_listener_reset_ack now eff proto dg
            haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
            listenerSlot listening noRst ackSet (roomOf (by simp [bne_iff_ne.mpr ackSet]))
            hafter_clk heff_clk hRel_after hAt hOT hpublic_now
        · have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := not_not.mp ackSet
          have synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
            rcases flagged with h1 | h2
            · exact absurd h1 ackSet
            · exact h2
          obtain ⟨_, _, _, _, _, _, _, stamps⟩ :=
            TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg hseg
          have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
            rw [stamps, Option.isSome_map]
          by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable listener decoded
          · exact TcpLayerTopCloseArriveTwListener.finish_listener_accept now eff proto dg
              haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
              listenerSlot listening noRst noAck synSet usable hafter_clk heff_clk hRel_after
              hAt hOT hpublic_now
          · have resetBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
              have test := TcpLayerArrive.has_rst seg.flags
              rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
              exact (Result.ok_injective test).symm
            have synBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
              have test := TcpLayerArrive.has_syn seg.flags
              rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
              exact (Result.ok_injective test).symm
            have small : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
                TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) = true := by
              rw [stampsPresent]
              unfold TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable at usable
              by_contra no; exact usable (Bool.eq_false_iff.mpr no)
            have opens : open_ = true := by
              simp only [open_, resetBit, synBit, noRst, small, bne_iff_ne.mpr synSet]; rfl
            exact TcpLayerTopCloseArriveTwListener.finish_listener_zero_mss offerRead now eff proto dg
              haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
              listenerSlot listening noRst noAck synSet usable (roomOf (by rw [opens, Bool.or_true]))
              hafter_clk heff_clk hRel_after hAt hOT hpublic_now
  · -- No match after tick: CLOSED port path (RST, full-ring offered, or room).
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        have untaken := (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
          mem laws s0 s0 after net bytes sy ce eff eff decoded seg slot present echo
          hs0_clk hdec hseg hign_seg stamps hfind_s0 htick unmatched).1 full resetFlag
        have control := synSent_sent_controlOnly (proto := proto) hRel_s hslot_s hss hsent
          haddr hnet hbytes hdec hseg hfind_s resetFlag
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ hRel_s (fullBefore full)
          hprepare control (hpublic .Untaken after untaken) hRel_after hAt' hOT'
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := hRel_after.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := fun same =>
            full (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact same))
          omega
        have stepAfter : Tcp.step_clock mem after eff = ok (eff, after) := by
          unfold Tcp.step_clock; simp [hafter_clk]
        have hrestart := TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem laws
          s0 s0 after net bytes sy ce eff eff decoded seg slot hs0_clk stepAfter hdec hseg
          hign_seg hfind_s0 htick unmatched (Or.inl resetFlag)
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_closed now eff proto dg haddr hnet
          hbytes hdec hsy hce hign hunicast unmatched roomAfter hafter_clk heff_clk hRel_after
          hAt hOT (fun r next run => hpublic r next (hrestart.trans run))
    · obtain ⟨owed', view, raw⟩ :=
        TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec mem laws
          s0 s0 after net bytes sy ce eff eff decoded seg slot hs0_clk hdec hseg hign_seg
          hfind_s0 htick unmatched resetFlag
      have arrived := hpublic .Closed { after with owed := owed' } raw
      obtain ⟨src'', dst'', net'', bytes'', _, _, inputSpec, addresses'', network'', data'',
        _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, _, _⟩ :=
        arrive_transport_setup mem proto dg h
      rw [haddr] at addresses''; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses'')
      rw [hnet] at network''; obtain rfl := Option.some.inj (Result.ok_injective network'')
      rw [hbytes] at data''; obtain rfl := Result.ok_injective data''
      obtain ⟨wireSegment, received, header, _⟩ :=
        TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
      have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
        cases net <;> exact received
      obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
      obtain ⟨rawSeg, readSeg, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
      rw [hseg] at readSeg; obtain rfl := Result.ok_injective readSeg
      have nativeRst := TcpLayerArrive.has_rst seg.flags
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, resetFlag] at nativeRst
      have wireRst : wireSegment.header.flags.rst = true := by
        rw [header, ← flags]; exact (Result.ok_injective nativeRst).symm
      obtain ⟨suffix, related, later, timed⟩ :=
        TcpLayerTopHandshakeArriveDispatch.observe_closed_port_reset eff proto dg hRel_after
          hafter_clk view hnet unmatched wire (by rw [header]) (by rw [header]) wireRst
          inputBytes inputLocal (broadcast.trans hunicast) pairNet below
      exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt hOT
        arrived related later timed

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

private theorem bad_ack_iff (iss ak : Nat) (hge : 4294967296 ≤ iss) (hak : ak < 4294967296) :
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

/-- `TakenArriveObl` counterpart of `TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast`
when `b = .Upward (.Transport proto dg)` is already known to be unicast. -/
theorem takenArrive_selected_of_general_step_unicast {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective,
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).localGroup) = false →
      syns_of dg = ok sy → ce_of net dg = ok ce →
      (if ce then base = s ∧ effective = now
       else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
         effective = (if now > s.clock then now else s.clock)) →
      TcpTopRel mem laws config key base (l ++ prelude) h →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    TakenArriveObl mem laws config key s l h now b := by
  have selected := target
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addr, network, datagram, decode,
    syns, _, _, _, _⟩ := selected
  obtain ⟨src', dst', net', bytes', _, marked, input, addr', network', datagram',
    _, readCe, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, _⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [addr] at addr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addr')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [datagram] at datagram'
  obtain rfl := Result.ok_injective datagram'
  by_cases group : input.facts.broadcastDestination = true
  · obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
    have hostTime : ∀ event ∈ toHostLog l, ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      intro event member time recorded
      have before := rel.clock_inv.host_time_le event member time recorded
      rw [rel.clock_inv.clock_eq] at before
      exact Nat.le_trans before (Nat.le_max_right _ _)
    obtain ⟨seg, wire, _⟩ := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Ok decoded) decode
    have received : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) := by
      cases net <;> exact wire
    let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let event : HostEv Msg := .ignored t arriving
    have accepted : arriving.Accepted :=
      ⟨TcpLayerTopHandshakeArriveBase.netSwap (netOf net), pairNet _ _, by
        rw [inputBytes]; exact TcpLayerTopHandshakeArriveBase.received_swap _ _ _ received⟩
    obtain ⟨nextRel, timing, onTime⟩ := TcpLayerTopHandshakeHostSpecs.step_host_non_conn_event
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff event rel effVal hostTime
      (fun _ _ hc => by simp [event] at hc) rfl rfl
      (fun _ cs _ => HostForm.evOk_ignored_group cs (toHostLog l) t arriving inputLocal accepted group)
      (fun _ _ _ hc => by simp [event] at hc)
      (by simp [event, arriving, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, below])
      (by simp [event, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [event, CallsEv.up, HostEv.up, ups, answer])
      (by simp [event, CallsEv.down, HostEv.down, downs, answer])
    exact ⟨{ s with clock := eff }, [.host event], clockOnly s now eff group clock,
      by simpa only [answer] using nextRel, timing, onTime⟩
  have unicast := broadcast.symm.trans (Bool.eq_false_iff.mpr group)
  have done : ∀ {i ce after es}, ce_of net dg = ok ce →
      Tcp.take_with_ce mem s net bytes sy ce now = ok (.Row i, after) →
      TcpTopRel mem laws config key after (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) →
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es →
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) →
      TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    intro i ce after es hce ht hrel hat htime
    have harr := TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce
      mem s after now proto dg addr network datagram syns hce ht unicast
    exact ⟨after, es, harr, hrel, hat, htime⟩
  cases marked
  case true =>
    have ce := readCe
    obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy true s now rfl addr network datagram unicast syns ce
        ⟨rfl, rfl⟩ (by simpa only [↓reduceIte, List.append_nil] using rel)
        (by simp only [↓reduceIte, List.append_nil]) target
    exact done ce (by simpa only [Tcp.take_with_ce, ↓reduceIte] using take)
      (by simpa only [↓reduceIte, List.append_nil] using post) atTime
      (by simpa only [↓reduceIte, List.append_nil] using onTime)
  case false =>
    have ce := readCe
    obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
    obtain ⟨base, baseObs, fold⟩ := TcpLayerTopDataTakeFast.take_route rows notBefore rel.host_queue
      net bytes sy now decoded decode
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let clockEvents : List (CallsEv Msg) := [.clockTick t]
    let effective := if now > s.clock then now else s.clock
    obtain ⟨clockRel, clockAt, clockOnTime⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now [] (by simp [tookBelow])
        (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
    have baseRel : TcpTopRel mem laws config key base (l ++ clockEvents) h :=
      tcpTopRel_of_obsEq baseObs (by simpa only [List.append_nil] using clockRel)
    have baseTarget : TargetsRow mem base (.Upward (.Transport proto dg)) at_ row hasFin := by
      have sameRows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
        split <;> rfl
      have sameCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := by
        simpa only [sameRows] using baseObs.2.1
      have sameRow (j : Usize) : mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
        simpa only [sameRows] using baseObs.2.2 j
      obtain ⟨p, d, a, z, n, bs, decoded, sy', hb, haddr, hnet, hbytes,
        hdecode, hsyns, hign, hfind, hslot, hfin⟩ := target
      refine ⟨p, d, a, z, n, bs, decoded, sy', hb, haddr, hnet, hbytes,
        hdecode, hsyns, hign, ?_, ?_, hfin⟩
      · exact TcpLayerTopDataTake.find_for_congr mem s base n _ _ sameCount sameRow _ hfind
      · simpa only [SlotSome, sameCount, sameRow] using hslot
    have effectiveTime : effective.val = t := by
      change effective.val = max now.val (r.latest l)
      rw [← rel.clock_inv.clock_eq]
      unfold effective
      split
      · rename_i earlier
        have h : s.clock.val < now.val := earlier
        omega
      · rename_i later
        have h : ¬ s.clock.val < now.val := later
        omega
    have baseClock : r.clock (l ++ clockEvents) effective = t := by
      have latestClock : r.latest (l ++ clockEvents) = t :=
        TcpLayerTopDataKept.latest_snoc_at
          (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
      change max effective.val (r.latest (l ++ clockEvents)) = t
      rw [effectiveTime, latestClock, Nat.max_self]
    obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy false base effective
        rfl addr network datagram unicast syns ce ⟨baseObs, rfl⟩ baseRel baseClock baseTarget
    obtain ⟨folded, takeFolded, obs⟩ := fold (.Row i) after take
    refine done (es := clockEvents ++ es) ce
      (by simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using takeFolded)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        tcpTopRel_of_obsEq obs post) ?_ ?_
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact clockAt event inClock at' time
      · exact atTime event inStep at' time
    · intro recover
      simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        onTime (clockOnTime recover)

/-- `TakenArriveObl` version of `TcpLayerTopHandshakeSynSentFolded.arrive_synSent_quiet`. -/
theorem arrive_synSent_quiet_taken_of_stamps_off {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {outcome : RxAction}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentQuietOutcome laws s row decoded.fields.flags decoded.fields.acknowledgment outcome)
<<<<<<< HEAD
    (stampsOff : TcpLayerTopHandshakeSynSentFolded.SynSentStampsOff mem laws config key) :
=======
    (stampsOff : row.agreed.stamps = .Off) :
>>>>>>> 09d19984df
    TakenArriveObl mem laws config key s l h now b := by
  refine takenArrive_selected_of_general_step_unicast rel target ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by
    have equal := input.symm.trans hb
    cases equal
    rfl
  subst packet
  rw [addresses] at addr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data
  obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns
  obtain rfl := TcpLayerArrive.ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨cs, reads, rows, notBefore, due⟩ := baseRel.witness
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  have guard : SynSentQuietOutcome laws s row sg.flags sg.ack outcome := by
    rw [flags, ackBits]
    exact controls hb addresses netRead datagram decode
  obtain ⟨spec, received, _, _, _, _, _, _, _, _, _, flagSpec, _, specAck, _, sourcePort, destPort⟩ :=
    decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourTuple
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pair := matched.pair_eq fourTuple
  rw [pair] at remoteAddr localAddr pairNetwork
  let x : Rx :=
    { t := t
      bytes := tcpOcts bytes.val
      arrival := dgArrival dg net spec
      d :=
        { rcvNxt := rxRcvNxt row
          rcvWnd := rxRcvWnd row
          inWindow := spec.isSyn
          tsVal := none
          invalidate := false
          verdict := .outsideWindow
          action := outcome
          ceHonored := false
          queued := ((receiveState inc.agreed inc.proto).map (·.queued)).getD []
          rstEcho := if spec.header.flags.rst then (spec.tsValues.map (·.2)).head? else none } }
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pair, destPort, ← destEq]
      cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pair, sourcePort, ← sourceEq]
      cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads rows inc.pair).mpr
    ⟨at_, row, slot, fourTuple, pair⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have bound := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fourTuple
  obtain ⟨cycle, issUna, unaNext, nextMax, maxLimit, flight, _⟩ := bound
  have cycleValue : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  rw [cycleValue] at cycle
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  obtain ⟨ack, lift, value⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  rw [una] at value
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  have wireBound : sg.ack.val < 4294967296 := by have bound := sg.ack.hBounds; simpa using bound
  have badWire :
      (le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat row.send.iss.val) = true ∨
        lt32 (UInt32.ofNat (row.send.iss.val + 1)) (UInt32.ofNat sg.ack.val) = true) ↔
      ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
    rw [← bad_ack_iff _ _ cycle wireBound, ← value, ← maxEq]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Iff.rfl
  have action : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    have phase := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
    have echoAccepted := TcpLayerTopHandshakeSynSentRecv.rstEchoAccepted_tcp config.receive_bytes key
      inc.agreed inc.proto x
    unfold ActionOk
    rw [phase, echoAccepted]
    dsimp only [x, Rx.seg, dgArrival]
    obtain ⟨iss, _, next, _⟩ := matched.snd_sync fourTuple sent
    rw [iss, next, maxEq, specAck]
    cases outcome <;> simp only [SynSentQuietOutcome] at guard
    case dropSilent =>
      have drop : SynSentDropGuard row sg.flags sg.ack := guard
      have synFalse (notRst : spec.header.flags.rst = false) : spec.header.flags.syn = false := by
        have nativeNotRst := wireRst.symm.trans notRst
        have noSyn := drop.1.resolve_right (fun rst => by rw [nativeNotRst] at rst; cases rst)
        rw [flagSpec]
        exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans (by
          rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noSyn]))
      by_cases ackEnabled : spec.header.flags.ack = true
      · have check := drop.2 (wireAck.symm.trans ackEnabled) ack lift
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
          true_and, Option.getD_some, badWire, check, ← wireRst]
        cases rst : spec.header.flags.rst
        · simp [synFalse rst]
        · simp
      · have ackOff := Bool.eq_false_iff.mpr ackEnabled
        cases rst : spec.header.flags.rst
        · simp [ackOff, synFalse rst]
        · simp [ackOff]
    case reset =>
      have reset : SynSentResetGuard row sg.flags sg.ack := guard
      have good := reset.2.2 ack lift
      have ackEnabled := wireAck.trans reset.1
      have rstEnabled := wireRst.trans reset.2.1
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
        true_and, Option.getD_some, badWire, good, rstEnabled]
    case replyRst =>
      have reply : SynSentReplyResetGuard row sg.flags sg.ack := guard.1
      have bad := reply.2.2 ack lift
      have ackEnabled := wireAck.trans reply.1
      have rstDisabled := wireRst.trans reply.2.1
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
        true_and, Option.getD_some, badWire, bad, rstDisabled]
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    simp [ChallengeArrivalOk, x]
  have echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none := by
    dsimp only [x, Rx.seg, dgArrival]
    by_cases reset : spec.header.flags.rst = true
    · simpa only [reset, ↓reduceIte] using
        TcpLayerTopDataGeneralRxRecv.optionChoice_head (spec.tsValues.map (·.2))
    · simp only [reset, Bool.false_eq_true, ↓reduceIte]
  have returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    change false = true → _
    intro impossible
    cases impossible
  have receivedInput : ∀ n, HostForm.network inc.pair = some n → Received n x.bytes (.accept x.seg) := by
    intro n same
    rw [pairNetwork] at same
    cases same
    exact received
  have readAction : ∀ n, HostForm.network inc.pair = some n →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && n.localGroup) then
        x.d.action = .dropSilent else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro n found
    rw [pairNetwork] at found
    cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicast : (x.seg.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicast, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact action
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerTopHandshakeSpecs.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max effective.val base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due
    rw [callTime] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have notTimeWait : row.state ≠ .TimeWait := by
    rw [state]
    intro impossible
    cases impossible
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only at_ row slot notTimeWait).2
    rw [twFar] at flag
    cases flag
  cases outcome <;> simp only [SynSentQuietOutcome] at guard
  case dropSilent =>
    have drop : SynSentDropGuard row sg.flags sg.ack := guard
    obtain ⟨rowsFinal, take, count, atRow, other⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_drop
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        sent clockAtMax oldClock quietAtClock far unaLimit drop
    have reports : (row.reports.pending || base.reports_owed) = base.reports_owed := by
      cases pending : base.reports_owed
      · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases pending : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    rw [reports, advice] at take
    let afterHost : Tcp M Bf Rn Rw Ow := { base with clock := nativeClock, rows := rowsFinal }
    obtain ⟨related, atTime, onTime⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.synSent_drop_step_rel (s' := afterHost) (n' := nativeClock)
        baseRel reads rows notBefore due slot state sent list matched
        (x := x) (m := m) rfl receivedInput echo
        rfl rfl rfl rfl rfl readAction rfl outside
        clock.symm reading ports returnRoute dispatch challenge
        clockAtMax rfl rfl rfl rfl rfl rfl rfl rfl rfl count other atRow (Nat.le_refl _) oldClock
    rw [clock] at atTime onTime
    exact ⟨at_, afterHost, _, take, related, atTime, onTime⟩
  case reset =>
    have reset : SynSentResetGuard row sg.flags sg.ack := guard
    obtain ⟨after, rows', resetNative, take, count, get, other⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_reset_ack
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        clockAtMax oldClock quietAtClock far unaLimit una reset.1 reset.2.1 reset.2.2
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases has : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound has at_ row slot]
        rfl
      · exact Bool.or_true _
    rw [advice] at take
    let afterHost : Tcp M Bf Rn Rw Ow := { base with clock := nativeClock, rows := rows', reports_owed := true }
    obtain ⟨related, atTime, onTime⟩ :=
      TcpLayerTopHandshakeSynSentResetStep.synSent_reset_step_rel (s' := afterHost)
        baseRel reads rows notBefore due slot state sent list matched resetNative
        (x := x) (m := m) rfl receivedInput echo
        rfl rfl rfl rfl rfl readAction rfl outside
        clock.symm reading ports returnRoute dispatch challenge clockAtMax
        rfl rfl rfl rfl rfl rfl rfl rfl rfl count other get (Nat.le_refl _)
    rw [clock] at related atTime onTime
    exact ⟨at_, afterHost, _, take, related, atTime, onTime⟩
  case replyRst =>
    obtain ⟨reply, originalRoom⟩ := guard
    have room : base.owed_len.val < ((owedLaw laws).view base.owed).length := by
      cases ce
      · have eq := baseObservation.1.1
        have owedEq : base.owed = s.owed :=
          (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed) eq).trans (by split <;> rfl)
        have lenEq : base.owed_len = s.owed_len :=
          (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed_len) eq).trans (by split <;> rfl)
        rw [owedEq, lenEq]
        exact originalRoom
      · have eq := baseObservation.1
        subst base
        exact originalRoom
    have geometry := baseRel.clock_inv
    obtain ⟨after, rowsFinal, ends, present, ecr, tos, item, take, frame, count, atRow, other,
      cap, len, older, queuedItem, endRead, _, tosRead, itemEnds, itemTos, itemHop,
      itemPresent, itemStamp, itemEcho, itemSeq, itemAck, itemFlags⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_reply_reset
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        sent clockAtMax oldClock quietAtClock far unaLimit reply.1 reply.2.1 reply.2.2
        geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt room
<<<<<<< HEAD
        (stampsOff baseRel reads rows slot state sent)
=======
        stampsOff
>>>>>>> 09d19984df
    have endMatch : ends = row.ends :=
      TcpLayerArrive.ok_inj (endRead.symm.trans (ends_of_eq_row_ends reverseNetwork
        sourceEq.symm destEq.symm))
    have tosMatch : tos = row.tos &&& 252#u8 :=
      TcpLayerArrive.ok_inj (tosRead.symm.trans (tx_tos_rst_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := nativeClock, owes := true }))
    let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
    have itemMatches := owedItem_replyRst item x m t present ecr hold matched fourTuple pairNetwork
      (itemEnds.trans endMatch) (itemTos.trans tosMatch) itemHop itemPresent itemStamp itemEcho
      (by change spec.header.ack = UInt32.ofNat item.seq.val; rw [itemSeq, specAck])
      itemAck itemFlags ports.1 ports.2.1
    have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
    have notCrossing :=
      TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
    have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
      noPeer (by change RxAction.replyRst ≠ .process; decide)
      (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl
      (readAction _ pairNetwork) rfl outside
    have phaseEq := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
    have phaseStarted : phase inc.agreed inc.proto ≠ .start := by rw [phaseEq]; decide
    have ackTrue : x.seg.header.flags.ack = true := wireAck.trans reply.1
    have reports : (row.reports.pending || base.reports_owed) = base.reports_owed := by
      cases pending : base.reports_owed
      · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases pending : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    have ip := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
      inc.pair.localSocket.address (entries inc.log ++ [.received x m])
    have pendingAtUna : row.send.una.val < row.send.max.val →
        outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true := by
      intro _
      obtain ⟨iss, sndUna, sndNext, _⟩ := matched.snd_sync fourTuple sent
      have positive : 0 < ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat := by
        rw [sndNext, sndUna, una, maxEq, UInt32.toNat_sub]
        simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
        omega
      unfold outstanding inRange32
      rw [iss, sndUna]
      have dist : SerialArithmetic.distance SerialArithmetic.tcpBits
          (UInt32.ofNat row.send.una.val).toNat (UInt32.ofNat row.send.una.val).toNat = some 0 := by
        unfold SerialArithmetic.distance SerialArithmetic.Valid SerialArithmetic.modulus SerialArithmetic.tcpBits
        have bound := (UInt32.ofNat row.send.una.val).toNat_lt
        simp; omega
      have presentIss : (some (UInt32.ofNat row.send.iss.val)).isSome = true := rfl
      rw [presentIss, Bool.true_and, dist, Option.any_some, decide_eq_true_eq]
      rwa [← sndUna]
    have timeEq : (tcpHostForm config.receive_bytes key).clock (l ++ prelude) effective = t := clock
    have stateFacts := matched.state_sync fourTuple
    have notTw : timeWait inc.agreed inc.proto = false := by rw [stateFacts.1, state]
    have notLastAck : lastAck inc.agreed inc.proto = false := by rw [stateFacts.2.2.1, state]
    have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
        ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
          2147483648 := by
      intro _
      have sync := matched.snd_sync fourTuple sent
      rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ t := by
      intro e member te recorded
      have before := baseRel.clock_inv.host_time_le e member te recorded
      rw [← callTime, clockAtMax]
      exact Nat.le_trans before (Nat.le_max_right _ _)
    obtain ⟨-, -, noPending, -⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads
      (stamp := rstStamp present ecr) (hold := hold) (more := rstMore inc x m)
      reads matched.in_names list pairNetwork hostTimes rfl matched.not_ended
      matched.not_awaiting_rst matched.not_pending_abort notLastAck notTw matched.no_abort_call
      matched.no_pending_obl phaseStarted flightBound matched.path_room
      (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen,
        TcpLayerTopCloseArriveUntaken.netSwap, TcpSegmentRfc.netOf]) rfl
      challenge receive rfl ackTrue
      (fun _ => TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
        (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched))
      notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip
    have matchedAfter := TcpLayerTopHandshakeSynSentConnRstRow.rowMatchesInc_snoc_synSent_connRst
      (bufLaw laws) (runsLaw laws) (t := t) (row := { row with now := nativeClock }) state
      (TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock) rfl ackTrue rfl pendingAtUna noPending
    have step := TcpLayerTopHandshakeConnRstStep.connRst_step_rel
      (s' := after) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
      (more := rstMore inc x m) (item := item) (ow := true)
      baseRel reads rows notBefore due slot (Or.inl state) list matched phaseStarted pairNetwork
      rfl ackTrue
      (fun _ => TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
        (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched))
      notCrossing clock.symm reading ports returnRoute dispatch challenge receive
      (rstHeld_ok _ _) rfl ip (by rw [frame]; exact clockAtMax) (by rw [frame]) cap len room
      older queuedItem (by rw [timeEq]; exact itemMatches) (by rw [frame]) (by rw [frame])
      (by rw [frame]; exact reports) (by rw [frame]; exact advice) (by rw [frame]) (by rw [frame])
      (by rw [frame]; exact count) (fun j ne => by rw [frame]; exact other j ne)
      nativeClock oldClock (by rw [frame]) (by rw [frame]; exact atRow) (fun _ => rfl)
      (by rw [timeEq]; exact matchedAfter)
    obtain ⟨related, atTime, onTime⟩ := step
    rw [clock] at related atTime onTime
    exact ⟨at_, after, _, take, related, atTime, onTime⟩

/-- `TakenArriveObl` version of `TcpLayerTopHandshakeSynSentFolded.arrive_synSent_quiet`. -/
theorem arrive_synSent_quiet_taken {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {outcome : RxAction}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentQuietOutcome laws s row decoded.fields.flags decoded.fields.acknowledgment outcome)
    (stampsOff : row.agreed.stamps = .Off) :
    TakenArriveObl mem laws config key s l h now b :=
  arrive_synSent_quiet_taken_of_stamps_off rel target state sent quiet controls stampsOff

private theorem quiet_synSent_partition {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    {time : Nat} {flags : U8} {wireAck : U32}
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR))
    (unaBound : row.send.una.val < 2 ^ 62)
    (capacity : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) :
    QuietSynSentNonProcess laws s time row flags wireAck ∨
      QuietSynSentFullReset laws s time row flags wireAck ∨
      SynSentProcessGuard row flags wireAck := by
  have withoutReset (noRst : ((flags &&& arrive.RST) != 0#u8) = false)
      (acceptable : ((flags &&& arrive.ACK) != 0#u8) = true →
        ∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
          ((ack <= row.send.iss) || (ack > row.send.max)) = false) :
      QuietSynSentNonProcess laws s time row flags wireAck ∨
        QuietSynSentFullReset laws s time row flags wireAck ∨
        SynSentProcessGuard row flags wireAck := by
    by_cases syn : ((flags &&& arrive.SYN) != 0#u8) = true
    · exact Or.inr (Or.inr ⟨syn, noRst, acceptable⟩)
    · refine Or.inl ⟨sent, quiet, .dropSilent, Or.inl (Bool.eq_false_iff.mpr syn), ?_⟩
      intro ackFlag ack lift
      exact (acceptable ackFlag ack lift).trans noRst.symm
  by_cases ackSet : ((flags &&& arrive.ACK) != 0#u8) = true
  · obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una wireAck unaBound)
    have check : ∀ picked, seq.lift_seq row.send.una wireAck = ok picked →
        ((picked <= row.send.iss) || (picked > row.send.max)) =
        ((ack <= row.send.iss) || (ack > row.send.max)) := by
      intro picked cameFrom
      obtain rfl := TcpLayerArrive.ok_inj (cameFrom.symm.trans lifted)
      rfl
    by_cases bad : ((ack <= row.send.iss) || (ack > row.send.max)) = true
    · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
          fun _ picked native => (check picked native).trans (bad.trans rstSet.symm)⟩
      · have reply : SynSentReplyResetGuard row flags wireAck :=
          ⟨ackSet, Bool.eq_false_iff.mpr rstSet, fun picked native => (check picked native).trans bad⟩
        by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
        · exact Or.inl ⟨sent, quiet, .replyRst, reply, room⟩
        · have full : s.owed_len.val = ((owedLaw laws).view s.owed).length :=
            Nat.le_antisymm capacity (Nat.le_of_not_gt room)
          exact Or.inr (Or.inl ⟨full, sent, quiet, reply⟩)
    · have acceptable := fun picked native => (check picked native).trans (Bool.eq_false_iff.mpr bad)
      by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .reset, ackSet, rstSet, acceptable⟩
      · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun _ => acceptable)
  · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
    · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
        fun ackFlag => False.elim (ackSet ackFlag)⟩
    · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun ackFlag => False.elim (ackSet ackFlag))

/-! ## Section 7: Top-level `arrive_synSent_due_sent` and `arrive_synSent_due` -/

/-- Named post-tick continuations for `arrive_synSent_due_sent` — collecting the
Phase 4 `TickRecordInputs`, `Layer.prepare` totality on the ticked host `after`,
and the open `SynSentProcessGuard` continuation on `after`. -/
structure SynSentDueInputs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  /-- Phase 4 `TickRecordInputs` for any due sent `SYN-SENT` row of `s` at `effNow s now`. -/
  tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l →
    SlotSome mem s slot row → row.state = .SynSent →
    TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row (effNow s now)
  /-- `Layer.prepare` totality for `0 < owed_len` on the ticked host `after`. -/
  prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopRel mem laws config key after l' h →
    0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now)
  /-- Open `SynSentProcessGuard` arm on a ticked quiet `SYN-SENT` row when `0 < after.owed_len.val`. -/
  processOwedPos : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
    0 < after.owed_len.val →
    TcpTopRel mem laws config key after l' h →
    after.clock = effNow s now →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem after slot current →
    current.state = .SynSent →
    current.now = effNow s now →
    current.send.iss.val < current.send.max.val →
    ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) →
    SynSentProcessGuard current decoded.fields.flags decoded.fields.acknowledgment →
    ArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg))
  /-- Open `SynSentProcessGuard` arm (taken) on a ticked quiet `SYN-SENT` row when `after.owed_len.val = 0`
  (the reset ring is empty so no reset reply can block). -/
  processTakenEmptyQueue : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
    after.owed_len.val = 0 →
    TcpTopRel mem laws config key after l' h →
    after.clock = effNow s now →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem after slot current →
    current.state = .SynSent →
    current.now = effNow s now →
    current.send.iss.val < current.send.max.val →
    ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) →
    SynSentProcessGuard current decoded.fields.flags decoded.fields.acknowledgment →
    TakenArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg))
  /-- A sent `SYN-SENT` row has no Timestamps in use. -/
<<<<<<< HEAD
  stampsOff : TcpLayerTopHandshakeSynSentFolded.SynSentStampsOff mem laws config key
=======
  stampsOff : ∀ {at_ : Usize} {row : conn.Conn Bf Rn},
      SlotSome mem s at_ row → row.state = .SynSent → row.agreed.stamps = .Off
>>>>>>> 09d19984df

/-- **Main theorem (sent `<SYN>`):** a decoded unicast transport segment
arriving for a `SYN-SENT` row whose `<SYN>` has already been sent and whose
timer is due at `(tcpHostForm config.receive_bytes key).clock l now` satisfies
`ArriveObl`. -/
theorem arrive_synSent_due_sent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (inputs : SynSentDueInputs mem laws config key s l h now) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      (row.send.iss.val < row.send.max.val ∧
        row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
        row.timers.wake < seq.FAR) →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hss ⟨hsent, hwake_le, hwake_lt⟩
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hss]; exact conn.State.noConfusion)
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max now.val s.clock.val := TcpLayerTopTimersChosen.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce (effNow s now) = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    exact TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r final
      haddr hnet (by cases net <;> exact hunicast) hbytes hsy ceRead (htk_eq.trans htg)
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨cs, reads, rows, nb, due⟩ := rel.witness
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0Rows := rowsInv_of_rowsEquiv heq0_stepped steppedRows
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) := by
    unfold Tcp.step_clock; simp [hs0_clk_eq]
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  have htickInputs := inputs.tickInputs cs slot row reads rows hslot hss
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after,
    afterRel, afterReads, afterRows, afterNB, afterDue, atTick, onTimeTick, outcome⟩ :=
    synSent_arrival_due_tick s0Rel steppedReads s0Rows s0NB s0Due hs0_clk_eq hslot_s0 hss hsent
      ⟨by rw [heff_clk]; exact hwake_le, hwake_lt⟩ htickInputs
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hRel_after : TcpTopRel mem laws config key after (l ++ events) h := by
    simpa only [events, List.append_assoc] using afterRel
  have hAt : (tcpHostForm config.receive_bytes key).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t ht
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t ht
    · exact atTick e h2 t ht
  have hOT : OnTime (tcpHostForm config.receive_bytes key) l events (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec
    simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hRows_after : RowsInv mem laws config key after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterRows
  have hfour_s : HasFourTuple row.state := by rw [hss]; trivial
  have hofferRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  cases outcome with
  | closed _ hcl =>
    exact finish_synSent_due_closed_case rel prepare hofferRead haddr hnet hbytes hdec hsg
      hsy ceRead hign hign_sg hunicast hfind hslot hss hsent (by rw [heff_val]; exact Nat.le_max_left _ _)
      hs0_clk_eq hs0_owed hs0_owed_len s0Rows
      hfind_s0 hslot_s0 htick hframe hslot_after hcl hafter_clk heff_clk hRel_after hAt hOT hpublic
  | synSent _ hss1 hnowEq hsent1 hends hstamp hnotWake hnotFar =>
    have hfour_ss1 : HasFourTuple current.state := by rw [hss1]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_ss1
      hends hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hss1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hss1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := fun hw => hnotWake ⟨hw.1, hw.2⟩
    have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) (effNow s now) =
        (effNow s now).val := by
      unfold Rfc.clock
      rw [← hRel_after.clock_inv.clock_eq, hafter_clk, Nat.max_self]
    have hwf' := (hRows_after.slot_wf slot current hslot_after).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour_ss1
    have huna' : current.send.una.val < 2 ^ 62 := by
      have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
      have hmax_lt := hwf'.2.2.2.2.1
      have : current.send.una.val ≤ current.send.max.val := Nat.le_trans hwf'.2.2.1 hwf'.2.2.2.1
      omega
    rcases quiet_synSent_partition hsent1 hnotWake huna' hRel_after.clock_inv.owed_len_le
        (flags := decoded.fields.flags) (wireAck := decoded.fields.acknowledgment) with
        quiet | full | process
    · -- Branch 1: `QuietSynSentNonProcess` -> `arrive_synSent_quiet_taken` + `arriveObl_of_open_tick_taken`.
      let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
      have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current hasFin :=
        ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec,
          hsy, hign, hfind_after, hslot_after, rfl⟩
      obtain ⟨action, outcomeQuiet⟩ := quiet.2.2
      have htaken : TakenArriveObl mem laws config key after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) := by
        refine arrive_synSent_quiet_taken (outcome := action) hRel_after htarg_after hss1 hsent1
<<<<<<< HEAD
          (by rw [hclkAfter]; exact hnotWake) ?_ inputs.stampsOff
=======
          (by rw [hclkAfter]; exact hnotWake) ?_ (hstamp.trans (inputs.stampsOff hslot hss))
>>>>>>> 09d19984df
        intro proto' dg' src' dst' net' bytes' decoded' transport addresses' network' datagram' decode'
        have sameDatagram : dg' = dg := by cases transport; rfl
        subst dg'
        rw [haddr] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
        rw [hnet] at network'; obtain rfl := Option.some.inj (ok_inj network')
        rw [hbytes] at datagram'; obtain rfl := ok_inj datagram'
        rw [hdec] at decode'
        have sameDecode : decoded = decoded' := by
          have equal := ok_inj decode'; cases equal; rfl
        subst decoded'
        exact outcomeQuiet
      exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
        hnotWakeVal hnotFar hnowEq hRel_after hAt hOT hpublic htaken
    · -- Branch 2: `QuietSynSentFullReset` -> `arrive_synSent_full_reset` + `arriveObl_of_open_tick_owed_pos`.
      have hpos_s : 0 < s.owed_len.val := by
        have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
        have howedEq : (owedLaw laws).view after.owed = (owedLaw laws).view s.owed :=
          congrArg (owedLaw laws).view (hframe.owed.trans hs0_owed)
        have hfullVal : after.owed_len.val = ((owedLaw laws).view after.owed).length := full.1
        rw [hlenEq, howedEq] at hfullVal
        rw [hfullVal]; exact rel.clock_inv.owed_cap_pos
      have hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
        rw [hsg_fl]; exact full.2.2.2.2.1
      have hfull_after : QuietSynSentFullReset laws after
          ((tcpHostForm config.receive_bytes key).clock (l ++ events) (effNow s now))
          current decoded.fields.flags decoded.fields.acknowledgment := by
        rw [hclkAfter]; exact full
      have hobl := TcpLayerTopHandshakeSynSentFolded.arrive_synSent_full_reset (proto := proto)
        hRel_after (inputs.prepareAfter hRel_after) haddr hnet hbytes hdec hunicast hsy hign
        hfind_after hslot_after hss1 hfull_after
      exact arriveObl_of_open_tick_owed_pos rel hfind hslot hss hsent hpos_s prepare hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hRel_after
        hAt hOT hpublic hnoRst hobl
    · -- Branch 3: `SynSentProcessGuard`.
      have hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
        rw [hsg_fl]; exact process.2.1
      have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
      by_cases hpos_s : 0 < s.owed_len.val
      · have hpos_after : 0 < after.owed_len.val := by rw [hlenEq]; exact hpos_s
        have hobl := inputs.processOwedPos proto dg src dst net bytes decoded sy slot current
          hpos_after hRel_after hafter_clk haddr hnet hbytes hdec hunicast hsy hign
          hfind_after hslot_after hss1 hnowEq hsent1 hnotWake process
        exact arriveObl_of_open_tick_owed_pos rel hfind hslot hss hsent hpos_s prepare hs0_clk
          hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hRel_after
          hAt hOT hpublic hnoRst hobl
      · have hzero_after : after.owed_len.val = 0 := by rw [hlenEq]; omega
        have htaken := inputs.processTakenEmptyQueue proto dg src dst net bytes decoded sy slot current
          hzero_after hRel_after hafter_clk haddr hnet hbytes hdec hunicast hsy hign
          hfind_after hslot_after hss1 hnowEq hsent1 hnotWake process
        exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
          hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
          hnotWakeVal hnotFar hnowEq hRel_after hAt hOT hpublic htaken

/-- **Wrapper matching `TcpLayerTopAssemblyDischarges.connected_synSent_live`'s
`synSentDue` parameter verbatim:** dispatches unsent rows (`send.max ≤ send.iss`)
to `unsent` and sent due rows to `arrive_synSent_due_sent`. -/
theorem arrive_synSent_due {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (inputs : SynSentDueInputs mem laws config key s l h now) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
        row.timers.wake < seq.FAR) →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hss hwake
  by_cases hsent : row.send.iss.val < row.send.max.val
  · exact arrive_synSent_due_sent rel prepare inputs proto dg src dst net bytes decoded sy slot row
      haddr hnet hbytes hdec hunicast hsy hign hfind hslot hss ⟨hsent, hwake⟩
  · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hss (Nat.le_of_not_gt hsent)

#print axioms synSent_sent_controlOnly
#print axioms synSent_next_listener
#print axioms find_for_after_same_ends
#print axioms take_general_obsEq_of_open_tick
#print axioms arriveObl_of_open_tick_taken
#print axioms arriveObl_of_open_tick_owed_pos
#print axioms synSent_arrival_due_tick
#print axioms finish_synSent_due_closed_case
#print axioms takenArrive_selected_of_general_step_unicast
#print axioms arrive_synSent_quiet_taken
#print axioms arrive_synSent_due_sent
#print axioms arrive_synSent_due

end TcpLayerTopHandshakeSynSentDue
