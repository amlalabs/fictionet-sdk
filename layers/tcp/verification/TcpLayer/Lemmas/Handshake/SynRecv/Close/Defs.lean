import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Host
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # A passive SYN-RECEIVED row's `toListen` arrival closes it: the step's shape

RFC 9293 §3.10.7.4 (second and fourth checks): a passive SYN-RECEIVED row
that takes a reset or an in-window SYN returns to LISTEN. When another slot
already holds a LISTEN row on the same port with an overlapping bound,
`Tcp.settle_listen` closes the returned row in place (`close_row`), and the
host rule `ToListenOk` ends the record's log with the arrival with no next
log. The slot keeps the record, now CLOSED; no report and no reply.

* `closeCs`: the record's logs after the step, `init ++ [endInc inc x m]`.
* `CloseStep`: every fact about the host state, the row before and the CLOSED
  row after that the invariant step reads.
* Slot bookkeeping, the records named, the other slots' `RowMatchesInc`.
* `close_clock`, `close_queue`: `ClockInv` and `HostQueueInv` after the step.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCloseDefs

/-- The record's logs after the step: the last one ended with the arrival. -/
def closeCs (cs : Nat → List (Inc Msg)) (nm : Nat) (init : List (Inc Msg))
    (inc : Inc Msg) (x : Rx) (m : RecvMore) : Nat → List (Inc Msg) :=
  fun n => if n = nm then init ++ [endInc inc x m] else cs n

variable {M Bf Rn Rw Ow : Type}

/-- What the step that ends record `slotRecordId at_ row`'s log with the
arrival `x` and closes the slot reads: the row and its log before, the
arrival, the ended log, the host state after (`s'`), and the CLOSED row after
(`row2`). -/
structure CloseStep (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (now : U64) (at_ : Usize) (row row2 : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg) (x : Rx) (m : RecvMore) : Prop where
  -- The row and its record before the arrival.
  slot : SlotSome mem s at_ row
  syn_recv : row.state = .SynReceived
  passive : row.opened = conn.Opened.Passive
  not_tw : row.reopen.from_tw = false
  cs_nm : cs (slotRecordId at_ row) = init ++ [inc]
  match0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc
  -- The arrival.
  act : x.d.action = .toListen
  xt : x.t = (tcpHostForm config.receive_bytes key).clock l now
  fits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
    x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
    m.localAddress = inc.pair.localSocket.address
  dispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair)
  -- Another record listens on an overlapping binding (`ToListenOk`'s `blocked`).
  blocked : ∃ aw, awaitsAt (slotRecordId at_ row) (toHostLog l) = some aw ∧
    otherListenerAt cs (toHostLog l) (slotRecordId at_ row) aw
  -- The ended log.
  inc1_ok : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
  inc1_closed : ∃ net, network inc.pair = some net ∧
    EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries (endInc inc x m).log) inc.start.isReopened ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (endInc inc x m).log) inc.start.isReopened
  inc1_syns_ws : TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
      ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
      ∀ s2 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)
  -- The host state after.
  clk : s'.clock.val = max (callTime now) s.clock.val
  owed : s'.owed = s.owed
  owed_start : s'.owed_start = s.owed_start
  owed_len : s'.owed_len = s.owed_len
  key_eq : s'.key = s.key
  turn : s'.turn = s.turn
  reports_owed : s'.reports_owed = s.reports_owed
  advice_owed : s'.advice_owed = s.advice_owed
  deferred_mask : s'.deferred_mask = s.deferred_mask
  deferred_at : s'.deferred_at = s.deferred_at
  host_generation : s'.generation = s.generation := by first | rfl | assumption
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j
  at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row2)
  -- The CLOSED row after.
  closed : row2.state = .Closed
  generation : row2.generation = row.generation
  reset : row2.reset = row.reset
  owes : row2.owes = (match row2.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true)
  reports : row2.reports = row.reports
  retrans : row2.retrans = { row.retrans with first_handoff := .None }
  timers : row2.timers = conn.Timers.NONE
  user_timeout_at : row2.user_timeout_at = seq.FAR
  keep_alive_at : row2.keep_alive_at = seq.FAR
  keep_alive_owed : row2.keep_alive_owed = conn.KeepAlive.No
  rtt_config : row2.rtt_config = row.rtt_config
  user_timeout_ms : row2.user_timeout_ms = row.user_timeout_ms
  keep_alive_ms : row2.keep_alive_ms = row.keep_alive_ms
  idle : row2.idle = row.idle
  ack_delay_ms : row2.ack_delay_ms = row.ack_delay_ms
  challenge_count : row2.challenge.count = 0#u32
  tw_at_far : row2.tw_at_far = false
  recv_edge : row2.recv.edge = row.recv.edge
  recv_next : row2.recv.next = row.recv.next
  rx_wf : RingWf (bufLaw laws) row2.recv_buffer
  tx_wf : RingWf (bufLaw laws) row2.send_buffer
  rx_storage : row2.recv_buffer.storage = row.recv_buffer.storage
  tx_storage : row2.send_buffer.storage = row.send_buffer.storage
  early_rows : row2.early.rows = row.early.rows
  early_len : row2.early.len = 0#usize
  sacked_rows : row2.sacked.rows = row.sacked.rows
  sack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row2
  deferred_zero : (row2.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  cold : ColdMaskSound row2
  now_le : row2.now.val ≤ s'.clock.val

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {now : U64} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}

private theorem some_ok_inj {α : Type} {a b : α}
    (h : (Result.ok (some a) : Result (Option α)) = Result.ok (some b)) : a = b := by
  have := congrArg Result.match h
  simpa using this

/-! ## The record's logs -/

theorem closeCs_nm (cs0 : Nat → List (Inc Msg)) (nm : Nat) :
    closeCs cs0 nm init inc x m nm = init ++ [endInc inc x m] := by
  simp [closeCs]

theorem closeCs_ne (cs0 : Nat → List (Inc Msg)) {nm n : Nat} (h : n ≠ nm) :
    closeCs cs0 nm init inc x m n = cs0 n := by
  simp [closeCs, h]

theorem closeInc_proto : (endInc inc x m).proto = inc.proto ++ [.received x] :=
  TcpLayerTopHandshakeSynRecvToListen.proto_snoc_rx inc.toConn x m

theorem close_ended (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m) :
    ended (endInc inc x m).proto = true := by
  rw [closeInc_proto]
  exact TcpLayerTopHandshakeSynRecvToListen.ended_snoc_toListen inc.proto x H.act

/-- Membership in the record's logs after the step. -/
theorem close_mem_cases {nm nm0 : Nat} {inc0 : Inc Msg}
    (hcs_nm : cs nm = init ++ [inc])
    (hinc0 : inc0 ∈ closeCs cs nm init inc x m nm0) :
    (nm0 = nm ∧ inc0 = endInc inc x m) ∨ (inc0 ∈ cs nm0 ∧ (nm0 = nm → inc0 ∈ init)) := by
  by_cases heq : nm0 = nm
  · subst heq
    rw [closeCs_nm] at hinc0
    simp only [List.mem_append, List.mem_singleton] at hinc0
    rcases hinc0 with hp | rfl
    · exact Or.inr ⟨by rw [hcs_nm]; exact List.mem_append_left _ hp, fun _ => hp⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rw [closeCs_ne cs heq] at hinc0
    exact Or.inr ⟨hinc0, fun h => absurd h heq⟩

/-! ## Slots -/

theorem close_slot_at (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m) :
    SlotSome mem s' at_ row2 := by
  obtain ⟨n, hn, hlt, _⟩ := H.slot
  exact ⟨n, by rw [H.count]; exact hn, hlt, H.at_row⟩

theorem close_slot_rel (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m) :
    ∀ i r0, SlotSome mem s' i r0 → (i = at_ ∧ r0 = row2) ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
  intro i r0 ⟨n, hn, hlt, hr⟩
  by_cases hi : i = at_
  · subst hi; rw [H.at_row] at hr; exact Or.inl ⟨rfl, (some_ok_inj hr).symm⟩
  · rw [H.other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← H.count]; exact hn, hlt, hr⟩

theorem close_slot_fwd (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m) :
    ∀ i r0, SlotSome mem s i r0 → (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
  intro i r0 ⟨n, hn, hlt, hr⟩
  by_cases hi : i = at_
  · subst hi; obtain ⟨_, _, _, hr0⟩ := H.slot; rw [hr0] at hr
    exact Or.inl ⟨rfl, (some_ok_inj hr).symm⟩
  · exact Or.inr ⟨hi, n, by rw [H.count]; exact hn, hlt, by rw [H.other i hi]; exact hr⟩

theorem close_slot_old_eq (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    {r0 : conn.Conn Bf Rn} (hs : SlotSome mem s at_ r0) : r0 = row := by
  obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := H.slot
  rw [hr0] at hr1; exact (some_ok_inj hr1).symm

theorem close_recId (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m) :
    slotRecordId at_ row2 = slotRecordId at_ row := by
  simp only [slotRecordId, H.generation]

theorem close_other_id_ne (_H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m) :
    ∀ i (r0 : conn.Conn Bf Rn), i ≠ at_ → slotRecordId i r0 ≠ slotRecordId at_ row := by
  intro i r0 hi heq
  have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
      { row := at_, generation := row.generation } := tcpNameId_inj heq
  exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)

/-! ## The host log -/

theorem close_names (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m) :
    ∀ n, n ∈ names (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])) ↔
      n ∈ names (toHostLog l) := by
  intro n
  rw [TcpLayerTopHandshakeSynRecvEndNextHost.endNext_toHostLog,
    TcpLayerTopHandshakeHostLog.names_append, List.mem_append]
  simp only [names, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun h0 => h0.elim id (fun heq => heq ▸ H.match0.in_names), Or.inl⟩

/-- An untouched slot's row matches its log against the host log with the arrival. -/
theorem close_matchOther (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m) :
    ∀ i r0 inc0, i ≠ at_ →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws)
        (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) (slotRecordId i r0) r0 inc0 := by
  intro i r0 inc0 hne_i hm0
  have hne_id : slotRecordId at_ row ≠ slotRecordId i r0 := (close_other_id_ne H i r0 hne_i).symm
  have hsub_eq : subLog (slotRecordId i r0)
        (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])) =
      subLog (slotRecordId i r0) (toHostLog l) := by
    rw [TcpLayerTopHandshakeSynRecvEndNextHost.endNext_toHostLog,
      TcpLayerTopHandshakeHostLog.subLog_append]
    simp [subLog, hne_id]
  exact { hm0 with
    in_names := (close_names H _).mpr hm0.in_names
    listen_sync := fun hlis => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm0.listen_sync hlis
      refine ⟨h1, h2, h3, ?_, h5, by rw [hsub_eq]; exact h6⟩
      rw [TcpLayerTopHandshakeSynRecvEndNextHost.endNext_toHostLog,
        TcpLayerTopDataRfc.awaitsAt_snoc_nonOpen (slotRecordId i r0) (slotRecordId at_ row) _ _ rfl]
      exact h4
    syn_recv_listen_carried := fun hs hop htw => by
      have h := hm0.syn_recv_listen_carried hs hop htw
      dsimp only at h ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      refine ⟨h1, h2, h3, h4, ?_, h6, h7⟩
      rw [TcpLayerTopHandshakeSynRecvEndNextHost.endNext_toHostLog,
        TcpLayerTopDataRfc.awaitsAt_snoc_nonOpen (slotRecordId i r0) (slotRecordId at_ row) _ _ rfl]
      exact h5 }

/-- The row of a slot whose record's last log is `c` matches `c`, read off
`RowsInv.slot_wf`, when the row is not CLOSED. -/
theorem slot_match_of_rowsInv (hRows : RowsInv mem laws config key s cs l)
    {i : Usize} {r0 : conn.Conn Bf Rn} {c : Inc Msg} (hs : SlotSome mem s i r0)
    (hlast : (cs (slotRecordId i r0)).getLast? = some c) (hne : r0.state ≠ .Closed) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 c := by
  have hwf := hRows.slot_wf i r0 hs
  cases hst : r0.state with
  | Closed => exact absurd hst hne
  | Listen =>
    obtain ⟨_, c', hg, hm, _⟩ := hwf.listener hst
    rw [hlast] at hg; obtain rfl := Option.some.inj hg; exact hm
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck
  | TimeWait =>
    have hft : HasFourTuple r0.state := by rw [hst]; trivial
    obtain ⟨_, hg, hm, _⟩ := (hwf.connected hft).matched
    rw [hlast] at hg; obtain rfl := Option.some.inj hg; exact hm

/-- An active slot after the step is an untouched slot as it was: the slot
`at_` is CLOSED. -/
theorem close_active (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hRows : RowsInv mem laws config key s cs l) :
    ∀ i r0 inc0, ActiveRowInc mem laws s' (closeCs cs (slotRecordId at_ row) init inc x m)
        (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) i r0 inc0 →
      i ≠ at_ ∧ ActiveRowInc mem laws s cs l i r0 inc0 := by
  intro i r0 inc0 hact_i
  rcases close_slot_rel H i r0 hact_i.1 with ⟨rfl, rfl⟩ | ⟨hne_i, hs⟩
  · exact absurd H.closed hact_i.2.1
  · have hcs_eq : closeCs cs (slotRecordId at_ row) init inc x m (slotRecordId i r0) =
        cs (slotRecordId i r0) := closeCs_ne cs (close_other_id_ne H i r0 hne_i)
    have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by rw [← hcs_eq]; exact hact_i.2.2.1
    exact ⟨hne_i, hs, hact_i.2.1, hgl, slot_match_of_rowsInv hRows hs hgl hact_i.2.1⟩

/-! ## `ClockInv` -/

theorem close_clock (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hclk : ClockInv mem laws config.receive_bytes key s l) :
    ClockInv mem laws config.receive_bytes key s'
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  set r := tcpHostForm config.receive_bytes key
  set t := r.clock l now
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max (callTime now) s.clock.val
    rw [Rfc.clock, ← hclk.clock_eq]
  have hle_l : r.latest l ≤ t := TcpLayerTopDataKept.latest_le_clock l now
  have hev_time : (endEv (slotRecordId at_ row) inc.pair x m).time = some t := by
    simp only [endEv, CallsEv.time, HostEv.time, Ev.time, Entry.time, H.xt]; rfl
  have hlat1 : r.latest (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) = t :=
    TcpLayerTopDataKept.latest_snoc_at hle_l hev_time
  have hnd : NonDecreasing (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
    refine TcpLayerTopDataKept.nonDecreasing_snoc (t := t) hclk.non_decreasing
      (fun e0 he0 te hte => TcpLayerTopDataKept.time_le_clock_of_mem now he0 hte) ?_
    intro te hte
    rw [hev_time] at hte; exact (Option.some.inj hte).symm
  refine hclk.frame [.log, .clock, .rows] ?_ ?_
  · clock_same
    case key => exact H.key_eq
    case clockLe => rw [H.clk]; omega
    case owed => exact H.owed
    case owedLen => exact H.owed_len
    case owedStart => exact H.owed_start
    case turn => exact H.turn
    case count => exact H.count
    case deferredMask => exact H.deferred_mask
    case deferredAt => exact H.deferred_at
  · clock_rest
    case clock_lt_far => rw [H.clk]; exact hclk.call_max_lt_far now
    case non_decreasing => exact hnd
    case clock_eq => rw [H.clk, hlat1, ht_val]
    case host_time_le =>
      intro e0 he0 ta hta
      rw [TcpLayerTopHandshakeSynRecvEndNextHost.endNext_toHostLog, List.mem_append] at he0
      rcases he0 with he0 | he0
      · exact Nat.le_trans (hclk.host_time_le e0 he0 ta hta) (by rw [H.clk]; omega)
      · simp only [List.mem_singleton] at he0; subst he0
        simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
        rw [← hta, H.xt]; change t ≤ s'.clock.val; rw [ht_val, H.clk]
    case row_now_le =>
      intro i r0 hs'
      rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact H.now_le
      · exact Nat.le_trans (hclk.row_now_le i r0 hs) (by rw [H.clk]; omega)
    case row_ecn_hold_clock =>
      intro i r0 hs'
      rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, old⟩
      · intro four
        rw [H.closed] at four
        exact four.elim
      · exact (hclk.row_ecn_hold_clock i r0 old).clock_mono
          (by rw [H.clk]; exact Nat.le_max_right _ _)
    case row_fresh_isn =>
      intro i r0 hs'
      rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, old⟩
      · exact FreshIsnClock.of_closed H.closed
      · exact (hclk.row_fresh_isn i r0 old).clock_mono
          (by rw [H.clk]; exact Nat.le_max_right _ _)

/-! ## `HostQueueInv` -/

theorem close_queue (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hRows : RowsInv mem laws config key s cs l)
    (hq : HostQueueInv mem laws s l) :
    HostQueueInv mem laws s' (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  have hne_cl : row.state ≠ .Closed := by rw [H.syn_recv]; intro h; cases h
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row H.slot hne_cl
  have howed_l' : owedState (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    obtain ⟨ost, host, -⟩ := hq.owed_match
    rw [show owedFrom OwedState.empty l = some ost from host]
    simp [owedFrom, HostCalls.owedStep, endEv, noDeferredReply]
  have hprs_l' : pendingReports (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) =
      pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match
    rw [show pendingReportsFrom [] l = some prs from hprs]
    simp [pendingReportsFrom, reportsStep, endEv]
  have hrpr : rowPendingReports row2 = rowPendingReports row := by
    unfold rowPendingReports; rw [H.reports]
  have hrec' := close_recId H
  obtain ⟨ost, host, hlen_ost, hrep_ost, hnodup_ab, hab_fwd, hab_bwd⟩ := hq.owed_match
  obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq.pending_reports_match
  refine ⟨⟨ost, by rw [howed_l']; exact host, by rw [H.owed_len]; exact hlen_ost,
      fun k hk => by rw [H.owed, H.owed_start]; exact hrep_ost k (by rw [← H.owed_len]; exact hk),
      hnodup_ab, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nm0 entry hmem
    obtain ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi, hrid, hrst0, hom⟩ := hab_fwd nm0 entry hmem
    rcases close_slot_fwd H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi'⟩
    · rw [hlive_rst] at hrst0; cases hrst0
    · exact ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi', hrid, hrst0, hom⟩
  · intro i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi hrst0
    rcases close_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · rw [H.reset, hlive_rst] at hrst0; cases hrst0
    · exact hab_bwd i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi0 hrst0
  · rintro ⟨i, r0, hsi, hne0, hdef_ne⟩
    rw [H.deferred_mask]
    rcases close_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · exact absurd H.closed hne0
    · exact hq.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef_ne⟩
  · intro i r0 hsi hne0 hdef_ne
    rw [H.deferred_at]
    rcases close_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · exact absurd H.closed hne0
    · exact List.mem_append_left _ (hq.deferred_row_logged i r0 hsi0 hne0 hdef_ne)
  · intro i r0 hsi hne0 hdef_ne
    rw [H.deferred_at]
    rcases close_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · exact absurd H.closed hne0
    · exact hq.deferred_tw_live i r0 hsi0 hne0 hdef_ne
  · intro hdo; rw [H.owed_len]; exact hq.deferred_owed_imp (by rw [← H.deferred_mask]; exact hdo)
  · rw [H.deferred_mask]; exact hq.deferred_mask_bits
  · intro hdm0; rw [H.deferred_at]; exact hq.deferred_at_far (by rw [← H.deferred_mask]; exact hdm0)
  · intro hro i r0 hsi
    have hro0 : s.reports_owed = false := by rw [← H.reports_owed]; exact hro
    rcases close_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · rw [H.reports]; exact hq.reports_owed_sound hro0 i row H.slot
    · exact hq.reports_owed_sound hro0 i r0 hsi0
  · intro hadv i r0 hsi
    have hadv0 : s.advice_owed = false := by rw [← H.advice_owed]; exact hadv
    rcases close_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
    · rw [H.retrans]; exact hq.advice_owed_sound hadv0 i row H.slot
    · exact hq.advice_owed_sound hadv0 i r0 hsi0
  · refine ⟨prs, by rw [hprs_l']; exact hprs, hnodup_prs, fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
    · rcases close_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
      · rw [hrpr, H.reports]; exact hpend_iff i row H.slot
      · exact hpend_iff i r0 hsi0
    · rw [hprs_iff nm0 rp]
      constructor
      · rintro ⟨i, r0, hsi, hrid, hrp⟩
        rcases close_slot_fwd H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi'⟩
        · exact ⟨i, row2, close_slot_at H, by rw [hrec']; exact hrid, by rw [hrpr]; exact hrp⟩
        · exact ⟨i, r0, hsi', hrid, hrp⟩
      · rintro ⟨i, r0, hsi, hrid, hrp⟩
        rcases close_slot_rel H i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
        · exact ⟨i, row, H.slot, by rw [← hrec']; exact hrid, by rw [← hrpr]; exact hrp⟩
        · exact ⟨i, r0, hsi0, hrid, hrp⟩

end TcpLayerTopHandshakeSynRecvCloseDefs
