import RfcFormTcpReading
import RfcFormTcpInPlace
import RfcFormTcpHeldReadings
import TcpProtoSpec.WireRoundTrip
import TcpLayer.Top.StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Alive.OweKeepAlive
import TcpLayer.Inv.TopInv.ListenerDiffserv
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Ring.Read
import TcpLayer.Lemmas.Timers.Waits

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

abbrev Bl :=
  fictionet_interface_datagrams.Up
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))

abbrev Ab :=
  fictionet_interface_streams.Notice
    fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError

abbrev Rf :=
  fictionet_interface_datagrams.PortUnreachable
    (fictionet_interface_datagrams.Datagram (Slice U8))

abbrev Ur := fictionet_interface_streams.tcp.TcpError
abbrev Rd := fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading
abbrev Nr := fictionet_interface_datagrams.SendRefusal

abbrev HostQ := fictionet_interface_streams.tcp.TcpHostCall × Slice U8
abbrev HostA := fictionet_interface_streams.tcp.TcpHostAnswer × List U8

abbrev LayerEv :=
  Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf HostQ HostA Nr

variable {M Bf Rn Rw Ow : Type}

/-- The translated `Takes` instance for `Tcp`. -/
abbrev tcpTakes (mem : memory.Memory M Bf Rn Rw Ow) :=
  Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple
    mem

/-- The unified host API (`Api.admits := True`): the in-place caller's call
(`TcpProtoSpec.HostCalls.inPlaceCall`) over translated `Tcp.host_call`. -/
def tcpHostApi (mem : memory.Memory M Bf Rn Rw Ow) :
    Api (Tcp M Bf Rn Rw Ow) HostQ HostA where
  call := fun s now q => TcpProtoSpec.HostCalls.inPlaceCall mem s now q
  admits := fun _ _ => True

/-- A host call that moves no octets: neither SEND nor RECEIVE. -/
def MovesNoOctets : fictionet_interface_streams.tcp.TcpHostCall → Prop
  | .SendWritten .. => False
  | .ReceiveRead .. => False
  | _ => True

/-- A call that moves no octets is the host call as it is, with no octets in the answer. -/
theorem tcpHostApi_call_other (mem : memory.Memory M Bf Rn Rw Ow) {s : Tcp M Bf Rn Rw Ow}
    {now : U64} {c : fictionet_interface_streams.tcp.TcpHostCall} {data : Slice U8}
    (hc : MovesNoOctets c) :
    (tcpHostApi mem).call s now (c, data) = (do
      let (ans, s') ← Tcp.host_call mem s now c
      ok ((ans, []), s')) := by
  cases c <;> simp_all [MovesNoOctets, tcpHostApi, inPlaceCall]

/-! ## Pure helper predicates over rows, rings, reports, and ends -/

/-- Row slot `i` in `s.rows` holds `some row` (with `i.val < count`). -/
def SlotSome (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (i : Usize) (row : conn.Conn Bf Rn) : Prop :=
  ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
    i.val < n.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row)

/-- Canonical `HostForm` record ID for row slot `i` at its current `generation`. -/
def slotRecordId {Bf Rn : Type} (i : Usize) (row : conn.Conn Bf Rn) : Nat :=
  tcpNameId { row := i, generation := row.generation }

/-- The numbers of a ring agree: it holds no more than its size, which is at most `MAX_HALF`, and starts inside it. -/
def RingSized {B : Type} (r : ring.Ring B) : Prop :=
  let cap := r.size.val
  cap ≤ Usize.max / 2 ∧
  r.len.val ≤ cap ∧
  (cap > 0 → r.start.val < cap) ∧
  (cap = 0 → r.start.val = 0 ∧ r.len.val = 0)

/-- An emptied ring. -/
theorem RingSized.cleared {B : Type} {r : ring.Ring B} (sized : RingSized r) :
    RingSized { r with start := 0#usize, len := 0#usize } :=
  ⟨sized.1, Nat.zero_le _, id, fun _ => ⟨rfl, rfl⟩⟩

/-- The numbers of a ring agree, and its storage is as long as its size says. -/
structure RingWf {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) : Prop where
  sized : RingSized r
  stored : (lw.view r.storage).length = r.size.val

theorem RingWf.size_eq {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {r : ring.Ring B} (wf : RingWf lw r) : r.size = Slice.len (lw.view r.storage) :=
  UScalar.eq_of_val_eq (by rw [Slice.len_val, wf.stored])

theorem RingWf.read {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {r : ring.Ring B} (wf : RingWf lw r) : TcpEffect.RingRead bR r := by
  intro octets read
  cases Library.ok_inj ((lw.as_ref _).symm.trans read)
  exact wf.stored

/-- Logical octet at offset `k` (`0 ≤ k < r.len.val`) of ring buffer `r`. -/
noncomputable def ringByteAt {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (k : Nat) : UInt8 :=
  let s := lw.view r.storage
  let cap := s.length
  if cap = 0 then 0
  else UInt8.ofNat (s.val.getD ((r.start.val + k) % cap) 0#u8).val

/-- Sequence position of the first byte stored in `row.send_buffer` (`iss + 1`
while the initial SYN is unacknowledged, `una` once synchronized). -/
def textStart {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  max row.send.una.val (row.send.iss.val + 1)

/-- An advancing send acknowledgement cannot move the first buffered
position backwards. The first buffered position is at or above SND.UNA. -/
theorem textStart_bounds_of_ack {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    (iss : after.send.iss = before.send.iss) (una : before.send.una.val ≤ after.send.una.val) :
    textStart before ≤ textStart after ∧ after.send.una.val ≤ textStart after := by
  unfold textStart
  rw [iss]
  exact ⟨max_le (una.trans (Nat.le_max_left _ _)) (Nat.le_max_right _ _), Nat.le_max_left _ _⟩

/-- The flight bound of `RowsInv.slot_wf` without the FIN's octet. -/
theorem span_of_room {m u f : Nat} {P : Prop} (h : m - u + f ≤ 1073741826 ∧ P) :
    m - u ≤ 1073741826 := by
  have := h.1; omega

/-- The flight bound survives SND.UNA rising. -/
theorem room_span_mono {m u u' r : Nat} (hu : u ≤ u') (h : m - u + r ≤ 1073741826) :
    m - u' + r ≤ 1073741826 := by
  omega

/-- A released row retains the FIN-WAIT-2 setting read at its release entry, which comes after a protocol event. -/
def OrphanReleaseRecorded {Message B E : Type} (row : conn.Conn B E)
    (tr : List (Entry Message)) : Prop :=
  ∃ j t, tr[j]? = some (.user t .release) ∧
    (settingsNow tcpEndpointConfig (tr.take j)).finTimeoutMs = row.settings.fin_timeout_ms.val ∧ proj (tr.take j) ≠ []

theorem OrphanReleaseRecorded.append {Message B E : Type} {row next : conn.Conn B E}
    {tr es : List (Entry Message)} (release : OrphanReleaseRecorded row tr)
    (setting : next.settings.fin_timeout_ms = row.settings.fin_timeout_ms) :
    OrphanReleaseRecorded next (tr ++ es) := by
  obtain ⟨j, t, entry, read, begun⟩ := release
  have inLog := (List.getElem?_eq_some_iff.1 entry).1
  exact ⟨j, t, by rwa [List.getElem?_append_left inLog],
    by rw [List.take_append_of_le_length (Nat.le_of_lt inLog), setting]; exact ⟨read, begun⟩⟩

theorem OrphanReleaseRecorded.before_received {Message B E : Type}
    {row next : conn.Conn B E} {tr es : List (Entry Message)} {x : Rx} {m : RecvMore}
    (release : OrphanReleaseRecorded next (tr ++ .received x m :: es))
    (reactions : ∀ e ∈ es, e.isReaction = true)
    (setting : next.settings.fin_timeout_ms = row.settings.fin_timeout_ms) :
    OrphanReleaseRecorded row tr := by
  obtain ⟨j, t, entry, read, begun⟩ := release
  have before : j < tr.length := by
    by_contra outside
    rw [List.getElem?_append_right (Nat.le_of_not_gt outside)] at entry
    rcases List.mem_cons.1 (List.mem_of_getElem? entry) with impossible | reaction
    · cases impossible
    · cases reactions _ reaction
  rw [List.getElem?_append_left before] at entry
  rw [List.take_append_of_le_length (Nat.le_of_lt before)] at read begun
  exact ⟨j, t, entry, read.trans (congrArg UScalar.val setting), begun⟩

theorem OrphanReleaseRecorded.snoc_release {Message B E : Type} {row : conn.Conn B E}
    {tr : List (Entry Message)} {t : Nat}
    (setting : row.settings.fin_timeout_ms.val = (settingsNow tcpEndpointConfig tr).finTimeoutMs)
    (begun : proj tr ≠ []) : OrphanReleaseRecorded row (tr ++ [.user t .release]) := by
  refine ⟨tr.length, t, ?_, ?_⟩
  · simp [List.getElem?_append_right (Nat.le_refl tr.length)]
  · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    exact ⟨setting.symm, begun⟩

/-- The row and its incarnation agree on the exact programmed deadline,
including whether the deadline lands on the final clock. -/
def OrphanDeadlineMatches {Message B E : Type} (row : conn.Conn B E) (inc : Inc Message) : Prop :=
  let tr := entries inc.log
  ∃ j n releaseTime entry deadline,
    OrphanDeadlineAt tcpEndpointConfig inc.agreed tr tr.length j n releaseTime entry deadline ∧
    row.timers.time_wait.val = min deadline seq.FAR.val ∧
    row.tw_at_far = decide (deadline = seq.FAR.val)

/-- A record update carries the deadline forward or establishes it as the timer arms. -/
abbrev OrphanDeadlineStep {Message B E : Type}
    (before after : conn.Conn B E) (old new : Inc Message) : Prop :=
  (before.orphaned = true → before.state = .FinWait2 → OrphanDeadlineMatches before old) →
  after.orphaned = true → after.state = .FinWait2 → OrphanDeadlineMatches after new

theorem OrphanDeadlineStep.of_state {Message B E : Type}
    {before after : conn.Conn B E} {old new : Inc Message}
    (state : after.state ≠ .FinWait2) : OrphanDeadlineStep before after old new :=
  fun _ _ waiting => (state waiting).elim

/-- An orphan FIN-WAIT-2 row reads its deadline from its own latest incarnation. -/
def OrphanDeadlineRead {Message B E : Type} (history : List (Inc Message)) (row : conn.Conn B E) : Prop :=
  ∀ inc, history.getLast? = some inc →
    row.orphaned = true → row.state = .FinWait2 → OrphanDeadlineMatches row inc

theorem OrphanDeadlineMatches.of_timer_frame {Message B E : Type} {row next : conn.Conn B E} {inc : Inc Message}
    (matched : OrphanDeadlineMatches row inc)
    (timer : next.incarnation.timers.time_wait = row.incarnation.timers.time_wait)
    (marker : next.incarnation.tw_at_far = row.incarnation.tw_at_far) :
    OrphanDeadlineMatches next inc := by
  obtain ⟨j, n, releaseAt, entry, deadline, history, stored, atFar⟩ := matched
  exact ⟨j, n, releaseAt, entry, deadline, history, (congrArg UScalar.val timer).trans stored,
    marker.trans atFar⟩

theorem OrphanDeadlineRead.of_frame {Message B E : Type} {row next : conn.Conn B E}
    {history : List (Inc Message)} (read : OrphanDeadlineRead history row)
    (state : next.state = row.state) (owner : next.orphaned = row.orphaned)
    (timer : next.incarnation.timers.time_wait = row.incarnation.timers.time_wait)
    (marker : next.incarnation.tw_at_far = row.incarnation.tw_at_far) :
    OrphanDeadlineRead history next := by
  intro inc last released waiting
  exact (read inc last (owner ▸ released) (state ▸ waiting)).of_timer_frame timer marker

theorem OrphanDeadlineRead.of_noClosingTimer {Message B E : Type} {row : conn.Conn B E} {history : List (Inc Message)}
    (none : row.state ≠ .FinWait2 ∨ row.orphaned = false) : OrphanDeadlineRead history row := by
  intro _ _ released state
  exact False.elim (none.elim (fun notWait => notWait state) (fun owned => by rw [owned] at released; cases released))

/-- The shared closing timer has no reason to be armed on this row. -/
abbrev ClosingTimerInactive {B E : Type} (row : conn.Conn B E) : Prop :=
  row.state ≠ .TimeWait ∧ (row.state ≠ .FinWait2 ∨ row.orphaned = false)

/-- Whether `row`'s `State` has a full 4-tuple (`Ends`). -/
def HasFourTuple : conn.State → Prop
  | .Closed | .Listen => False
  | _ => True

/-- Convert translated `conn.Bound` to `Option AddressesRoutes.Address`. -/
def boundToAddr : conn.Bound → Option AddressesRoutes.Address
  | .Any => none
  | .V4 a => some (.v4 a.bv)
  | .V6 a => some (.v6 a.bv)

/-- Pending reports in native drain order. The R1 report comes first when
an abort was queued with it; the abandoned-SEND notice comes last. -/
def rowPendingReports {Bf Rn : Type} (row : conn.Conn Bf Rn) : List Report :=
  let close := match row.reports.close with
    | .None => []
    | .Normal => [.closedNormally]
    | .Aborted => [.aborted]
    | .Refused => [.refused]
    | .UserTimeout => [.userTimeout]
    | .Closing => [.closing]
  let urgent := if row.reports.urgent then [.urgent row.reports.urgent_remaining.val] else []
  let icmp := if row.reports.icmp.active then
    [.icmp row.reports.icmp.ipv6 row.reports.icmp.kind.val row.reports.icmp.code.val]
    else []
  let r1 := if row.reports.r1 then [.excessiveRetransmission] else []
  let abandoned := if 0 < row.reports.abandoned.val then [.abandoned row.reports.abandoned.val] else []
  match row.reports.close with
  | .Aborted => r1 ++ close ++ urgent ++ icmp ++ abandoned
  | _ => close ++ urgent ++ icmp ++ r1 ++ abandoned

/-- Cached incremental checksum constant and max segment length invariant
(required by `TcpLayerCalls.take_dispatch_rfc`, `TcpLayerSegmentOut`, and
`TcpLayerSegmentFin`). -/
def TxChecksumAndMtuOk {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (∃ pc, fictionet_proto_tcp.segment.pseudo_const row.ends.network = ok pc ∧
    row.tx_base_sum.val = pc.val + row.ends.local_port.val + row.ends.remote_port.val) ∧
  fictionet_proto_tcp.segment.max_segment_len row.ends.network = ok row.tx_max_len

/-- Congestion control well-formedness (`Congestion` + `Cubic`):
* `c.mss.val ≤ 65535`: prevents `2*mss`/`3*mss`/`4*mss` overflow while allowing
  `send_mss = 0` on tiny peer MSS + Timestamps (RFC 9293 §3.7.1).
* `cwnd` may reach `0` during NewReno partial-ACK deflation (`recovery_ack`).
* `seq.CYCLE.val ≤ c.recover.val < seq.LIMIT.val`: lifted sequence range. -/
def CongestionWf (c : congestion.Congestion) (_cb : congestion.Cubic) : Prop :=
  c.mss.val ≤ 65535 ∧
  seq.CYCLE.val ≤ c.recover.val ∧
  c.recover.val < seq.LIMIT.val

/-- Row is either ready to transmit (`owes = true`) or currently deferred by the
layer below (`COLD_DEFERRED` bit set in `cold_mask`). -/
def RowReadyOrDeferred {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.owes = true ∨ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0

/-- Convert a per-row `Reset.Owed` payload into its corresponding `Owed` wire
reset record (`ack = 0`, `flags = RST`). -/
def abortResetOwed (ends : conn.Ends) (seqNo : U32) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32) : Owed :=
  { ends := ends, seq := seqNo, ack := 0#u32, flags := arrive.RST, syn_mss := 0#u16, tos := tos, hop_limit := hop,
    ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr, goes_first := false }

/-- A row at either side of the handshake whose first SYN has yet to go. -/
def FirstSynPending {B E : Type} (row : conn.Conn B E) : Prop :=
  (row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) ∧
  row.incarnation.send.max = row.incarnation.send.iss

/-- `cm` with `COLD_DEFERRED` and `COLD_IW` cleared: `COLD_DEFERRED` clear, `COLD_TX` and
`COLD_RX` kept. -/
theorem clear_deferred_iw_bits (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) =
      (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) =
      (cm.val &&& conn.COLD_RX.val) := by
  have hn : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) : U8).val = 243 := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq]; decide
  have hd : conn.COLD_DEFERRED.val = 4 := conn.COLD_DEFERRED_val
  have ht : conn.COLD_TX.val = 1 := conn.COLD_TX_val
  have hr : conn.COLD_RX.val = 2 := conn.COLD_RX_val
  rw [UScalar.val_and, hn, hd, ht, hr, Nat.and_assoc, Nat.and_assoc, Nat.and_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (243 : Nat) &&& 4 = 0 by decide, Nat.and_zero]
  · rw [show (243 : Nat) &&& 1 = 1 by decide]
  · rw [show (243 : Nat) &&& 2 = 2 by decide]

/-- Clearing `COLD_DEFERRED` and `COLD_IW` keeps `COLD_LIMITED`. -/
theorem clear_deferred_iw_limited (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_LIMITED.val) =
      (cm.val &&& conn.COLD_LIMITED.val) := by
  have hn : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) : U8).val = 243 := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq]; decide
  have hl : conn.COLD_LIMITED.val = 16 := conn.COLD_LIMITED_val
  rw [UScalar.val_and, hn, hl, Nat.and_assoc, show (243 : Nat) &&& 16 = 16 by decide]

/-- Clearing `COLD_DEFERRED` and `COLD_IW` twice is clearing them once. -/
theorem clear_deferred_iw_idem (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) =
      (cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and, Nat.and_assoc, Nat.and_self]

/-! ### `rowRepairHistory` across appended entries that grow nothing -/

theorem repairHist_reactionEnd_append {M : Type} (tr es : List (Entry M)) (i : Nat)
    (h : reactionEnd tr i < tr.length) : reactionEnd (tr ++ es) i = reactionEnd tr i := by
  unfold reactionEnd at h ⊢
  dsimp only at h ⊢
  have hlen : ((tr.drop (i + 1)).takeWhile Entry.isReaction).length < (tr.drop (i + 1)).length := by
    rw [List.length_drop]; omega
  rw [List.drop_append_of_le_length (by omega), List.takeWhile_append]
  split
  · rename_i heq; exact absurd heq (Nat.ne_of_lt hlen)
  · rfl

theorem repairHist_foldl_max_ge (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons y l ih => exact Nat.le_trans (Nat.le_max_left a y) (ih (max a y))

theorem repairHist_foldl_max_range_add (n m : Nat) (P Q : Nat → Bool) (F G : Nat → Option Nat)
    (hPQ : ∀ k < n, P k = Q k) (hFG : ∀ k < n, F k = G k) :
    (((List.range n).filter Q).filterMap G).foldl max 0 ≤
      (((List.range (n + m)).filter P).filterMap F).foldl max 0 := by
  rw [List.range_add, List.filter_append, List.filterMap_append, List.foldl_append]
  have h1 : ((List.range n).filter P).filterMap F = ((List.range n).filter Q).filterMap G := by
    rw [List.filter_congr (fun k hk => hPQ k (List.mem_range.mp hk))]
    apply List.filterMap_congr
    intro k hk
    exact hFG k (List.mem_range.mp (List.mem_filter.mp hk).1)
  rw [h1]
  exact repairHist_foldl_max_ge _ _

theorem repairHist_takeWhile_le {α : Type} (p : α → Bool) (l : List α) (k : Nat) (e : α)
    (h : l[k]? = some e) (hp : p e = false) : (l.takeWhile p).length ≤ k := by
  induction l generalizing k with
  | nil => cases h
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [List.takeWhile_cons, hp]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      rw [List.takeWhile_cons]
      split
      · simp only [List.length_cons]; exact Nat.succ_le_succ (ih k h)
      · simp

/-- The queued FIN position before peer FIN completion. A marker outside
the receive window or left over after completion does not describe queued data. -/
def keptPeerFin {Bf Rn : Type} (row : conn.Conn Bf Rn) : Option UInt32 :=
  if row.recv.fin = false ∧ row.recv.next.val ≤ row.recv_cold.early_fin.val ∧
      row.recv_cold.early_fin.val < row.recv.edge.val then
    some (UInt32.ofNat row.recv_cold.early_fin.val)
  else none

/-- Octet `y` belongs to the segment that triggered the next ACK (`sackTrigger`) and that
segment did not advance the Acknowledgment Number: `SackState.newest` of RFC 2018 sections 4
and 8 for the log `tr`. -/
def newestOctet (a : TcpProtoSpec.Agreed) (tr : List TcpProtoSpec.Event) (y : UInt32) : Bool :=
  match TcpProtoSpec.sackTrigger a tr with
  | some t => !t.advancedAck && TcpProtoSpec.inRange32 t.firstSeq t.len y
  | none => false

theorem keptPeerFin_none_iff {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    keptPeerFin row = none ↔
      ¬ (row.recv.fin = false ∧ row.recv.next.val ≤ row.recv_cold.early_fin.val ∧
        row.recv_cold.early_fin.val < row.recv.edge.val) := by
  unfold keptPeerFin
  split <;> simp_all

/-- A suffix that records no successful SET leaves every setting unchanged. -/
theorem settingsNow_append_noSettings {M : Type} (tr es : List (Entry M))
    (h : ∀ e ∈ es, e.setting = false) :
    settingsNow tcpEndpointConfig (tr ++ es) = settingsNow tcpEndpointConfig tr := by
  show Settings.read _ (tr ++ es) = Settings.read _ tr
  rw [Settings.read_append, Settings.read_of_noSettings _ _ h]

/-- The setting reads of a row against its connection log. -/
abbrev RowSettingsRead {M B E : Type} (row : conn.Conn B E) (tr : List (Entry M)) : Prop :=
  row.settings.offer_timestamps = (Settings.read {} tr).timestamps ∧
  row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig tr ∧
  row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig tr ∧
  row.settings.fin_timeout_ms.val = (settingsNow tcpEndpointConfig tr).finTimeoutMs ∧
  row.settings.listener_tos.val = 4 * listenerDiffserv tr

theorem RowSettingsRead.of_log_reads {M B E : Type} {row next : conn.Conn B E}
    {tr es : List (Entry M)} (old : RowSettingsRead row tr)
    (same : next.settings = row.settings)
    (defaults : Settings.read {} es = Settings.read {} tr)
    (configured : settingsNow tcpEndpointConfig es = settingsNow tcpEndpointConfig tr)
    (listener : listenerDiffserv es = listenerDiffserv tr) : RowSettingsRead next es := by
  unfold RowSettingsRead
  rw [same, defaults, listener]
  unfold challengeLimitNow challengeIntervalNow
  rw [configured]
  exact old

/-- Entries without a successful SET call keep the future Timestamps offer,
challenge ACK settings, the FIN-WAIT-2 interval and the listener's Diffserv field. -/
theorem settingsReads_append_noSettings {M : Type} (a a' : Agreed) (r r' : Bool)
    (tr es : List (Entry M)) (h : ∀ e ∈ es, e.setting = false) :
    tsOfferSetting a' (tr ++ es) r' = tsOfferSetting a tr r ∧
    challengeLimitNow tcpEndpointConfig (tr ++ es) = challengeLimitNow tcpEndpointConfig tr ∧
    challengeIntervalNow tcpEndpointConfig (tr ++ es) =
      challengeIntervalNow tcpEndpointConfig tr ∧
    (settingsNow tcpEndpointConfig (tr ++ es)).finTimeoutMs =
      (settingsNow tcpEndpointConfig tr).finTimeoutMs ∧
    listenerDiffserv (tr ++ es) = listenerDiffserv tr := by
  have defaults : Settings.read {} (tr ++ es) = Settings.read {} tr := by
    rw [Settings.read_append, Settings.read_of_noSettings _ _ h]
  have configured := settingsNow_append_noSettings tr es h
  exact ⟨congrArg Settings.timestamps defaults, congrArg Settings.challengeLimit configured,
    congrArg Settings.challengeIntervalMs configured, congrArg Settings.finTimeoutMs configured,
    listenerDiffserv_append_noSettings tr es h⟩

/-- An ACK owed for RCV.NXT itself: its serial window is the offered window. -/
theorem owedWindow_self (x e : Nat) (h : e - x ≤ 1073741824) :
    (UInt32.ofNat x - UInt32.ofNat x).toNat + (e - x) < 2147483648 := by
  rw [UInt32.sub_self, UInt32.toNat_zero]
  omega

private theorem cappedDeadline_le_of_lt {required clock cap : Rat}
    (finite : clock < cap) (bound : min required cap ≤ clock) : required ≤ clock := by
  by_cases fits : required ≤ cap
  · rwa [min_eq_left fits] at bound
  · rw [min_eq_right (le_of_lt (lt_of_not_ge fits))] at bound
    exact (not_le_of_gt finite bound).elim

/-- A finite native timer covers the full interval carried by its capped deadline. -/
theorem ecnDeadline_le_of_finite {required : Rat} {timer : U64}
    (finite : timer.val < seq.FAR.val)
    (bound : min required (seq.FAR.val : Rat) ≤ (timer.val : Rat)) :
    required ≤ (timer.val : Rat) :=
  cappedDeadline_le_of_lt (by exact_mod_cast finite) bound

theorem rto_clock_near_max {clock rto : Nat} (rtoBound : rto ≤ 60000)
    (saturated : seq.FAR.val ≤ clock + max 1000 rto) : seq.FAR.val / 2 ≤ clock := by
  have far : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  rw [far] at saturated ⊢
  omega

/-- A saturated retransmission deadline is either explained by the current
RTO or by a pacing hold allocated near the host clock limit. -/
def RtoProgressClock {Bf Rn : Type} (row : conn.Conn Bf Rn) (clock : U64) : Prop :=
  seq.FAR.val ≤ clock.val + max 1000 row.rtt.rto.val ∨
    (row.ecn.timer_hold = true ∧ seq.FAR.val / 2 ≤ clock.val)

theorem RtoProgressClock.of_frame {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (progress : RtoProgressClock before beforeClock)
    (rto : before.rtt.rto.val ≤ after.rtt.rto.val)
    (hold : before.ecn.timer_hold = true → after.ecn.timer_hold = true)
    (clock : beforeClock.val ≤ afterClock.val) : RtoProgressClock after afterClock :=
  progress.imp
    (fun bound => by omega)
    (fun ⟨held, near⟩ => ⟨hold held, near.trans clock⟩)

theorem RtoProgressClock.clock_mono {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (progress : RtoProgressClock row beforeClock)
    (clock : beforeClock.val ≤ afterClock.val) : RtoProgressClock row afterClock :=
  progress.of_frame le_rfl id clock

theorem RtoProgressClock.unheld {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {clock : U64} (progress : RtoProgressClock row clock) (off : row.ecn.timer_hold = false) :
    seq.FAR.val ≤ clock.val + max 1000 row.rtt.rto.val :=
  progress.resolve_right (fun held => by rw [off] at held; cases held.1)

theorem RtoProgressClock.near_max {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {clock : U64} (progress : RtoProgressClock row clock) (rtoBound : row.rtt.rto.val ≤ 60000) :
    seq.FAR.val / 2 ≤ clock.val :=
  progress.elim (rto_clock_near_max rtoBound) And.right

section ProbeClock

variable {M : Type}

/-! ## The zero-window probe clock (`rtoProbeSince`) across one log entry

`RowMatchesInc.retrans_sync` reads the probe clock as the spec's `rtoProbeSince`:
the probe clock of a first segment the layer below deferred, else the time of
the first zero-window probe. These lemmas carry it across entries. -/

/-- The probe clock depends only on the deferred origin and the probe count. -/
theorem rtoProbeSince_congr {a a' : Agreed} {tr tr' : List (Entry M)} {y : UInt32}
    (horigin : deferredRtoOrigin a' tr' = deferredRtoOrigin a tr)
    (hprobe : probeTransmissions a' tr' y = probeTransmissions a tr y) :
    rtoProbeSince a' tr' y = rtoProbeSince a tr y := by
  unfold rtoProbeSince
  rw [horigin, hprobe]

/-- A segment that the layer below sent, other than a probe of the closed window, keeps the
probe clock when it keeps the probe count. -/
theorem rtoProbeSince_snoc_sent (a : Agreed) (tr : List (Entry M)) (x : Tx) (m : SendMore)
    (y : UInt32) (plain : isWindowProbe a tr x.seg = false)
    (hprobe : probeTransmissions a (tr ++ [.sent x m]) y = probeTransmissions a tr y) :
    rtoProbeSince a (tr ++ [.sent x m]) y = rtoProbeSince a tr y :=
  rtoProbeSince_congr (deferredRtoOrigin_snoc_plain a tr x m plain) hprobe

end ProbeClock

/-- The reduction marker covers the log's last reduction (RFC 3168 section
6.1.2: "the TCP sender's congestion window should be reduced only once in
response to a series of dropped and/or CE packets from a single window of
data"): under the guard `G` (ECN agreed, or SYN-SENT, where ECN may still be
agreed), at the log's last reduction offset `off` the octets past
`reduced_until` up to the data end, counted from ISS + 1 at least (the SYN's
own window, which a timeout before the SYN goes out also reduces), were all
sent after that reduction. With the data sent at most the data acknowledged
plus the octets in flight, a reduced window then has SND.UNA below
`reduced_until` or the data end at most `reduced_until`
(`reduced_window_guard`). -/
def MarkerCovers {M : Type} (G : Prop) (a : Agreed) (tr : List (Entry M)) (de iss ru : Nat) : Prop :=
  G → ∀ off, lastReductionOffset a tr = some off → off + (max de (iss + 1) - ru) ≤ sentNew a tr

/-- conn.rs `window_offered` on naturals: the window kept (RCV.NXT + RCV.WND where it was), the
free room once it grew by the update step (RFC 9293 section 3.8.6.2.2), and near the lifted
sequence ceiling the largest window keeping the right edge below `LIMIT - 1`. -/
def wndOf (room kept next shift step : Nat) : Nat :=
  if room = kept then kept
  else if kept + step ≤ room then
    if 4611686018427387904 - 2 ^ 31 ≤ next then
      if next + min room (65535 * 2 ^ shift) < 4611686018427387904 - 1 then room
      else 4611686018427387904 - 2 - next
    else room
  else kept

/-- The window a segment announces for an offer `w`, in octets: `w` scaled down by
Rcv.Wind.Shift, capped at 65535, scaled back up (RFC 7323 section 2.3). -/
def wndScaled (w shift : Nat) : Nat := (min (w >>> shift) 65535) <<< shift

theorem wndScaled_le (w sh : Nat) : wndScaled w sh ≤ w := by
  unfold wndScaled
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)).trans (Nat.div_mul_le_self _ _)

theorem wndScaled_mono {a b : Nat} (sh : Nat) (h : a ≤ b) : wndScaled a sh ≤ wndScaled b sh := by
  unfold wndScaled
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.mul_le_mul_right _ (min_le_min (Nat.div_le_div_right h) (Nat.le_refl _))

theorem wndScaled_min (w sh : Nat) : wndScaled (min w (65535 * 2 ^ sh)) sh = wndScaled w sh := by
  unfold wndScaled
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  by_cases hw : w ≤ 65535 * 2 ^ sh
  · rw [Nat.min_eq_left hw]
  · rw [Nat.min_eq_right (a := w) (b := 65535 * 2 ^ sh) (by omega), Nat.mul_div_cancel _ (Nat.two_pow_pos sh)]
    have : 65535 ≤ w / 2 ^ sh := (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr (by omega)
    rw [Nat.min_eq_right this]; simp

/-- `snd_sync`'s last conjunct: with the peer's SYN `ps` taken and no window
update yet (`wnd = none`), the row's SND.WL1 is IRS, its SND.WL2 (on the wire)
the initial WL2 of the spec's update test (`initialWl2`: ISS on a passive open,
the SYN's SEG.ACK when it arrived in SYN-SENT, native arrive.rs SYN-SENT ->
SYN-RECEIVED storing it with the CYCLE offset), and the SYN's sequence number
is IRS. One `ps` binder, so the conjunct names `peerSyn` once; the row's fields are
arguments, so rewriting them reaches the conjunct. -/
def WndUnsetSync (wl1 irs wl2 iss : U64) (ps : Option Rx)
    (wnd : Option (UInt32 × UInt32 × Nat)) : Prop :=
  ∀ p, ps = some p → wnd = none →
    wl1 = irs ∧
    UInt32.ofNat wl2.val = initialWl2 p (UInt32.ofNat iss.val) ∧
    p.seg.header.seq = UInt32.ofNat irs.val

theorem prefixesAux_append {α : Type} (acc l r : List α) :
    prefixesAux acc (l ++ r) = prefixesAux acc l ++ prefixesAux (acc ++ l) r := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x xs ih =>
    simp only [List.cons_append, prefixesAux, ih (acc ++ [x]), List.append_assoc,
      List.singleton_append, List.nil_append]

theorem peerInitialSyn_append (p q : List Event) :
    peerInitialSyn (p ++ q) = (peerInitialSyn p).or (peerInitialSyn q) := by
  unfold peerInitialSyn rxs
  rw [List.filterMap_append, List.find?_append]
  cases (List.filterMap Event.rx? p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) <;> rfl

/-- Appending an event other than an accepted initial SYN keeps the first accepted peer SYN. -/
theorem peerInitialSyn_snoc_of {p : List Event} {e : Event}
    (h : ∀ x, e = .received x → (x.seg.isInitialSyn && x.d.action == .process) = false) :
    peerInitialSyn (p ++ [e]) = peerInitialSyn p := by
  rw [peerInitialSyn_append]
  have h1 : peerInitialSyn [e] = none := by
    cases e
    case received x => simp [peerInitialSyn, rxs, Event.rx?, h x rfl]
    all_goals simp [peerInitialSyn, rxs, Event.rx?]
  rw [h1]; cases peerInitialSyn p <;> rfl

/-- Appending to a log that has accepted a peer SYN keeps it. -/
theorem peerInitialSyn_append_of_some {p q : List Event} {s : Segment}
    (h : peerInitialSyn p = some s) : peerInitialSyn (p ++ q) = some s := by
  rw [peerInitialSyn_append, h]; rfl

theorem prefixesAux_snd_mem {α : Type} (acc l : List α) :
    ∀ pe ∈ prefixesAux acc l, pe.2 ∈ l := by
  induction l generalizing acc with
  | nil => intro pe h; cases h
  | cons x xs ih =>
    intro pe h
    simp only [prefixesAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ pe h)

theorem optionChoice_isEmpty {α : Type} {vs : List α} {o : Option α} (h : OptionChoice vs o) :
    vs.isEmpty = o.isNone := by
  cases o with
  | none => simp only [OptionChoice] at h; subst h; rfl
  | some v =>
    simp only [OptionChoice] at h
    cases vs with
    | nil => cases h
    | cons _ _ => rfl

/-- The log is in TIME-WAIT with its ISS chosen. Once true it stays true over every later
entry but a processed arrival (`TcpLayerTopStreamClosed.twLive_snoc`): sending keeps SND.UNA,
the FINs taken and sent stay, and a processed arrival may advance SND.UNA only where SND.NXT
allows. -/
def twLive (a : Agreed) (p : List Event) : Bool :=
  timeWait a p && (sndState a p).iss.isSome

theorem withPrefix_snoc_inv (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  have haux : ∀ (acc xs : List Event), withPrefixAux acc (xs ++ [e]) =
      withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [withPrefixAux]
    | cons u v ih =>
      simp only [List.cons_append, withPrefixAux]; rw [ih (acc ++ [u])]; simp [List.append_assoc]
  simpa [withPrefix] using haux [] p

/-- After a received segment whose reply is not withheld the ACK credit is positive (RFC 5681
section 4.2). -/
theorem ackAllowance_snoc_received_pos (a : Agreed) (p : List Event) (x : Rx)
    (answered : x.replyWithheld = false) :
    0 < (ackAllowance a (p ++ [.received x])).1 := by
  unfold ackAllowance
  rw [withPrefix_snoc_inv, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, answered, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

theorem withPrefix_snoc_latch (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    TcpProtoSpec.withPrefix (p ++ [e]) = TcpProtoSpec.withPrefix p ++ [(p, e)] := by
  have haux : ∀ acc xs, TcpProtoSpec.withPrefixAux acc (xs ++ [e]) =
      TcpProtoSpec.withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
    intro acc xs; induction xs generalizing acc with
    | nil => simp [TcpProtoSpec.withPrefixAux]
    | cons u v ihv =>
      simp only [List.cons_append, TcpProtoSpec.withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
        List.singleton_append, List.nil_append]
  simpa [TcpProtoSpec.withPrefix] using haux [] p

theorem needsAck_taken {a : Agreed} {p : List TcpProtoSpec.Event} {x : TcpProtoSpec.Rx}
    (h : TcpProtoSpec.needsAck a p x = true) : x.taken = true := by
  unfold TcpProtoSpec.needsAck at h
  exact (Bool.and_eq_true _ _ |>.mp h).1

theorem withPrefixAux_snoc_inv (acc p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    TcpProtoSpec.withPrefixAux acc (p ++ [e]) =
      TcpProtoSpec.withPrefixAux acc p ++ [(acc ++ p, e)] := by
  induction p generalizing acc with
  | nil => simp [TcpProtoSpec.withPrefixAux]
  | cons u p ih =>
    simp only [List.cons_append, TcpProtoSpec.withPrefixAux]
    rw [ih (acc ++ [u])]
    simp [List.append_assoc]

theorem receiveState_snoc_inv (a : Agreed) (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    TcpProtoSpec.receiveState a (p ++ [e]) =
      TcpProtoSpec.receiveStep a (TcpProtoSpec.receiveState a p) (p, e) := by
  unfold TcpProtoSpec.receiveState TcpProtoSpec.withPrefix
  rw [withPrefixAux_snoc_inv, List.foldl_append]
  simp

/-- Crossing SYNs include a processed peer SYN. -/
theorem peerSyn_isSome_of_crossingSyns {p : List TcpProtoSpec.Event}
    (h : TcpProtoSpec.crossingSyns p = true) : (TcpProtoSpec.peerSyn p).isSome = true := by
  unfold TcpProtoSpec.crossingSyns at h
  rw [Bool.and_eq_true] at h
  obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp h.2
  unfold TcpProtoSpec.peerSyn
  rw [Option.isSome_iff_ne_none, Ne, List.find?_eq_none]
  intro none
  apply none r hr
  simp only [TcpProtoSpec.Segment.isInitialSyn, Bool.and_eq_true] at hp
  simp [TcpProtoSpec.Segment.isSyn, hp.1.1, hp.2]

/-- A received segment that is not a processed SYN keeps the peer's SYN. -/
theorem peerSyn_snoc_rx_keep (p : List TcpProtoSpec.Event) (x : TcpProtoSpec.Rx)
    (h : x.seg.isSyn = false ∨ x.d.action ≠ .process) :
    TcpProtoSpec.peerSyn (p ++ [.received x]) = TcpProtoSpec.peerSyn p := by
  have hx : (x.seg.isSyn && x.d.action == .process) = false := by
    rcases h with h | h
    · rw [h, Bool.false_and]
    · rw [beq_false_of_ne h, Bool.and_false]
  unfold TcpProtoSpec.peerSyn TcpProtoSpec.rxs
  rw [List.filterMap_append, List.find?_append]
  simp [TcpProtoSpec.Event.rx?, List.find?_cons, hx]

/-- An event that is not a received segment keeps the peer's SYN. -/
theorem peerSyn_snoc_nonRx_keep (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event)
    (h : ∀ x, e ≠ .received x) : TcpProtoSpec.peerSyn (p ++ [e]) = TcpProtoSpec.peerSyn p := by
  cases e with
  | received x => exact absurd rfl (h x)
  | _ => unfold TcpProtoSpec.peerSyn; simp [TcpProtoSpec.rxs, List.filterMap_append, TcpProtoSpec.Event.rx?]

/-- An event that is not a sent segment keeps our SYNs. -/
theorem ourSyns_snoc_nonSent_keep (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event)
    (h : ∀ tx, e ≠ .sent tx) : TcpProtoSpec.ourSyns (p ++ [e]) = TcpProtoSpec.ourSyns p := by
  cases e with
  | sent tx => exact absurd rfl (h tx)
  | _ => simp [TcpProtoSpec.ourSyns, TcpProtoSpec.txs, List.filterMap_append, TcpProtoSpec.Event.tx?]

/-- A sent segment without SYN keeps our SYNs. -/
theorem ourSyns_snoc_sent_keep (p : List TcpProtoSpec.Event) (tx : TcpProtoSpec.Tx)
    (h : tx.seg.isSyn = false) :
    TcpProtoSpec.ourSyns (p ++ [.sent tx]) = TcpProtoSpec.ourSyns p := by
  simp [TcpProtoSpec.ourSyns, TcpProtoSpec.txs, List.filterMap_append, TcpProtoSpec.Event.tx?, h]

/-- Marking `COLD_RX` (the R1 write of `retransmit_timeout`) leaves the
`COLD_DEFERRED` bit as it was. -/
theorem or_cold_rx_deferred (m : U8) :
    ((m ||| conn.COLD_RX).val &&& conn.COLD_DEFERRED.val) = (m.val &&& conn.COLD_DEFERRED.val) := by
  have hor : (m ||| conn.COLD_RX).val = m.val ||| conn.COLD_RX.val := rfl
  have hrx : conn.COLD_RX.val = 2 := conn.COLD_RX_val
  have hdef : conn.COLD_DEFERRED.val = 4 := conn.COLD_DEFERRED_val
  rw [hor, hrx, hdef, Nat.and_or_distrib_right]
  have h24 : (2 &&& 4 : Nat) = 0 := by decide
  rw [h24, Nat.or_zero]

end TcpLayerTopInv

namespace TcpLayerTopTimersTickSlot

open TcpLayerTopInv

/-- Native fields that the TIME-WAIT restore copies from the saved incarnation. -/
structure SavedRestoreWf (sv : conn.Incarnation) (nowv : Nat) : Prop where
  rtt_config : sv.rtt_config =
    { granularity := 1#u64, initial_rto := 1000#u64,
      minimum := 1000#u64, maximum := some 60000#u64 }
  r2_syn_ms : sv.retrans.r2_syn_ms = conn.r2SynMs
  tx_checksum_mtu :
    (∃ pc, fictionet_proto_tcp.segment.pseudo_const sv.ends.network = ok pc ∧
      sv.tx_base_sum.val = pc.val + sv.ends.local_port.val + sv.ends.remote_port.val) ∧
    fictionet_proto_tcp.segment.max_segment_len sv.ends.network = ok sv.tx_max_len
  una_since : sv.retrans.una_since.val ≤ nowv
  retry_since : sv.retrans.retry_since.val ≤ nowv
  probe_since : sv.retrans.probe_since = seq.FAR ∨ sv.retrans.probe_since.val ≤ nowv
  probe_clear : sv.keep_alive_owed = .No
  repair_sack_sync : sv.congestion.repair = .Sack → sv.agreed.sack = .On

end TcpLayerTopTimersTickSlot

namespace TcpLayerTopInv

/-- The ISS of a reopened incarnation (RFC 6191 section 2, RFC 9293 section
3.6.1 MAY-2 condition (1)): before its first SYN is planned the ISS is still
due and nothing is sent (`start_sending`, user.rs); once `plan_row` seats it
(`seat_syn_iss`, lib.rs) it lies above the saved SND.MAX - 1 in 32-bit serial
order, and it is kept across a deferred send (user.rs:267/309). -/
def ReopenSeatIss {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (row.incarnation.isn = conn.Isn.Due ∧ row.send.max = row.send.iss) ∨
    TcpProtoSpec.lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
      (UInt32.ofNat row.send.iss.val) = true

/-- An owed keep-alive is due (`alive.rs::keep_alive_due` sets `Owed` once `keep_alive_at`,
`keepAliveDeadline`, is reached, and only an arrival, the keep-alive going out or a SETTING
call clears it): its interval has passed since `keep_alive_from`, before `FAR`, and an RTO has
passed since the previous keep-alive (`last_keep_alive`, `FAR` before any). In a state that sends
keep-alives, with no closed window to probe, it goes at once, unless the layer below put the row off. -/
def KaOwedDue {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.keep_alive_owed = conn.KeepAlive.Owed → row.send.max = row.send.una →
    (row.probes_unanswered.val = 0 →
      row.keep_alive_from.val + row.keep_alive_ms.val ≤ row.now.val ∧
      row.keep_alive_from.val + row.keep_alive_ms.val < seq.FAR.val) ∧
    (row.last_keep_alive ≠ seq.FAR → row.last_keep_alive.val + row.rtt.rto.val ≤ row.now.val) ∧
    (TcpEffect.KeepAliveReady row → RowReadyOrDeferred row)

/-- No keep-alive owed: nothing to be due. -/
theorem KaOwedDue.of_no {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.keep_alive_owed = conn.KeepAlive.No) : KaOwedDue row := by
  intro ho; rw [h] at ho; cases ho

/-- The persist timer runs with nothing in flight, for what waits to be sent. It can also hold a retry at the next
host millisecond, when the byte budget of the timestamps holds back output. -/
def PersistWake {Bf Rn : Type} (clock : U64) (row : conn.Conn Bf Rn) : Prop :=
  row.timers.persist ≠ seq.FAR →
    (row.send.max = row.send.una ∧ TcpLayerTopTimersWaits.Waits row) ∨ row.timers.persist.val ≤ clock.val + 1

theorem PersistWake.clock_mono {Bf Rn : Type} {before after : U64} {row : conn.Conn Bf Rn}
    (wake : PersistWake before row) (clock : before.val ≤ after.val) : PersistWake after row :=
  fun finite => (wake finite).imp_right (·.trans (Nat.add_le_add_right clock 1))

/-- Frame: the row keeps its persist timer and what waits. -/
theorem PersistWake.of_frame {Bf Rn : Type} {clock : U64} {before after : conn.Conn Bf Rn}
    (wake : PersistWake clock before) (persist : after.timers.persist = before.timers.persist := by rfl)
    (send : after.send = before.send := by rfl) (len : after.send_buffer.len = before.send_buffer.len := by rfl) :
    PersistWake clock after := fun finite => by
  rw [persist, send]
  exact (wake (persist ▸ finite)).imp_left (.imp_right (·.of_frame len (congrArg (·.una) send)
    (congrArg (·.next) send) (congrArg (·.fin) send)))

/-- The timer that serves queued output is armed: the persist timer, or,
while an ECN hold keeps new data back until the retransmission timer expires
(RFC 3168 section 6.1.2), the hold itself: with the retransmission timer at
its limit, `arm_persist` copies that limit. `EcnHoldClock` keeps the
retransmission timer that ends the hold armed unless the clock is near its
limit. For what the layer below put off the retransmission timer runs alone. -/
abbrev QueuedTimerArmed {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.timers.persist ≠ seq.FAR ∨ row.ecn.timer_hold = true ∨
    row.retrans.first_handoff = .Deferred ∧ row.timers.retransmit ≠ seq.FAR

/-- Frame: `QueuedTimerArmed` reads the persist deadline, the ECN hold, and the timer of what was put off. -/
theorem QueuedTimerArmed.of_frame {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    (prior : QueuedTimerArmed before)
    (persist : before.timers.persist ≠ seq.FAR → after.timers.persist ≠ seq.FAR)
    (hold : before.ecn.timer_hold = true → after.ecn.timer_hold = true)
    (handoff : after.retrans.first_handoff = before.retrans.first_handoff := by rfl)
    (retransmit : after.timers.retransmit = before.timers.retransmit := by rfl) : QueuedTimerArmed after :=
  prior.imp persist (.imp hold fun put => ⟨handoff.trans put.1, retransmit.trans_ne put.2⟩)

/-- A timer serves the queued output, or the host clock is near its limit, where a deadline saturates. -/
abbrev QueuedOutputTimer {Bf Rn : Type} (row : conn.Conn Bf Rn) (clock : U64) : Prop :=
  QueuedTimerArmed row ∨ seq.FAR.val / 2 ≤ clock.val

theorem QueuedOutputTimer.of_frame {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (prior : QueuedOutputTimer before beforeClock)
    (persist : QueuedTimerArmed before → QueuedTimerArmed after)
    (clock : beforeClock.val ≤ afterClock.val) : QueuedOutputTimer after afterClock :=
  prior.imp persist (·.trans clock)

end TcpLayerTopInv
