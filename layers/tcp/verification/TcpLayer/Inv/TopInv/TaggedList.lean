import RfcFormTcpReading
import RfcFormTcpHeldReadings
import TcpProtoSpec.WireRoundTrip
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowReads

/-- A handshake resend can record a reduction. A sent segment without SYN,ACK
and an entry outside the timeout, loss and congestion paths keep the old offset. -/
def NoRedEntry {M : Type} : Entry M → Prop
  | .sent tx _ => tx.seg.isSynAck = false
  | .wire (.cwndReduced _) | .timerExpired _ | .lossDetected _ _ | .congestion _ _ => False
  | _ => True

end TcpLayerTopRowReads

namespace TcpLayerTopInv

/-! # The 4-group relational invariant (`TcpTopInv` / `TcpTopRel`) for `layers/tcp`

The frozen top-level invariant shared by all 4 parallel proof phases:
* Phase 1 (`Handshake`): `TcpLayerTopHandshake` — `Tcp.new`, `take_general` dispatch,
  CLOSED/LISTEN/SYN-SENT/SYN-RECEIVED, `OpenActive`/`OpenPassive`/`Status`/`Set`.
* Phase 2 (`Data`): `TcpLayerTopData` — hot `Tcp.take`, synchronized data/ACK/window/PAWS,
  `Send`/`Receive`, Reno/NewReno/CUBIC/SACK/ECN, `StreamOver`.
* Phase 3 (`Close`): `TcpLayerTopClose` — `Close`/`Abort`, `Fin::Queued -> Sent -> Acked`
  via `TcpLayerSegmentFin`, incoming `<FIN>`, `abortOwe`/`flushAbort`, `pull` draining
  pending upward reports (`CloseReport`, `Urgent`, `Icmp`, `R1`).
* Phase 4 (`Timers`): `TcpLayerTopTimers` — `tick`, RTO/R1/R2, delayed ACK, ZWP persist,
  2 MSL, `alive.rs` keep-alive/user-timeout, `choose_len`/`emit`/`unsent`/`deferred`,
  `unblocked`, `wake`, and `MeetsRfc.progress` (`rank`, `burst`).

Design invariants:
1. **No `prepared_ok` in `Rel`** (`Reach.prepare` can be followed by `call`/`arrive`
   without `emit`; prepared validity is established locally inside `MeetsRfc.prepare`).
2. **4 disjoint invariant groups**: `RowsInv`, `NotBeforeInv`, `DueInv`, `CleanAt`
   plus host-level `ClockInv`, `HostQueueInv`, and `HostWakeEq`.
3. **SACK scoreboard `RunsInv`** inside `RowsInv` discharging `hlost` of
   `TcpLayerSegmentOut.segment_out_rfc`, `TcpLayerSegmentFin.segment_fin_rfc`, and
   `TcpLayerSegmentFin.fin_after_close_rfc` in one line.
4. **Named field projections ONLY** (zero positional destructuring of Aeneas structs).
-/

/-! ## Boundary type abbreviations matching `RfcFormTcpReading.tcpReading` -/

abbrev Msg := fictionet_interface_datagrams.IcmpMessage

variable {M Bf Rn Rw Ow : Type}

/-- Lawful `PoolProofs.Lawful` view for buffer slices. -/
noncomputable def bufLaw {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) :
    PoolProofs.Lawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst :=
  TcpLayerSackInv.lawfulOfSlice laws.buf

/-- Lawful `PoolProofs.Lawful` view for run-table slices (`recv.early` and `sacked`). -/
noncomputable def runsLaw {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) :
    PoolProofs.Lawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst :=
  TcpLayerSackInv.lawfulOfSlice laws.runs

/-- Lawful `PoolProofs.Lawful` view for the host owed-reset ring. -/
noncomputable def owedLaw {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) :
    PoolProofs.Lawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst :=
  TcpLayerSackInv.lawfulOfSlice laws.owed

/-- `TcpProtoSpec.Phase` corresponding to `row.state` and whether the initial
SYN has been emitted (`row.send.iss.val < row.send.max.val`). -/
def rowPhase {Bf Rn : Type} (row : conn.Conn Bf Rn) : Phase :=
  match row.state with
  | .Closed | .Listen => .start
  | .SynSent => if row.send.iss.val < row.send.max.val then .synSent else .start
  | .SynReceived => .synReceived
  | _ => .synchronized

/-! ## Host-level invariants (`ClockInv` and `HostQueueInv`) -/

/-- A saturated ECN pacing timer on a live connection requires a clock near
its limit. TIME-WAIT stops the retransmission timer. -/
def EcnHoldClock {Bf Rn : Type} (row : conn.Conn Bf Rn) (clock : U64) : Prop :=
  HasFourTuple row.state → row.state ≠ .TimeWait →
    row.ecn.timer_hold = true → row.timers.retransmit = seq.FAR →
    seq.FAR.val / 2 ≤ clock.val

/-- A TIME-WAIT row deferred at `at_` (`deferred_chosen`, lib.rs) has its 2 MSL
deadline past `at_`, or a FAR deadline that never fires (`tw_at_far` clear): the
row was live when the layer below deferred it, and only a TIME-WAIT restart
(a later deadline) moves the deadline while the row stays deferred. -/
def DeferredTwLive {Bf Rn : Type} (at_ : U64) (row : conn.Conn Bf Rn) : Prop :=
  row.state = .TimeWait →
    at_.val < row.timers.time_wait.val ∨
      (row.timers.time_wait = seq.FAR ∧ row.tw_at_far = false)

/-- The log's smoothed RTT in ms, at least one (RFC 6298 SRTT; `recoveryRoundBound`
takes `max 1` the same way), one before any sample. -/
def roundTripOf (a : Agreed) (tr : List (Entry Msg)) : Rat :=
  max 1 (((rtoAfter tcpEndpointConfig.rto a tr).estimate.map Prod.fst).getD 0)

section RoundAppend

variable {a : Agreed} {tr es : List (Entry Msg)}

/-! #### The round across appended entries -/

theorem any_range_congr {n : Nat} {p q : Nat → Bool} (h : ∀ k, k < n → p k = q k) :
    (List.range n).any p = (List.range n).any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, hk, hp⟩; exact ⟨k, hk, by rw [← h k hk]; exact hp⟩
  · rintro ⟨k, hk, hq⟩; exact ⟨k, hk, by rw [h k hk]; exact hq⟩

/-- An episode running at every prefix of `tr ++ es` from `i` on runs at every
prefix of `tr` from `i` on. -/
theorem RoundSync.cont_of_append {i : Nat}
    (h : ∀ k, i ≤ k → k ≤ (tr ++ es).length → (lossEpisode a ((tr ++ es).take k)).1.isSome = true) :
    ∀ k, i ≤ k → k ≤ tr.length → (lossEpisode a (tr.take k)).1.isSome = true := by
  intro k hik hk
  have hk' := h k hik (by rw [List.length_append]; omega)
  rwa [List.take_append_of_le_length hk] at hk'

end RoundAppend

/-- A position that stayed outstanding from send `i` to the end of a log
stayed outstanding to the end of each prefix of it. -/
theorem stay_of_prefix {a : Agreed} {tr tr' : List (Entry Msg)} {i : Nat} {y : UInt32}
    (hpre : tr <+: tr')
    (h : ∀ k, i < k → k ≤ tr'.length → outstanding (sndState a (proj (tr'.take k))) y = true) :
    ∀ k, i < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true := by
  intro k hik hk
  obtain ⟨es, rfl⟩ := hpre
  have h' := h k hik (by rw [List.length_append]; omega)
  rwa [List.take_append_of_le_length hk] at h'

/-- Sums over the entries after `i'` of a log with entries appended: the old
terms agree and the appended ones are zero. -/
theorem repairHist_sum_append (L E i' : Nat) (F G : Nat → Nat)
    (hFG : ∀ k < L, F k = G k) (hz : ∀ k, L ≤ k → k < L + E → F k = 0) :
    (((List.range (L + E)).filter (fun k => decide (i' < k ∧ k ≤ L + E - 1))).map F).sum =
      (((List.range L).filter (fun k => decide (i' < k ∧ k ≤ L - 1))).map G).sum := by
  have e1 : (List.range (L + E)).filter (fun k => decide (i' < k ∧ k ≤ L + E - 1)) =
      (List.range (L + E)).filter (fun k => decide (i' < k)) := by
    apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
    simp only [decide_eq_decide]; omega
  have e2 : (List.range L).filter (fun k => decide (i' < k ∧ k ≤ L - 1)) =
      (List.range L).filter (fun k => decide (i' < k)) := by
    apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
    simp only [decide_eq_decide]; omega
  rw [e1, e2]
  have hL : (((List.range L).filter (fun k => decide (i' < k))).map F).sum =
      (((List.range L).filter (fun k => decide (i' < k))).map G).sum := by
    congr 1
    apply List.map_congr_left
    intro k hk
    exact hFG k (List.mem_range.mp (List.mem_filter.mp hk).1)
  rw [← hL]
  clear hL e1 e2
  induction E with
  | zero => rfl
  | succ E ih =>
    rw [show L + (E + 1) = (L + E) + 1 by omega, List.range_succ, List.filter_append,
      List.map_append, List.sum_append, ih (fun k h1 h2 => hz k h1 (by omega))]
    have h0 : (([L + E].filter (fun k => decide (i' < k))).map F).sum = 0 := by
      by_cases hc : i' < L + E
      · rw [List.filter_cons_of_pos (by simpa using hc), List.filter_nil, List.map_singleton,
          List.sum_singleton]
        exact hz (L + E) (by omega) (by omega)
      · rw [List.filter_cons_of_neg (by simpa using hc), List.filter_nil]; rfl
    rw [h0, Nat.add_zero]

theorem repairHist_maxSmss_append {M : Type} (tr es : List (Entry M)) (i : Nat) :
    maxSmssInRange tr i (tr.length - 1) ≤
      maxSmssInRange (tr ++ es) i ((tr ++ es).length - 1) := by
  unfold maxSmssInRange
  rw [List.length_append]
  exact repairHist_foldl_max_range_add tr.length es.length _ _ _ _
    (fun k hk => by simp only [decide_eq_decide]; omega)
    (fun k hk => by rw [List.getElem?_append_left hk])

theorem keptPeerFin_fresh {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (marker : row.recv_cold.early_fin = seq.FAR) : keptPeerFin row = none := by
  rw [keptPeerFin_none_iff]
  rintro ⟨_, _, inside⟩
  rw [marker] at inside
  have far : seq.FAR.val = 2 ^ 64 - 1 := seq.FAR_val
  have edge : row.recv.edge.val < 2 ^ 64 := row.recv.edge.hBounds
  omega

/-- The settings reads of a row with the same settings after entries without
a successful SET call. -/
theorem settingsReads_of_append {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {M : Type}
    {tr es : List (Entry M)}
    (h : ∀ e ∈ es, e.setting = false) (same : row'.settings = row.settings)
    (old : RowSettingsRead row tr) : RowSettingsRead row' (tr ++ es) :=
  old.of_log_reads same (by rw [Settings.read_append, Settings.read_of_noSettings _ _ h])
    (settingsNow_append_noSettings tr es h)

/-- The window the row would announce now (`window_offered` scaled for the window field)
lies beyond the one it keeps: an ACK sent now is a window update (RFC 5681 section 4.2). -/
def OfferOpens {Bf Rn : Type} {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn Bf Rn) : Prop :=
  row.recv.edge.val - row.recv.next.val <
    wndScaled
      (wndOf ((lwB.view row.recv_buffer.storage).length - row.recv_buffer.len.val)
        (row.recv.edge.val - row.recv.next.val) row.recv.next.val row.agreed.receive_shift.val
        (min (((lwB.view row.recv_buffer.storage).length + 1) / 2) row.agreed.send_mss.val))
      row.agreed.receive_shift.val

/-- A smaller update step keeps an offer that opens the window: only the room branch opens it. -/
theorem wndOf_scaled_step_mono {room kept next sh s1 s2 : Nat} (hs : s2 ≤ s1)
    (h : kept < wndScaled (wndOf room kept next sh s1) sh) :
    kept < wndScaled (wndOf room kept next sh s2) sh := by
  have hle := wndScaled_le (wndOf room kept next sh s1) sh
  unfold wndOf at h hle ⊢
  by_cases e1 : room = kept
  · rw [ite_eq_left e1] at h hle; omega
  rw [ite_eq_right e1] at h hle ⊢
  by_cases c1 : kept + s1 ≤ room
  · rw [ite_eq_left c1] at h; rw [ite_eq_left (by omega : kept + s2 ≤ room)]; exact h
  · rw [ite_eq_right c1] at h hle; omega

/-- The first accepted initial SYN is the initial SYN among the handshake SYNs. -/
theorem peerInitialSyn_eq_find (p : List Event) :
    peerInitialSyn p = (peerSyns p).find? (·.isInitialSyn) := by
  unfold peerInitialSyn peerSyns
  cases h : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
  | none =>
    cases h2 : (withPrefix p).findSome? (fun pe =>
        match pe.2 with
        | .received r =>
          if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg
          else none
        | _ => none) with
    | none => rfl
    | some s =>
      obtain ⟨pe, -, hpe⟩ := List.exists_of_findSome?_eq_some h2
      have hsa : s.isSynAck = true := by
        split at hpe
        · split at hpe
          · cases hpe; simp_all
          · cases hpe
        · cases hpe
      simp [Segment.isSynAck, Segment.isInitialSyn] at hsa ⊢
      simp [hsa]
  | some r =>
    have hr := List.find?_some h
    simp only [Bool.and_eq_true] at hr
    simp [hr.1]

theorem peerInitialSyn_of_peerSyns_eq {p p' : List Event} (h : peerSyns p' = peerSyns p) :
    peerInitialSyn p' = peerInitialSyn p := by
  rw [peerInitialSyn_eq_find, peerInitialSyn_eq_find, h]

/-- The arrivals still waiting for our acknowledgment, for a row in state `st` with RCV.NXT
`next` and right edge `edge` (unwrapped), against log `p` under Agreed `a`: none is taken in
SYN-SENT (only a SYN or a SYN,ACK is taken there, and either leaves SYN-SENT), and each one
not acknowledged by a later segment of ours left RCV.NXT at a point `n` that RCV.NXT has not
moved back from and that the right edge is less than half a sequence cycle past. RCV.NXT
moves only inside the window offered, and offering more takes an ACK, which acknowledges the
arrival (RFC 9293 sections 3.8.6.2.2 and 3.10.7.4). The comparison is on the unwrapped line
because `le32` is not transitive. -/
def UnackedRxLe (st : conn.State) (next edge : Nat) (a : Agreed) (p : List TcpProtoSpec.Event) :
    Prop :=
  HasFourTuple st →
    (st = .SynSent → ∀ rx, TcpProtoSpec.Event.received rx ∈ p → rx.taken = false) ∧
    ∀ idx rx q, idx < p.length →
      p[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck a (p.take idx) rx = true →
      TcpProtoSpec.receiveArrival a (p.take idx) (TcpProtoSpec.receiveState a (p.take idx)) rx =
        some q →
      (∀ k t, idx < k → k < p.length → p[k]? = some (.sent t) →
        TcpProtoSpec.acksRx a (p.take idx) rx t = false) →
      ∃ n, q.next = UInt32.ofNat n ∧ n ≤ next ∧ edge < n + 2 ^ 31

/-- Since the last ACK-bearing segment sent without SYN or RST, a RECEIVE returned octets:
a bare ACK that updates the window then answers the room the application freed
(RFC 5681 section 4.2, "to update the offered window as the receiving application consumes
new data"). -/
def ReadSinceAck (tr : List (Entry Msg)) : Prop :=
  ∀ j t n, j < tr.length → tr[j]? = some (.sent t n) →
    t.seg.header.flags.ack = true → t.seg.header.flags.syn = false →
    t.seg.header.flags.rst = false →
    (∀ k, j < k → k < tr.length → ∀ y o, tr[k]? = some (.sent y o) →
      !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst)) →
    (receivedStream (tr.take j)).length < (receivedStream tr).length

theorem receivedStream_append' (a b : List (Entry Msg)) :
    receivedStream (a ++ b) = receivedStream a ++ receivedStream b := by
  unfold receivedStream
  rw [List.filterMap_append, List.flatten_append]

/-- Events that neither send nor receive a segment leave the ACK credit of an arrival. -/
theorem ackAllowance_received_quiet_pos (a : Agreed) (p q : List Event) (x : Rx)
    (answered : x.replyWithheld = false) (hq : ∀ e ∈ q, (∀ t, e ≠ .sent t) ∧ (∀ r, e ≠ .received r)) :
    0 < (ackAllowance a (p ++ [.received x] ++ q)).1 := by
  induction q using List.reverseRecOn with
  | nil => simpa using ackAllowance_snoc_received_pos a p x answered
  | append_singleton q e ih =>
    have ih' := ih (fun e' h => hq e' (List.mem_append_left _ h))
    obtain ⟨hs, hr⟩ := hq e (by simp)
    rw [← List.append_assoc]
    unfold ackAllowance at ih' ⊢
    rw [withPrefix_snoc_inv, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    cases e with
    | sent t => exact absurd rfl (hs t)
    | received r => exact absurd rfl (hr r)
    | _ => exact ih'
/-- The peer's Window Scale offer a row follows, read from the peer's SYN segments `ss`
(`peerSyns`): the offer of its initial SYN when there is one, else of any of them
(RFC 7323 section 2.2). -/
def peerWsOffered (ss : List TcpProtoSpec.Segment) : Bool :=
  match ss.find? (·.isInitialSyn) with
  | some ps => !ps.wsValues.isEmpty
  | none => ss.any (fun s => !s.wsValues.isEmpty)

theorem peerWsOffered_of_find_none {ss : List TcpProtoSpec.Segment}
    (h : ss.find? (·.isInitialSyn) = none) :
    peerWsOffered ss = ss.any (fun s => !s.wsValues.isEmpty) := by
  unfold peerWsOffered; rw [h]

theorem peerWsOffered_of_find_some {ss : List TcpProtoSpec.Segment} {ps : TcpProtoSpec.Segment}
    (h : ss.find? (·.isInitialSyn) = some ps) :
    peerWsOffered ss = !ps.wsValues.isEmpty := by
  unfold peerWsOffered; rw [h]

/-- A segment after the initial SYN leaves the offer `peerWsOffered` reads. -/
theorem peerWsOffered_append_of_initial {ss : List TcpProtoSpec.Segment}
    {ps : TcpProtoSpec.Segment} (s : TcpProtoSpec.Segment)
    (hps : ss.find? (·.isInitialSyn) = some ps) :
    peerWsOffered (ss ++ [s]) = peerWsOffered ss := by
  unfold peerWsOffered
  rw [List.find?_append, hps]
  rfl

/-- An offer `peerWsOffered` reads is an offer on one of the segments. -/
theorem any_of_peerWsOffered {ss : List TcpProtoSpec.Segment}
    (h : peerWsOffered ss = true) : ss.any (fun s => !s.wsValues.isEmpty) = true := by
  unfold peerWsOffered at h
  cases hf : ss.find? (·.isInitialSyn) with
  | none => rw [hf] at h; exact h
  | some ps =>
    rw [hf] at h
    exact List.any_eq_true.mpr ⟨ps, List.mem_of_find?_eq_some hf, h⟩

/-- With every segment of `ss` agreeing on the offer, `peerWsOffered` is that offer. -/
theorem peerWsOffered_of_all_same {ss : List TcpProtoSpec.Segment}
    (h : ∀ s ∈ ss, ∀ s' ∈ ss, s.wsValues.isEmpty = s'.wsValues.isEmpty) :
    peerWsOffered ss = ss.any (fun s => !s.wsValues.isEmpty) := by
  unfold peerWsOffered
  cases hf : ss.find? (·.isInitialSyn) with
  | none => rfl
  | some ps =>
    have hm := List.mem_of_find?_eq_some hf
    cases ha : ss.any (fun s => !s.wsValues.isEmpty) with
    | true =>
      obtain ⟨s, hs, hsw⟩ := List.any_eq_true.mp ha
      simp only
      rw [h ps hm s hs]; exact hsw
    | false =>
      have := List.any_eq_false.mp ha ps hm
      simpa using this

/-- A step whose processed arrivals are the old ones appends no taken arrival. -/
theorem unacked_quiet_of_rxProc {p p' X : List TcpProtoSpec.Event} (hX : p' = p ++ X)
    (h : (TcpProtoSpec.rxs p').filter (fun r => r.d.action == .process) =
      (TcpProtoSpec.rxs p).filter (fun r => r.d.action == .process)) :
    ∀ r, TcpProtoSpec.Event.received r ∈ X → r.taken = false := by
  intro r hr
  subst hX
  unfold TcpProtoSpec.rxs at h
  rw [List.filterMap_append, List.filter_append] at h
  have hl := congrArg List.length h
  rw [List.length_append] at hl
  have hnil : (List.filterMap TcpProtoSpec.Event.rx? X).filter (fun r => r.d.action == .process) = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have hmem : r ∈ List.filterMap TcpProtoSpec.Event.rx? X := List.mem_filterMap.mpr ⟨_, hr, rfl⟩
  have hnp : ¬ ((r.d.action == .process) = true) := fun hp => by
    have hin := (List.mem_filter (p := fun r : TcpProtoSpec.Rx => r.d.action == .process)).mpr ⟨hmem, hp⟩
    rw [hnil] at hin
    cases hin
  unfold TcpProtoSpec.Rx.taken
  simp only [Bool.not_eq_true] at hnp
  rw [hnp, Bool.and_false]

/-- `UnackedRxLe` for a log with no protocol events. -/
theorem unackedRxLe_nil (st : conn.State) (nx ed : Nat) (a : Agreed) :
    UnackedRxLe st nx ed a [] :=
  fun _ => ⟨fun _ _ hr => absurd hr List.not_mem_nil, fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩

/-- Events other than arrivals keep RCV.NXT of the protocol's receive state. -/
theorem receiveState_next_append_nonrx (a : Agreed) (p Y : List TcpProtoSpec.Event)
    (hY : ∀ r, TcpProtoSpec.Event.received r ∈ Y → False) :
    (TcpProtoSpec.receiveState a (p ++ Y)).map (·.next) =
      (TcpProtoSpec.receiveState a p).map (·.next) := by
  induction Y using List.reverseRecOn with
  | nil => simp
  | append_singleton Y e ih =>
    have ih' := ih (fun r h => hY r (List.mem_append_left _ h))
    rw [← List.append_assoc, receiveState_snoc_inv]
    cases e
    case received r => exact (hY r (by simp)).elim
    all_goals
      simp only [TcpProtoSpec.receiveStep]
      cases hs : TcpProtoSpec.receiveState a (p ++ Y) <;> simp_all

theorem lro_snoc_other {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : TcpLayerTopRowReads.NoRedEntry e) :
    lastReductionOffset a (tr ++ [e]) = lastReductionOffset a tr := by
  cases e with
  | sent tx more =>
    change tx.seg.isSynAck = false at h
    simp [lastReductionOffset_sent, repeatsOutstandingSynAck, h]
  | wire ev =>
    unfold lastReductionOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    cases ev <;> first | exact False.elim h | rfl
  | timerExpired _ | lossDetected _ _ | congestion _ _ => exact False.elim h
  | _ => unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl

theorem lro_snoc_user {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (c : UserCall) :
    lastReductionOffset a (tr ++ [.user t c]) = lastReductionOffset a tr := by
  unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl

/-- The reduction-window clause of `RowMatchesInc.ecn_sync` holds of any row
when the log's last reduction is at the data sent so far (a reduction just
recorded, nothing sent since: RFC 3168 section 6.1.2). -/
theorem reductionWindow_at_sent {M : Type} {una de max ru iss : Nat} {G : Prop} {a : Agreed}
    {tr : List (Entry M)} {p : List Event}
    (hl : lastReductionOffset a tr = some (sentNew a tr)) (hru : ru ≤ max)
    (hcov : Max.max de (iss + 1) ≤ ru) :
    ((una < ru ∨ de ≤ ru) →
      ∃ off, lastReductionOffset a tr = some off ∧
        (una < ru → sentNew a tr ≤ off ∨ ackedStreamOffset a p + (ru - una) ≤ off) ∧
        (de ≤ ru → sentNew a tr ≤ off)) ∧ ru ≤ max ∧ MarkerCovers G a tr de iss ru :=
  ⟨fun _ => ⟨_, hl, fun _ => Or.inl (Nat.le_refl _), fun _ => Nat.le_refl _⟩, hru,
    fun _ off hoff => by
      rw [hl] at hoff
      cases hoff
      rw [Nat.sub_eq_zero_of_le hcov, Nat.add_zero]⟩

/-- **A reduced window is one the marker covers** (RFC 3168 section 6.1.2,
the converse of clause 7 of `RowMatchesInc.ecn_sync`): when the log's window
is reduced (`reducedThisWindow`), `MarkerCovers` holds under its guard and the
data sent is at most the data acknowledged plus the octets from SND.UNA to the
data end, SND.UNA is below `reduced_until` or the data end is at most
`reduced_until`, so `handle_ece` does not cut a second time. -/
theorem reduced_window_guard {M : Type} {una de ru iss : Nat} {G : Prop} {a : Agreed}
    {tr : List (Entry M)} {p : List Event}
    (hcov : MarkerCovers G a tr de iss ru) (g : G)
    (hsent : sentNew a tr ≤ ackedStreamOffset a p + (de - una))
    (hred : (match lastReductionOffset a tr with
      | some off => decide (ackedStreamOffset a p < off ∨ sentNew a tr ≤ off)
      | none => false) = true) :
    una < ru ∨ de ≤ ru := by
  by_cases hde : de ≤ ru
  · exact Or.inr hde
  · left
    cases hlro : lastReductionOffset a tr with
    | none => simp [hlro] at hred
    | some off =>
      simp only [hlro, decide_eq_true_eq] at hred
      have hc := hcov g off hlro
      have hm : de ≤ max de (iss + 1) := Nat.le_max_left _ _
      generalize max de (iss + 1) = X at hc hm
      rcases hred with h | h <;> omega

end TcpLayerTopInv

namespace TcpLayerTopInv

/-- Frame: `ReopenSeatIss` reads the ISS, the saved SND.MAX, and (while the ISS
is due) the ISN state and SND.MAX; a step keeping those keeps it. -/
theorem ReopenSeatIss.frame {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : ReopenSeatIss row)
    (eiss : row'.send.iss = row.send.iss) (epm : row'.reopen.prev_max = row.reopen.prev_max)
    (edue : row.incarnation.isn = conn.Isn.Due →
      row'.incarnation.isn = conn.Isn.Due ∧ row'.send.max = row.send.max) :
    ReopenSeatIss row' := by
  unfold ReopenSeatIss at h ⊢
  rcases h with ⟨hd, hm⟩ | hlt
  · obtain ⟨hd', hm'⟩ := edue hd
    exact Or.inl ⟨hd', hm'.trans (hm.trans eiss.symm)⟩
  · exact Or.inr (by rw [eiss, epm]; exact hlt)

/-- `ReopenSeatIss` across a step that keeps the sending record, the reopen
record and the ISN state. -/
theorem ReopenSeatIss.of_eqs {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : ReopenSeatIss row) (es : row'.send = row.send) (er : row'.reopen = row.reopen)
    (ei : row'.isn = row.isn) : ReopenSeatIss row' :=
  ReopenSeatIss.frame h (by rw [es]) (by rw [er]) (fun hd => ⟨ei.trans hd, by rw [es]⟩)

/-- Carry `ReopenSeatIss` from the old row `h` to the goal's row: by
definitional equality when the step leaves the ISS, the saved SND.MAX, the ISN
state and SND.MAX as they were, otherwise through `ReopenSeatIss.frame` with the
step's field equations from the context. -/
macro "reopen_seat " h:term : tactic => `(tactic| first
  | exact $h
  | exact TcpLayerTopInv.ReopenSeatIss.frame $h (by first | rfl | simp_all)
      (by first | rfl | simp_all)
      (fun hd => ⟨by first | exact hd | simp_all, by first | rfl | simp_all⟩))

/-- A row keeping the keep-alive fields, SND.UNA, SND.MAX and the RTO, with a clock no earlier. -/
theorem KaOwedDue.frame {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : KaOwedDue row)
    (owed : row'.keep_alive_owed = row.keep_alive_owed) (max : row'.send.max = row.send.max)
    (una : row'.send.una = row.send.una) (kaf : row'.keep_alive_from = row.keep_alive_from)
    (ms : row'.keep_alive_ms = row.keep_alive_ms) (lka : row'.last_keep_alive = row.last_keep_alive)
    (rto : row'.rtt.rto = row.rtt.rto) (now : row.now.val ≤ row'.now.val)
    (probes : row'.probes_unanswered = row.probes_unanswered := by rfl) : KaOwedDue row' := by
  intro ho hm
  rw [owed] at ho
  rw [max, una] at hm
  obtain ⟨k1, k3⟩ := h ho hm
  rw [probes, kaf, ms, lka, rto]
  exact ⟨fun hp => ⟨by have := (k1 hp).1; omega, (k1 hp).2⟩, fun hl => by have := k3 hl; omega⟩

/-- A row keeping the keep-alive fields and the RTO, with a clock no earlier, whose SND.MAX =
SND.UNA was already so. -/
theorem KaOwedDue.frame_send {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : KaOwedDue row)
    (owed : row'.keep_alive_owed = row.keep_alive_owed)
    (empty : row'.send.max = row'.send.una → row.send.max = row.send.una)
    (kaf : row'.keep_alive_from = row.keep_alive_from) (ms : row'.keep_alive_ms = row.keep_alive_ms)
    (lka : row'.last_keep_alive = row.last_keep_alive) (rto : row'.rtt.rto = row.rtt.rto)
    (now : row.now.val ≤ row'.now.val)
    (probes : row'.probes_unanswered = row.probes_unanswered := by rfl) : KaOwedDue row' := by
  intro ho hm
  rw [owed] at ho
  obtain ⟨k1, k3⟩ := h ho (empty hm)
  rw [probes, kaf, ms, lka, rto]
  exact ⟨fun hp => ⟨by have := (k1 hp).1; omega, (k1 hp).2⟩, fun hl => by have := k3 hl; omega⟩

theorem QueuedTimerArmed.of_eqs {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    (prior : QueuedTimerArmed before)
    (persist : after.timers.persist = before.timers.persist)
    (hold : after.ecn.timer_hold = before.ecn.timer_hold) : QueuedTimerArmed after :=
  prior.of_frame (fun h => by rw [persist]; exact h) (fun h => by rw [hold]; exact h)

theorem QueuedOutputTimer.clock_mono {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (prior : QueuedOutputTimer row beforeClock)
    (clock : beforeClock.val ≤ afterClock.val) : QueuedOutputTimer row afterClock :=
  prior.of_frame id le_rfl clock

/-! ## Top-level frozen relational invariant `TcpTopInv` / `TcpTopRel` -/

/-- CLOSE requests in the native history are stored as application calls. -/
def NoWireClose (log : List (HostEv Msg)) : Prop :=
  ∀ nm (tag : Tagged Msg) t, HostEv.conn nm tag ∈ log →
    tag.ev ≠ .entry (.wire (.closeRequested t))

theorem NoWireClose.nil : NoWireClose [] := by
  intro _ _ _ member
  cases member

theorem NoWireClose.append {l r : List (HostEv Msg)}
    (left : NoWireClose l) (right : NoWireClose r) : NoWireClose (l ++ r) := by
  intro nm tag t member
  rcases List.mem_append.mp member with inLeft | inRight
  · exact left nm tag t inLeft
  · exact right nm tag t inRight

theorem NoWireClose.nonConn {event : HostEv Msg}
    (other : ∀ nm tag, event ≠ .conn nm tag) : NoWireClose [event] := by
  intro nm tag _ member
  exact False.elim (other nm tag (List.mem_singleton.mp member).symm)

/-- No record event of the native history clears the RTT estimate: the layer never
logs `.rttCleared` (RFC 6298 section 5 leaves the clear a MAY; the native
estimator never forgets its estimate, and `layers/tcp` calls no `Estimator::clear`). -/
def NoRttClearLog (log : List (HostEv Msg)) : Prop :=
  ∀ nm (tag : Tagged Msg) t, HostEv.conn nm tag ∈ log → tag.ev ≠ .entry (.rttCleared t)

theorem NoRttClearLog.nil : NoRttClearLog [] := by
  intro _ _ _ member
  cases member

theorem NoRttClearLog.append {l r : List (HostEv Msg)}
    (left : NoRttClearLog l) (right : NoRttClearLog r) : NoRttClearLog (l ++ r) := by
  intro nm tag t member
  rcases List.mem_append.mp member with inLeft | inRight
  · exact left nm tag t inLeft
  · exact right nm tag t inRight

theorem NoRttClearLog.conn {nm : Nat} {tag : Tagged Msg}
    (wellFormed : ∀ t, tag.ev ≠ .entry (.rttCleared t)) :
    NoRttClearLog [.conn nm tag] := by
  intro _ tag' t member
  have same := (HostEv.conn.inj (List.mem_singleton.mp member)).2
  rw [same]
  exact wellFormed t

theorem NoRttClearLog.nonConn {event : HostEv Msg}
    (other : ∀ nm tag, event ≠ .conn nm tag) : NoRttClearLog [event] := by
  intro nm tag _ member
  exact False.elim (other nm tag (List.mem_singleton.mp member).symm)

theorem NoRttClearLog.taggedList {nm : Nat} {tags : List (Tagged Msg)}
    (safe : ∀ tag ∈ tags, ∀ t, tag.ev ≠ .entry (.rttCleared t)) :
    NoRttClearLog (tags.map (HostEv.conn nm)) := by
  intro _ tag t member
  obtain ⟨event, present, equal⟩ := List.mem_map.mp member
  rw [← (HostEv.conn.inj equal).2]
  exact safe event present t

/-- No record event of the log is an accepted active OPEN that names its
connection (an `opens` tag). -/
def NoActiveOpen (log : List (HostEv Msg)) : Prop :=
  ∀ nm (tag : Tagged Msg) t la b r op, HostEv.conn nm tag ∈ log →
    tag.ev = .entry (.user t (.openActive la b r)) → tag.opens = some op → False

theorem NoActiveOpen.nil : NoActiveOpen [] := by
  intro _ _ _ _ _ _ _ member
  cases member

theorem NoActiveOpen.append {l r : List (HostEv Msg)}
    (left : NoActiveOpen l) (right : NoActiveOpen r) : NoActiveOpen (l ++ r) := by
  intro nm tag t la b rc op member
  rcases List.mem_append.mp member with inLeft | inRight
  · exact left nm tag t la b rc op inLeft
  · exact right nm tag t la b rc op inRight

theorem NoActiveOpen.conn {nm : Nat} {tag : Tagged Msg}
    (other : ∀ t la b r, tag.ev ≠ .entry (.user t (.openActive la b r))) :
    NoActiveOpen [.conn nm tag] := by
  intro _ tag' t la b r _ member call _
  have same := (HostEv.conn.inj (List.mem_singleton.mp member)).2
  rw [same] at call
  exact other t la b r call

theorem NoActiveOpen.nonConn {event : HostEv Msg}
    (other : ∀ nm tag, event ≠ .conn nm tag) : NoActiveOpen [event] := by
  intro nm tag _ _ _ _ _ member
  exact False.elim (other nm tag (List.mem_singleton.mp member).symm)

theorem NoActiveOpen.taggedList {nm : Nat} {tags : List (Tagged Msg)}
    (safe : ∀ tag ∈ tags, ∀ t la b r, tag.ev ≠ .entry (.user t (.openActive la b r))) :
    NoActiveOpen (tags.map (HostEv.conn nm)) := by
  intro _ tag t la b r _ member call _
  obtain ⟨event, present, equal⟩ := List.mem_map.mp member
  rw [← (HostEv.conn.inj equal).2] at call
  exact safe event present t la b r call

/-- Every accepted active OPEN that names its connection is the first event
of its record: a native active OPEN takes a fresh connection name (the
slot's generation is bumped). -/
def OpenFirstLog (log : List (HostEv Msg)) : Prop :=
  ∀ nm, Uniq.OpenFirst (subLog nm log)

theorem OpenFirstLog.nil : OpenFirstLog [] := by
  intro _ _ _ _ _ _ _ _ get
  simp [subLog] at get

theorem subLog_nil_of_not_mem_names {nm : Nat} :
    ∀ {l : List (HostEv Msg)}, nm ∉ names l → subLog nm l = []
  | [], _ => rfl
  | .conn n _ :: rest, fresh => by
    have ne : n ≠ nm := fun same => fresh (by simp [names, same])
    have rest_fresh : nm ∉ names rest := fun inRest => fresh (by simp [names, inRest])
    simp [subLog, ne, subLog_nil_of_not_mem_names rest_fresh]
  | .closed .. :: rest, fresh | .listen .. :: rest, fresh | .ignored .. :: rest, fresh
  | .discarded .. :: rest, fresh | .refused .. :: rest, fresh
  | .cookie .. :: rest, fresh | .cookieHeld .. :: rest, fresh | .dropped .. :: rest, fresh => by
    simp only [names] at fresh
    simp [subLog, subLog_nil_of_not_mem_names fresh]

end TcpLayerTopInv
