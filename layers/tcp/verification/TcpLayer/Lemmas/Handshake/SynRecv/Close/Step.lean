import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Host.HostReadsSnocConnToListenBlocked
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Rows
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Host
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard

/-! # A passive SYN-RECEIVED row closes at a `toListen` arrival: the `TcpTopRel` step

`close_step_rel`: from `CloseStep` (`TcpLayerTopHandshakeSynRecvCloseDefs`:
the SYN-RECEIVED row's `toListen` arrival, the ended log, the host state after
and the CLOSED row after), the invariant holds after the arrival's host event,
the event is at the arrival's time, and the step is on time (`TcpTopRel`,
`At`, `OnTime`).

* `incReopens_snoc_end`: the record's logs with the ended log keep
  `IncReopens` when the log was neither reopened nor resumed.
* `close_hostReads`: the host log with the arrival reads as the record's logs
  `init ++ [ended]` (`TcpLayerTopHandshakeSynRecvCloseHost`), `ToListenOk`'s
  `blocked` coming with the step.
* `close_ended_ack`: the ended log meets its ACK deadlines when the host log
  before the arrival is recoverable (`OnTime`'s closed-log case).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvCloseDefs
open TcpLayerTopHandshakeSynRecvCloseRows TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCloseStep

/-! ## `IncReopens` with the ended log -/

theorem incReopens_snoc_end {M Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} (inc inc1 : Inc M) :
    ∀ (init : List (Inc M)),
    IncReopens cfgOf secret tolPpm (init ++ [inc]) →
    inc.start.isResumed = false →
    inc1.start = inc.start →
    inc.start ≠ .reopened →
    IncReopens cfgOf secret tolPpm (init ++ [inc1])
  | [], _, _, _, _ => trivial
  | [_], _, _, hs1, hnr => ⟨fun h => absurd (hs1 ▸ h) hnr, trivial⟩
  | a :: b :: t, h, hnres, hs1, hnr => by
    simp only [List.cons_append] at h ⊢
    refine ⟨fun hb net hnet => ?_, ?_⟩
    · have hown : resumedOwn ((t ++ [inc1]).map Inc.toConn) =
          resumedOwn ((t ++ [inc]).map Inc.toConn) := by
        cases t with
        | nil =>
          simp only [List.nil_append, List.map_cons, List.map_nil, resumedOwn, hs1, hnres]
          simp
        | cons c t' => simp [resumedOwn]
      rw [hown]
      exact h.1 hb net hnet
    · have := incReopens_snoc_end inc inc1 (b :: t) h.2 hnres hs1 hnr
      simpa only [List.cons_append] using this

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {now : U64} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}

/-! ## `HostReads` -/

theorem close_hostReads (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hclk : ClockInv mem laws config.receive_bytes key s l) :
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m]))
      (closeCs cs (slotRecordId at_ row) init inc x m) := by
  have hrec := hR.1 _ H.match0.in_names
  rw [H.cs_nm] at hrec
  have hnres := H.match0.syn_recv_not_resumed H.syn_recv
  have hf := H.match0.syn_recv_listen_carried H.syn_recv H.passive H.not_tw
  dsimp only at hf
  have hnreop : inc.start ≠ .reopened := hf.1
  have hph : phase inc.agreed inc.proto ≠ .start := by
    rw [H.match0.phase_eq]; simp [rowPhase, H.syn_recv]
  have hreop : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [endInc inc x m]) :=
    incReopens_snoc_end inc (endInc inc x m) init hrec.2.2.2.1 hnres rfl hnreop
  have htime : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ x.t := by
    intro a ha ta hta
    rw [H.xt]
    refine Nat.le_trans (hclk.host_time_le a ha ta hta) ?_
    rw [hclk.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  rw [TcpLayerTopHandshakeSynRecvEndNextHost.endNext_toHostLog]
  exact TcpLayerTopHandshakeSynRecvCloseHost.hostReads_snoc_conn_toListen_blocked hR
    H.match0.in_names H.cs_nm H.match0.not_ended hph htime H.inc1_ok H.fits H.act hnreop hreop
    H.dispatch H.blocked

/-! ## The ended log's ACK deadlines -/

/-- The ended log meets its ACK deadlines (`OnTime`'s case of a log no row
owns after the step). -/
theorem close_ended_ack_of_arrival {l' : List (CallsEv Msg)}
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (oldRecord : cs (slotRecordId at_ row) = init ++ [inc])
    (action : x.d.action = .toListen)
    (stamp : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hsub : ∀ event ∈ l, event ∈ l')
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hclk : ClockInv mem laws config.receive_bytes key s l)
    (hrec : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).clock l now)) :
    AckDeadlinesOkCalls l' (slotRecordId at_ row) inc.agreed (inc.proto ++ [.received x]) ∧
    FinishedAckOkCalls l' (slotRecordId at_ row) inc.agreed (inc.proto ++ [.received x]) := by
  set t := (tcpHostForm config.receive_bytes key).clock l now
  have hle_l : (tcpHostForm config.receive_bytes key).latest l ≤ t :=
    TcpLayerTopDataKept.latest_le_clock l now
  have htaken : x.taken = false := by unfold Rx.taken; simp [action]
  have hend_x : ended (inc.proto ++ [.received x]) = true :=
    TcpLayerTopHandshakeSynRecvToListen.ended_snoc_toListen inc.proto x action
  have hproto_le_l : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
    intro ev0 hev0
    have h1' := TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR hclk.host_time_le
      matched.in_names inc (by rw [oldRecord]; simp) ev0 hev0
    rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
  obtain ⟨hd0, hfr0⟩ := TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable hrec hR
    matched.in_names oldRecord matched.not_ended (hRows.reopen_no_syn_data _ matched.in_names)
    (hRows.listen_start_clean _ matched.in_names) hproto_le_l
  have hlt_of : ∀ {idx rx}, (inc.proto ++ [Event.received x])[idx]? = some (.received rx) →
      needsAck inc.agreed ((inc.proto ++ [Event.received x]).take idx) rx = true →
      idx < inc.proto.length := by
    intro idx rx hidx hneeds
    have hle_i : idx ≤ inc.proto.length := by
      have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
    rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
    · exact hlt
    · subst heq; simp at hidx; subst hidx
      unfold needsAck at hneeds; rw [htaken] at hneeds; cases hneeds
  refine ⟨?_, ?_⟩
  · intro idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩
    have hlt_idx := hlt_of hidx hneeds
    rw [getElem?_snoc_lt hlt_idx] at hidx
    rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
    have hle_j : j ≤ inc.proto.length := by
      have := (List.getElem?_eq_some_iff.mp hej).1; simp at this; omega
    rcases Nat.lt_or_eq_of_le hle_j with hltj | heqj
    · rw [getElem?_snoc_lt hltj] at hej
      rcases hd0 idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩ with ⟨k, tx, hik, hkj, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx, hik, hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk, htk,
          by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
      · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
    · subst heqj; simp at hej; subst hej
      have hxt_le : rx.t + ackDelayMs ≤ t := by simpa [Event.time, stamp] using hle_ej
      rcases hfr0 idx rx hidx hneeds hxt_le with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx, hik, hkl, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
          by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
      · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
  · intro idx rx hidx hneeds
    have hlt_idx := hlt_of hidx hneeds
    rw [getElem?_snoc_lt hlt_idx] at hidx
    rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
    by_cases hle_t : rx.t + ackDelayMs ≤ t
    · rcases hfr0 idx rx hidx hneeds hle_t with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx, hik, by rw [getElem?_snoc_lt hkl]; exact hk, Or.inl htk,
          by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
      · right
        refine ⟨inc.proto.length, .received x, hlt_idx, by simp,
          Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb), ?_⟩
        rw [List.take_of_length_le (by simp)]
        exact hend_x
    · right
      refine ⟨inc.proto.length, .received x, hlt_idx, by simp,
        Or.inl (by simp only [Event.time, stamp]; omega), ?_⟩
      rw [List.take_of_length_le (by simp)]
      exact hend_x

theorem close_ended_ack (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hclk : ClockInv mem laws config.receive_bytes key s l)
    (hrec : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).clock l now)) :
    let l' := l ++ [endEv (slotRecordId at_ row) inc.pair x m]
    AckDeadlinesOkCalls l' (slotRecordId at_ row) (endInc inc x m).agreed (endInc inc x m).proto ∧
    FinishedAckOkCalls l' (slotRecordId at_ row) (endInc inc x m).agreed (endInc inc x m).proto := by
  intro l'
  change AckDeadlinesOkCalls l' _ inc.agreed (endInc inc x m).proto ∧
    FinishedAckOkCalls l' _ inc.agreed (endInc inc x m).proto
  rw [closeInc_proto]
  exact close_ended_ack_of_arrival H.match0 H.cs_nm H.act H.xt
    (fun _ member => List.mem_append_left _ member) hR hRows hclk hrec

/-! ## The step -/

theorem close_step_rel (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    {h : List LayerEv} {b : Bl}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m))) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t ev
  set nm := slotRecordId at_ row with hnm_def
  have hclk := hrel.clock_inv
  have hq := hrel.host_queue
  have hR' := close_hostReads H hR hclk
  have hclk' := close_clock H hclk
  have hq' := close_queue H hRows hq
  have hRows' := close_rowsInv H hR hRows hclk' hR'
  have hNB' := close_notBefore H hRows hNB
  have hDue' := close_due H hRows hDue
  have hle_l : r.latest l ≤ t := Nat.le_max_right _ _
  have hev_time : ev.time = some t := by
    simp only [ev, endEv, CallsEv.time, HostEv.time, Ev.time, Entry.time, H.xt]; rfl
  have hlat' : r.latest (l ++ [ev]) = t := by
    rw [← hclk'.clock_eq, H.clk]
    show max (callTime now) s.clock.val = max (callTime now) ((tcpHostForm config.receive_bytes key).latest l)
    rw [← hclk.clock_eq]
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [ev]) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro entry member
    rw [List.mem_singleton] at member
    subst entry
    intro time protocol equal
    change CallsEv.host _ = CallsEv.unmatchedIcmp time protocol at equal
    cases equal
  -- `Allowed` and `Kept`:
  have hall : r.Allowed (l ++ [ev]) := by
    obtain ⟨ost, host, -⟩ := hq'.owed_match
    obtain ⟨prs, hprs, -⟩ := hq'.pending_reports_match
    exact ⟨⟨closeCs cs nm init inc x m, hR'⟩, ⟨ost, host⟩, ⟨prs, hprs⟩, hclk'.non_decreasing, unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
  have hkept' : Kept r tcpReading (l ++ [ev]) (h ++ [.below b]) :=
    TcpLayerTopDataKept.kept_snoc_arrive_burst (burst := []) hrel.kept b nm inc.pair x m hb
      rfl rfl rfl rfl hall
  -- `At`:
  have hat' : r.At t [ev] := by
    intro e0 he0 te hte
    simp only [List.mem_singleton] at he0; subst he0
    rw [show r.time ev = some t from hev_time] at hte; exact (Option.some.inj hte).symm
  -- `OnTime`:
  have hot' : OnTime r l [ev] t t := by
    intro hrec
    have hsub : ∀ z ∈ l, z ∈ l ++ [ev] := fun _ hz => List.mem_append_left _ hz
    refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step hrec hclk hR hRows hclk' hq' hR'
      hRows' hsub hle_l (by rw [hlat']) ?_ ?_ unmatched
    · intro i r0 inc0 hact_i
      obtain ⟨hne_i, _⟩ := close_active H hRows i r0 inc0 hact_i
      left
      exact ⟨closeCs_ne cs (close_other_id_ne H i r0 hne_i),
        (close_names H _).mp hact_i.2.2.2.in_names⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (close_names H nm0).mp hnm0
      rcases close_mem_cases H.cs_nm hinc0 with ⟨rfl, rfl⟩ | ⟨hold, _⟩
      · right
        exact close_ended_ack H hR hRows hclk hrec
      · have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
          rintro ⟨i, r0, _, _, _, hm0⟩
          have hend_t := (hRows'.closed_inc_ended nm0 hnm0 inc0 hinc0 hno).1
          rw [hm0.not_ended] at hend_t; cases hend_t
        exact Or.inl ⟨hnm_l, hold, hno_l⟩
  have noWireClose : NoWireClose (toHostLog [ev]) :=
    NoWireClose.conn (by intro _ equal; cases equal)
  have noWireClose_nrc : NoRttClearLog (toHostLog [ev]) :=
    NoRttClearLog.conn (by intro _ equal; cases equal)
  have noActiveOpen : NoActiveOpen (toHostLog [ev]) :=
    NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)
  exact ⟨⟨hkept', hclk', hq', ⟨closeCs cs nm init inc x m, hR', hRows', hNB', hDue'⟩,
    hrel.no_wire_close.appendCalls noWireClose, hrel.no_rtt_cleared.appendCalls noWireClose_nrc,
    hrel.open_first.appendCalls noActiveOpen⟩, hat', hot'⟩

#print axioms close_step_rel

end TcpLayerTopHandshakeSynRecvCloseStep
