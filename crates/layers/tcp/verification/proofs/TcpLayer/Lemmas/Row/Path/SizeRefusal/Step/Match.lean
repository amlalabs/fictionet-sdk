import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Observers
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.CongFields
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Ecn
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Frame.DeviceMssSync

/-! # The row after a lowering size refusal matches the log with the reduction

`limit_segment` changes the row's agreement (the send MSS) and congestion
state (the SMSS and the window) and its path MSS; the log gains the
reduction and the congestion record. Every field of the row match reads
the same or follows from the old one (`rowMatchesInc_step`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

/-- The fields the step proves outright. -/
def sizeProvedFields : List TcpLayerTopFrame.Fld :=
  [.agreed_sync, .listen_sync, .syn_sent_syns, .agreed_scaling_sync,
    .agreed_sack_sync, .repair_sack_sync,
    .receive_mss_ok, .ecn_setup_syn_ack, .crossing_offers, .ts_sync,
    .ack_allowance_sync, .karn_sync, .cong_sync, .cubic_sync, .ecn_sync, .retrans_sync,
    .syn_unacked_syn_acks, .syn_ack_ts_stamps, .syn_ack_ts_offer, .unacked_rx_le, .stream_closed,
    .invalid_ack_sync, .device_mss_sync, .smss_le_send_mss]

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- The row match after a lowering size refusal, from the three congestion
fields of the row against the log with the reduction. -/
theorem size_row_matches_of_cong {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row w : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {t L : Nat} {current : Option CongestionVars}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool}
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row w init inc
      (sizeNext inc t L current))
    (hft : HasFourTuple row.state)
    (rowBounds : TcpLayerTopFrame.RowBounds row)
    (rowShape : w = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with
        cwnd := congestionWindow, mss := congestionMss },
      flight := row.flight })
    (exactMss : sendMss.val ≤ row.agreed.send_mss.val)
    (cmssLeSend : congestionMss.val ≤ sendMss.val)
    (nextPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (sizeNext inc t L current).log) inc.start.isReopened
      ((sizeNext inc t L current).own.any Ev.isRebuilt))
    (nextRoom : ∀ event ∈ (sizeNext inc t L current).proto, ∀ time limit,
      (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
        fixedHeaderLen + 12 ≤ limit)
    (congestionKept : TcpLayerTopFrame.Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs)
      (slotRecordId at_ row) w (sizeNext inc t L current))
    (cubicKept : TcpLayerTopFrame.Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs)
      (slotRecordId at_ row) w (sizeNext inc t L current))
    (streamKept : TcpLayerTopFrame.Fld.stream_closed.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs)
      (slotRecordId at_ row) w (sizeNext inc t L current)) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) w
      (sizeNext inc t L current) := by
  let next := sizeNext inc t L current
  let pathEvent : Event := .pathMtuReduced t L
  have pathQuiet : TcpProtoSpec.Progress.Quiet pathEvent := ⟨rfl, rfl⟩
  have matched := step.match0
  let suffix := sizeSuffix t L current
  have entriesRead : entries next.log = entries inc.log ++ suffix := sizeNext_entries inc t L current
  have protocolRead : next.proto = inc.proto ++ [pathEvent] := sizeNext_proto inc t L current
  have agreementRead : next.agreed = inc.agreed := rfl
  have suffixCases (entry : Entry Msg) (member : entry ∈ suffix) :
      entry = .sizeRefusal t L ∨ entry = .wire pathEvent ∨ ∃ record, entry = .congestion t record :=
    sizeSuffix_cases member
  have sameSettings (entry : Entry Msg) (member : entry ∈ suffix) :
      entry.setting = false := by
    rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
  have quietStall (entry : Entry Msg) (member : entry ∈ suffix) :
      TcpLayerTopTimersTickRtoRmiLog.StallQuiet entry := by
    rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      intros <;> simp only [ne_eq, pathEvent, Entry.wire.injEq, reduceCtorEq, not_false_eq_true]
  have nextSyns := sizeNext_syns inc t L current
  have settledRead := sizeNext_settled inc t L current
  have establishedRead := sizeNext_established inc t L current
  have allowanceRead := sizeNext_allowance inc t L current
  have repliesRead := sizeNext_replies inc t L current
  have unchangedParts (part : TcpLayerTopFrame.Part)
      (kept : part ∉ [TcpLayerTopFrame.Part.agreed, .congestion]) :
      part.Same row w := by
    rw [rowShape]
    cases part
    case agreed => exact (kept (by simp)).elim
    case congestion => exact (kept (by simp)).elim
    case now => exact Nat.le_refl _
    case offerTs => rfl
    case probes => exact ⟨rfl, id⟩
    all_goals simp only [TcpLayerTopFrame.Part.Same, eq_self, and_self]
  have agreement : TcpLayerTopFrame.Fld.agreed_sync.holds deviceMtu
      (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) w next := by
    intro four notSynSent
    have stateRead : w.state = row.state := by rw [rowShape]
    rw [stateRead] at four notSynSent
    obtain ⟨oldMss, rcvShift, sndShift, stamps, paws, settled⟩ :=
      matched.agreed_sync four notSynSent
    rw [rowShape]
    refine ⟨Nat.le_trans exactMss oldMss, rcvShift, sndShift, stamps, paws, ?_⟩
    rw [establishedRead, nextSyns.2.2, settledRead]
    exact settled
  have karnKept : TcpLayerTopFrame.Fld.karn_sync.holds deviceMtu
      (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) w next :=
    TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_karn_sync (bufLaw laws) (runsLaw laws)
      matched (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
      (by rw [rowShape]) (by rw [rowShape]) entriesRead agreementRead ⟨_, rfl⟩
      (fun entry member => (quietStall entry member).1.1)
  have ecnKept : TcpLayerTopFrame.Fld.ecn_sync.holds deviceMtu
      (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) w next := by
    have tailEntries :
        entries next.log = entries inc.log ++ [.sizeRefusal t L] ++ [.wire pathEvent] ++
          current.toList.map (Entry.congestion t) := by
      rw [entriesRead]
      simp [suffix, sizeSuffix, sizeTagEntries, sizeCongestionTail, pathEvent]
    exact size_reduction_ecn_sync (bufLaw laws) (runsLaw laws)
      matched tailEntries agreementRead (by rw [rowShape])
      (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
  have retransKept : TcpLayerTopFrame.Fld.retrans_sync.holds deviceMtu
      (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) w next := by
    simp only [TcpLayerTopFrame.Fld.holds, rowShape, agreementRead, entriesRead]
    intro four inFlight
    change row.send.una.val < row.send.max.val at inFlight
    obtain ⟨issBound, _, flightBound⟩ := rowBounds
    obtain ⟨iss, una, sentMax, _⟩ :=
      matched.snd_sync four (Nat.lt_of_le_of_lt issBound inFlight)
    let y := UInt32.ofNat row.send.una.val
    have onFlight : outstanding (sndState inc.agreed
        (proj (entries inc.log))) y = true := by
      change outstanding (sndState inc.agreed inc.proto) y = true
      exact TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [iss]; rfl)
        una sentMax inFlight flightBound
    obtain ⟨_, stall, _, _⟩ :=
      TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
        inc.agreed y t suffix (entries inc.log) quietStall onFlight
    have probes := TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet
      inc.agreed y suffix (entries inc.log) quietStall onFlight
    obtain ⟨oldStall, probe, report⟩ := matched.retrans_sync four inFlight
    refine ⟨stall.trans oldStall, fun zero => probes.trans (probe zero), ?_⟩
    intro advised enabled
    have reportsKept : reportsOn tcpEndpointConfig (entries inc.log ++ suffix) =
        reportsOn tcpEndpointConfig (entries inc.log) := by
      unfold reportsOn settingsNow
      rw [Settings.read_append, Settings.read_of_noSettings _ _ sameSettings]
    obtain ⟨k, time, same, reached, read⟩ := report advised (reportsKept ▸ enabled)
    have before : k < (entries inc.log).length := same.elim (·.1) (·.1)
    exact ⟨k, time,
      TcpLayerTopTimersTickRtoRmiLog.sameR1Stall_append_stallQuiet _ _ _ _ _ quietStall onFlight
        same,
      by rw [List.take_append_of_le_length (Nat.le_of_lt before)]; exact reached,
      by rwa [List.getElem?_append_left before]⟩
  have proveField (field : TcpLayerTopFrame.Fld) (member : field ∈ sizeProvedFields) :
      field.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) w next := by
    simp only [sizeProvedFields, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact agreement
    · intro state
      have four := hft
      rw [rowShape] at state
      rw [state] at four
      exact four.elim
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, nextSyns.1]
      exact matched.syn_sent_syns
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, nextSyns.2.1]
      exact matched.agreed_scaling_sync
    · simp only [TcpLayerTopFrame.Fld.holds]
      have nextPeer : peerSyn next.proto = peerSyn inc.proto := sizeNext_peerSyn inc t L current
      rw [rowShape, nextPeer, nextSyns.1]
      exact matched.agreed_sack_sync
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape]
      exact matched.repair_sack_sync
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape]
      exact matched.receive_mss_ok
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, nextSyns.2.1]
      exact matched.ecn_setup_syn_ack
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, establishedRead, nextSyns.2.2, settledRead, nextSyns.1, nextSyns.2.1]
      exact matched.crossing_offers
    · have stampRead := sizeNext_ts inc t L current
      have bytesRead := sizeNext_bytesSent inc t L current
      simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, stampRead, bytesRead]
      exact matched.ts_sync
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, allowanceRead, repliesRead]
      intro four hns
      obtain ⟨a1, a2, a3⟩ := matched.ack_allowance_sync four hns
      refine ⟨a1, a2, fun ho => ?_⟩
      rcases a3 ho with h | h | hopen
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ?_)
        unfold OfferOpens at hopen ⊢
        exact wndOf_scaled_step_mono (min_le_min (le_refl _) exactMss) hopen
    · exact karnKept
    · exact congestionKept
    · exact cubicKept
    · exact ecnKept
    · exact retransKept
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, nextSyns.1, nextSyns.2.2]
      exact matched.syn_unacked_syn_acks
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, nextSyns.1]
      exact matched.syn_ack_ts_stamps
    · exact TcpLayerTopInv.syn_ack_ts_offer_of_append matched (by rw [rowShape])
        (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape]) nextSyns.1
        (TcpLayerTopInv.peerInitialSyn_of_peerSyns_eq nextSyns.2.1) ⟨_, entriesRead⟩
    · simp only [TcpLayerTopFrame.Fld.holds]
      exact TcpLayerTopInv.unackedRxLe_quiet matched.unacked_rx_le
        (fun h => by rw [rowShape] at h; exact h) (fun h => by rw [rowShape] at h; exact h)
        (fun _ => ⟨agreementRead, Nat.le_of_eq (by rw [rowShape]), Nat.le_of_eq (by rw [rowShape])⟩)
        [pathEvent] protocolRead (fun r hr => by simp [pathEvent] at hr)
    · exact streamKept
    · simp only [TcpLayerTopFrame.Fld.holds]
      intro four rb k
      rw [rowShape] at four
      rw [rowShape, agreementRead, protocolRead,
        TcpProtoSpec.invalidAckAt_snoc_nonReceived _ _ _ _
          (by intro _ h; dsimp only [pathEvent] at h; cases h)]
      exact matched.invalid_ack_sync four rb k
    · -- `limit_segment` keeps the four-tuple, the Timestamps agreement and the network,
      -- and lowers the send MSS only
      exact TcpLayerTopFrame.device_mss_sync_frame matched.device_mss_sync
        (fun four => by rw [rowShape] at four; exact four) (by rw [rowShape]; exact exactMss)
        (by rw [rowShape]) (by rw [rowShape])
    · -- the cut leaves the SMSS at most the send MSS
      intro four
      rw [rowShape]
      exact cmssLeSend
  by_cases started : phase inc.agreed inc.proto ≠ .start
  · refine TcpLayerTopFrame.rowMatchesInc_step matched
      [.agreed, .congestion] unchangedParts ⟨rfl, rfl⟩
      sizeObservers (fun _ member => size_observers_kept step (fun _ => started) nextPending
        nextRoom member) [] (by simp) false (by simp) ?_
    intro field required
    have covered (state : conn.State) : TcpLayerTopFrame.Fld.all.all
        (fun field => !(field.Needs [.agreed, .congestion] sizeObservers [] false state state) ||
          decide (field ∈ sizeProvedFields)) = true := by
      cases state <;> decide
    rw [rowShape] at required
    have member := List.all_eq_true.mp (covered row.state) field
      (TcpLayerTopFrame.Fld.mem_all field)
    rw [required] at member
    exact proveField field (by simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      using member)
  · -- `Phase.start`: an active OPEN whose SYN has not gone; the row is in SYN-SENT
    have synSent : row.state = .SynSent := by
      have atStart : rowPhase row = .start := matched.phase_eq.symm.trans (not_not.mp started)
      unfold rowPhase at atStart
      cases state : row.state <;> simp only [state] at atStart hft <;>
        first | rfl | exact hft.elim | cases atStart
    have listenField : TcpLayerTopFrame.Fld.syn_recv_listen_carried.holds deviceMtu
        (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) w next := by
      intro received
      exfalso
      have stateRead : w.state = row.state := by rw [rowShape]
      rw [stateRead, synSent] at received
      cases received
    refine TcpLayerTopFrame.rowMatchesInc_step matched
      [.agreed, .congestion] unchangedParts ⟨rfl, rfl⟩
      sizeObserversStart (fun _ member => size_observers_start_kept step nextPending
        nextRoom member) [] (by simp) false (by simp) ?_
    intro field required
    have covered (state : conn.State) : TcpLayerTopFrame.Fld.all.all
        (fun field =>
          !(field.Needs [.agreed, .congestion] sizeObserversStart [] false state state) ||
            decide (field ∈ .syn_recv_listen_carried :: sizeProvedFields)) = true := by
      cases state <;> decide
    rw [rowShape] at required
    have member := List.all_eq_true.mp (covered row.state) field
      (TcpLayerTopFrame.Fld.mem_all field)
    rw [required] at member
    have inList : field ∈ .syn_recv_listen_carried :: sizeProvedFields := by
      simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq] using member
    rcases List.mem_cons.mp inList with same | proved
    · subst same
      exact listenField
    · exact proveField field proved

/-- The row match after a lowering size refusal. -/
theorem size_row_matches {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row w : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {t L : Nat} {current : Option CongestionVars}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool}
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row w init inc
      (sizeNext inc t L current))
    (hft : HasFourTuple row.state)
    (rowBounds : TcpLayerTopFrame.RowBounds row)
    (rowShape : w = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with
        cwnd := congestionWindow, mss := congestionMss },
      flight := row.flight })
    (exactMss : sendMss.val ≤ row.agreed.send_mss.val)
    (cmssLe : congestionMss.val ≤ row.congestion.mss.val)
    (fitsLe : row.agreed.send_mss.val ≤ row.congestion.mss.val → sendMss.val ≤ congestionMss.val)
    (cmssLeSend : congestionMss.val ≤ sendMss.val)
    (window : PathMtuWindow row congestionMss congestionWindow)
    (notSynRecv : established inc.agreed inc.proto = true → row.state ≠ .SynReceived)
    (sent : established inc.agreed inc.proto = true → row.send.iss.val < row.send.max.val)
    (nextPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (sizeNext inc t L current).log) inc.start.isReopened
      ((sizeNext inc t L current).own.any Ev.isRebuilt))
    (nextRoom : ∀ event ∈ (sizeNext inc t L current).proto, ∀ time limit,
      (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
        fixedHeaderLen + 12 ≤ limit)
    (observedNow : congestionNow (entries (sizeNext inc t L current).log) = current)
    (establishedTail : established inc.agreed inc.proto = true ↔ current.isSome = true)
    (nativeRecord : ∀ record, current = some record →
      record.cwnd = congestionWindow.val ∧ record.ssthresh = row.congestion.ssthresh.val ∧
        record.smss = congestionMss.val) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) w
      (sizeNext inc t L current) := by
  obtain ⟨congestionKept, cubicKept, streamKept⟩ :=
    size_cong_fields (bufLaw laws) (runsLaw laws) (l' := l ++ evs) (nm := slotRecordId at_ row)
      step.match0 hft rowShape cmssLe fitsLe window notSynRecv sent observedNow establishedTail
      nativeRecord
  exact size_row_matches_of_cong step hft rowBounds rowShape exactMss cmssLeSend nextPending nextRoom
    congestionKept cubicKept streamKept

end TcpLayerSizeRefusal
