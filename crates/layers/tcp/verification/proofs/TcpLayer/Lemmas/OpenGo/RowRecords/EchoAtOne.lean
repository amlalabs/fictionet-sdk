import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Recovery.Base.HoldStart
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # The ECN-Echo at one segment, in the row and in the log

An arrival on an open row makes `handle_ece` react at a congestion window of one segment exactly when
the log reads it as an echo that starts a hold (RFC 3168 section 6.1.2). While a hold stands no
arrival does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerEcnEcho
open TcpLayerTopCloseArriveDuePlus (IsCloseOrOpenState)
open TcpLayerTopRowRecovery (Timed)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut eceBlock ece_bit)

set_option autoImplicit false

namespace TcpLayerTopOpenGoRowRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
  {rs : ReceiveState} {sg : arrive.Seg} {x : Rx}
  (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
    (toHostLog l) cs (tcpCookieTags cookieKey))
  (hst : IsCloseOrOpenState c.state) (hcs : cs (slotRecordId at_ c) = init ++ [inc])
  (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
  (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
  (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
  (sent : c.send.iss.val < c.send.max.val)

include hR hst hcs hm hrec henv sent

omit hrec in
/-- What the log of the row says for an echo: its congestion records, the rule on the hold, and the
new data sent. -/
theorem echo_trace :
    (∃ net, CongestionRecordsOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key)
      tcpEndpointConfig.rto net inc.agreed (entries inc.log)) ∧
    EceTimerOk tcpEndpointConfig.rto inc.agreed (entries inc.log) ∧
    sentNew inc.agreed (entries inc.log) ≤ ackedStreamOffset inc.agreed inc.proto +
      ((TcpLayerTier1.eceDataEnd c.send).val - c.send.una.val) := by
  obtain ⟨_, -, -, trace⟩ := (hR.1 (slotRecordId at_ c) hm.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs]; simp)
  have sentNew := TcpLayerTopReducedWindowCut.sentNew_le_of_trace trace hm hst.four sent
    henv.una_le_max henv.flight_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, records, -, -, timers, -⟩ := trace
  exact ⟨⟨_, records⟩, timers, sentNew⟩

/-- The row reacts to the arrival at one segment exactly when the log reads an echo at one segment. -/
theorem echo_at_one_iff (segment : SegRel sg x.seg) (processed : x.d.action = .process) :
    EchoAtOne inc.agreed (entries inc.log) x ↔
      eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val := by
  have four := hst.four
  obtain ⟨⟨_, records⟩, -, sentNew⟩ := echo_trace hR hst hcs hm henv sent
  have est : established inc.agreed inc.proto = decide (c.send.iss.val < c.send.una.val) := by
    have acked := (hm.snd_sync four sent).2.2.2.1
    unfold established
    rw [henv.peer_syn, acked]
    rfl
  constructor
  · rintro ⟨-, ece, may, notYet, w, now, small⟩
    have past : c.send.iss.val < c.send.una.val := by
      by_contra before
      have none_ := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established records
        (est.trans (decide_eq_false before)) (entries inc.log).length
      rw [List.take_length] at none_
      exact nomatch none_.symm.trans now
    obtain ⟨-, on, -, -, -, -, reduced, -⟩ := hm.ecn_sync four
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold eceBlock TcpLayerTopDataGeneralGoTextRecv.ecnOn
      rw [on may, ece_bit, ← segment.flags, ece]
      rfl
    · rintro (initial | covered)
      · exact absurd initial (Nat.ne_of_gt past)
      · exact nomatch notYet.symm.trans (reduced covered)
    · obtain ⟨w', now', cwnd, -, smss⟩ := (hm.cong_sync four (est.trans (decide_eq_true past))).1
      cases Option.some.inj (now.symm.trans now')
      rwa [cwnd, smss] at small
  · rintro ⟨cut, small⟩
    have past : c.send.iss.val < c.send.una.val := Nat.lt_of_le_of_ne henv.iss_le_una
      (TcpLayerTopDataGeneralGoSameAckFields.eceCut_una_ne_iss cut).symm
    obtain ⟨w, now, cwnd, -, smss⟩ := (hm.cong_sync four (est.trans (decide_eq_true past))).1
    have stateNe (s : conn.State) (h : s = .SynSent ∨ s = .SynReceived) : c.state ≠ s := by
      rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> rcases h with h | h <;>
        rw [h] <;> exact fun h => nomatch h
    obtain ⟨ece, may, notYet⟩ := TcpLayerTopEceCutReaction.eceCut_facts hm hrec.2.1 four
      (stateNe _ (Or.inl rfl))
      (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv (stateNe _ (Or.inr rfl)))
      rfl rfl rfl sentNew segment cut
    exact ⟨processed, ece, may, notYet, w, now, by rw [cwnd, smss]; exact small⟩

/-- While a hold stands its window of data is reduced, so no arrival makes the row react. -/
theorem no_cut_under_hold (timed : Timed c) (on : c.ecn.timer_hold = true) : ¬ eceCut c sg := by
  intro cut
  obtain ⟨-, timers, sentNew⟩ := echo_trace hR hst hcs hm henv sent
  have reduced := (hrec.1.hold_start.held timed on).reduced (hrec.1.hold_start.counted timed) timers
  exact nomatch reduced.symm.trans
    (TcpLayerTopReducedWindowCut.cut_not_reduced hm hst.four rfl rfl rfl sentNew cut)

end TcpLayerTopOpenGoRowRecords
