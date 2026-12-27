import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Frame.ButKarn

/-! # TcpLayerTopDataGeneralGo: the urgent report and the slice's row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

section Slice
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The urgent report against the log, for any text stage**
(`TcpLayerTopDataGeneralGoTextUrg.urgent_report_log`): `c` is matched,
connected, past SYN-SENT and before the peer's FIN, and the run's `note_urgent`
on `c` leaves `c6`'s remaining count at RCV.UP less the octets consumed
(`hrem`). It reads no text, FIN or verdict. -/
theorem go_urgent_report_log (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c6 : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hnss : c.state ≠ .SynSent)
    (hph : phase inc.agreed inc.proto ≠ .synSent) (hrfin : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hest_after : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrem : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
      c6.reports.urgent_remaining.val =
        max c.recv.urgent.val
          (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
          (c.recv.next.val - c.recv_buffer.len.val)) :
    let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c6 sg
    let dl := (receivedStream (entries inc.log)).length
    (∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧ dl < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true ∧ n = uOff - dl) ∧
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff → dl < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - dl) := by
  have hfloor := hm.rx_urgent_floor hft hnss hrfin
  have hbuf := hm.recv_buf_bytes hft hnss
  have hnext : c.recv.next.val = c.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
    simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
  have hfin : (peerFinSeq inc.agreed inc.proto).isNone = true := by
    obtain ⟨r, _, _, _, _, hp, _⟩ := hm.rcv_sync hft hnss
    rw [hrfin] at hp
    cases h : peerFinSeq inc.agreed inc.proto <;> simp_all
  exact TcpLayerTopDataGeneralGoTextUrg.urgent_report_log hseg hseg.urgent hph hest_after hfin
    hnxt hnext hbuf.1 (hm.rx_urgent_sync hft hnss hrfin) hfloor.1 hfloor.2 hrem

#print axioms go_urgent_report_log

/-- The urgent report from the actual text stage, carried through the final
writes to the ACK owed and `owes`, with the endpoint meaning of its exact remaining count: the
text stage runs on a row `c5` that keeps the old row `c`'s receive side,
urgent signal, reports and receive buffer, and that is not CLOSED (for
`arrive_text`, ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2); `c` is matched,
connected, past SYN-SENT and before the peer's FIN. -/
theorem go_text_urgent_open (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 c' : conn.Conn B E} {inc : Inc Msg}
    {sg sl : arrive.Seg} {x : Rx}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hnss : c.state ≠ .SynSent)
    (hph : phase inc.agreed inc.proto ≠ .synSent) (hrfin : c.recv.fin = false)
    (hrecv5 : c5.recv = c.recv)
    (hsig5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled)
    (hreports5 : c5.reports = c.reports) (hbuf5 : c5.recv_buffer = c.recv_buffer)
    (h5open : c5.state ≠ .Closed)
    (hpost : TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg)
    (hseg : SegRel sl x.seg) (hslq : sl.seq = sg.seq)
    (hslu : ((sl.flags &&& arrive.URG) != 0#u8) = ((sg.flags &&& arrive.URG) != 0#u8))
    (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hact : x.d.action = .process)
    (hest_after : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (htail : c6.state ≠ .Closed →
      c'.recv = c6.recv ∧ c'.recv_cold.urgent_signaled = c6.recv_cold.urgent_signaled ∧
        c'.reports = c6.reports) :
    let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
    let dl := (receivedStream (entries inc.log)).length
    (∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧ dl < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true ∧ n = uOff - dl) ∧
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff → dl < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - dl) ∧
    (optUrg = none → c'.reports = c.reports ∧
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
    (∀ n, optUrg = some n → UrgentSet c.reports c'.reports n) ∧
    RxUrgentAt c' inc.agreed (inc.proto ++ [.received x]) dl ∧
    c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
    (c'.recv_cold.urgent_signaled = false →
      ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v → v ≤ dl) := by
  have hfloor := hm.rx_urgent_floor hft hnss hrfin
  have hbuf := hm.recv_buf_bytes hft hnss
  have hnext : c5.recv.next.val = c5.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
    rw [hrecv5]
    simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
  have hfin : (peerFinSeq inc.agreed inc.proto).isNone = true := by
    obtain ⟨r, _, _, _, _, hp, _⟩ := hm.rcv_sync hft hnss
    rw [hrfin] at hp
    cases h : peerFinSeq inc.agreed inc.proto <;> simp_all
  have hu := TcpLayerTopDataGeneralGoTextUrg.text_urgent_open hpost hseg hslq hslu hurgp hact
    hph hest_after hfin
    (by rw [hrecv5]; exact hnxt) hnext
    (by rw [hbuf5]; exact hbuf.1)
    (by unfold RxUrgentAt; rw [hrecv5, hsig5]; exact hm.rx_urgent_sync hft hnss hrfin)
    (by rw [hrecv5]; exact hfloor.1)
    (by rw [hsig5]; exact hfloor.2)
  obtain ⟨hur, hrem5, hsome, hnone, hlo, hsignal⟩ := hu
  -- The report against the log (`go_urgent_report_log`): `c5` keeps what `note_urgent` reads.
  have hnot5 : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c5 sg =
      TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg := by
    simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, hrecv5, hbuf5, hsig5]
  have hrep5eq : TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg =
      TcpLayerTopDataGeneralGoTextUrg.urgentReport c c6 sg := by
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport
    rw [hnot5]
  -- The decoded segment's `sl` signals as the run's `sg` does.
  have hslp : sl.urgent.val = sg.urgent.val := hseg.urgent.symm.trans hurgp
  have hnotl := TcpLayerTopDataGeneralGoTextUrg.urgentNotify_congr c hslq hslp hslu
  have hrepl : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c6 sl =
      TcpLayerTopDataGeneralGoTextUrg.urgentReport c c6 sg := by
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport
    rw [hnotl]
  have hrem : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sl = true →
      c6.reports.urgent_remaining.val =
        max c.recv.urgent.val
          (TcpLayerAcceptable.lifted c.recv.next.val ((sl.seq.val + sl.urgent.val) % 4294967296)) -
          (c.recv.next.val - c.recv_buffer.len.val) := by
    intro ht
    rw [hslq, hslp, hrem5 (hnot5.trans (hnotl.symm.trans ht)), hrecv5, hbuf5]
  obtain ⟨hok, hnew⟩ := go_urgent_report_log lwB lwE hm hft hnss hph hrfin hseg hest_after hnxt hrem
  have hstate6 : c6.state ≠ .Closed := by rw [hpost.1]; exact h5open
  have hfinal := htail hstate6
  dsimp only
  obtain ⟨hrecv', hsig', hrep'⟩ := hfinal
  refine ⟨(by rw [hrep5eq, ← hrepl]; exact hok), (by rw [hrep5eq, ← hrepl]; exact hnew),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    have hr : c'.reports = c.reports := hrep'.trans ((hnone hn).trans hreports5)
    exact ⟨hr, congrArg conn.Reports.pending hr, by unfold rowPendingReports; rw [hr]⟩
  · intro n hn
    obtain ⟨hr, hv⟩ := hsome n hn
    apply UrgentSet.of_reports
    · rw [hrep', hr, hreports5]
    · rw [hrep', hr, hreports5]; exact hv
  · unfold RxUrgentAt at hur ⊢
    rw [hrecv', hsig']; exact hur
  · rw [hrecv']; exact hlo
  · rw [hsig']; exact hsignal

#print axioms go_text_urgent_open

/-- `go_text_urgent_open` on the ESTABLISHED slice (`OpenEnv`, `StageKeep`). -/
theorem go_slice_text_urgent (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {x : Rx}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hrfin : c.recv.fin = false)
    (hk : StageKeep c c5) (hpost : TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg)
    (hseg : SegRel sg x.seg) (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hact : x.d.action = .process)
    (hest_after : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (htail : c6.state ≠ .Closed →
      c' = { c6 with
        incarnation.ack_owed := c'.incarnation.ack_owed
        incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
        owes := c'.owes }) :
    let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
    let dl := (receivedStream (entries inc.log)).length
    (∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧ dl < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true ∧ n = uOff - dl) ∧
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff → dl < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - dl) ∧
    (optUrg = none → c'.reports = c.reports ∧
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
    (∀ n, optUrg = some n → UrgentSet c.reports c'.reports n) ∧
    RxUrgentAt c' inc.agreed (inc.proto ++ [.received x]) dl ∧
    c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
    (c'.recv_cold.urgent_signaled = false →
      ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v → v ≤ dl) :=
  go_text_urgent_open lwB lwE hm.butKarn (by rcases hest with e | e | e <;> rw [e] <;> trivial) (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
    (by rw [env.phase]; intro h; cases h) hrfin hk.1 hk.2.1 hk.2.2.2.2.2.2.2.2.1
    hk.recv_buffer (by rcases hk.2.2.2.1.takesText hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
    hpost hseg rfl rfl hurgp hact hest_after hnxt
    (fun h => by rw [htail h]; exact ⟨rfl, rfl, rfl⟩)

#print axioms go_slice_text_urgent

/-- The row clauses of `ProcOut` with no urgent report, for the row `c'` the
slice's run leaves (`go_slice_recv`): a segment without URG leaves the
generation, the ends, the state (ESTABLISHED), the clock, the reports, the
deferred bit and the negative advice owed of `c` as they were. -/
theorem go_slice_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c5 c6 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {t : Nat}
    (hk : StageKeep c c5) (hest : c.state = .Established)
    (hpost : ArriveTextOpenPost lwB lwE c5 c6 sg bytes)
    (hurg : (Flags.ofNat sg.flags.val).urg = false)
    (hncl : c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
      c' = { c6 with owes := c6.owes || tailOwes c6 u })
    (hnow : c.now.val ≤ t) :
    c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.state = .Established ∧
    c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now.val ≤ t ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
    c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
  obtain ⟨-, -, -, h5st, -, h5gen, h5ends, h5now, h5rep, h5def, h5adv, -⟩ := hk
  have hu0 : (sg.flags &&& arrive.URG) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_urg sg.flags) hurg
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, -, -, -, -, hnot, htake⟩ := hpost
  have hrep6 : c6.reports = c5.reports := hnot (by rw [hu0]; rfl)
  have hdef6 : (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    exact htake.deferred
  have hst6 : c6.state = .Established := by rw [heq]; exact (h5st.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest
  have hgen6 : c6.generation = c5.generation := by rw [heq]
  have hends6 : c6.ends = c5.ends := by rw [heq]
  have hnow6 : c6.now = c5.now := by rw [heq]
  have hadv6 : c6.retrans.negative_advice_owed = c5.retrans.negative_advice_owed := by rw [heq]
  obtain ⟨u, -, rfl⟩ := hncl (by rw [hst6]; intro hh; cases hh)
  refine ⟨?_, ?_, hst6, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← h5gen]; exact hgen6
  · rw [← h5ends]; exact hends6
  · rw [hst6]; intro hh; cases hh
  · rw [hst6]; intro hh; cases hh
  · show c6.now.val ≤ t
    rw [hnow6, h5now]; exact hnow
  · rw [← h5def]; exact hdef6
  · show c6.reports.pending = _
    rw [hrep6, h5rep]
  · unfold rowPendingReports
    show _ = _
    simp only [hrep6, h5rep]
  · rw [← h5adv]; exact hadv6

end Slice

end TcpLayerTopDataGeneralGo
