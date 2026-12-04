import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced.AckAllowanceAndKeepAlivesSnocCwndReduced
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextRecv

/-- The receive-side clauses carry from the row the text stage left, against
the log with the arrival, to a row with the same receive fields against the
record's last log after the burst. -/
theorem rx_clauses_procInc {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c6 c' : conn.Conn B E} {inc : Inc Msg} {x : Rx} {m : RecvMore} {rest : List (Entry Msg)}
    (hrest : ∀ e ∈ rest, BurstEntry e) (hnr : ∀ e ∈ rest, ∀ y m', e ≠ .received y m')
    (hrecv : c'.recv = c6.recv) (hcold : c'.recv_cold = c6.recv_cold)
    (hbuf : c'.recv_buffer = c6.recv_buffer) (hearly : c'.early = c6.early)
    (h1 : RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]))
    (h2 : RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length)
    (h3 : RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]))
    (h4 : RxUrgentAt c6 inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length) :
    let inc' := procInc inc (Entry.received x m :: rest)
    RcvSyncAt lwE c' inc'.agreed inc'.proto ∧
    RecvBufAt lwB c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
    RecvEarlyAt lwB lwE c' inc'.agreed inc'.proto ∧
    RxUrgentAt c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length := by
  intro inc'
  obtain ⟨sync, buffer, early⟩ := rx_payload_procInc hrest hnr hrecv hcold hbuf hearly h1 h2 h3
  refine ⟨sync, buffer, early, ?_⟩
  have hp : inc'.proto = inc.proto ++ [.received x] ++ proj rest := procInc_proto inc x m rest
  have ha : inc'.agreed = inc.agreed := rfl
  have hdl : (receivedStream (entries inc'.log)).length = (receivedStream (entries inc.log)).length := by
    show (receivedStream (entries (procInc inc (Entry.received x m :: rest)).log)).length = _
    rw [procInc_entries, receivedStream_burst _ _ x m hrest]
  obtain ⟨_, _, _, _, _, urgent, _⟩ :=
    obs_append_cwnd inc.agreed (inc.proto ++ [.received x]) (proj rest)
      (proj_burst_cwnd rest hrest hnr)
  rw [hp, ha, hdl]
  unfold RxUrgentAt at h4 ⊢
  simpa only [hrecv, hcold, urgent] using h4

/-- A completed peer FIN on a row with no local FIN leaves the processed
record synchronized, with the close flags that match the CLOSE-WAIT row. -/
theorem completed_fin_procInc_state {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c final : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {rest : List (Entry Msg)}
    (matched : RowMatchesInc lwB lwE l nm c inc) (establishedRow : c.state = .Established)
    (noLocalFin : c.send.fin = .None)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log)
    (afterEstablished : established inc.agreed (inc.proto ++ [.received x]) = true)
    (closed : final.state = .CloseWait)
    (burst : ∀ e ∈ rest, BurstEntry e) (noReceive : ∀ e ∈ rest, ∀ r m', e ≠ .received r m') :
    let inc' := procInc inc (Entry.received x m :: rest)
    phase inc'.agreed inc'.proto = rowPhase final ∧
    timeWait inc'.agreed inc'.proto = false ∧
    closing inc'.agreed inc'.proto = false ∧
    lastAck inc'.agreed inc'.proto = false ∧
    ourFinAcked inc'.agreed inc'.proto = false := by
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  have noFin := (matched.fin_sent_iff connected).2 (Or.inl noLocalFin)
  have noClose := matched.no_close_requested_of_fin_none connected noLocalFin wire
  have initial := TcpLayerTopCloseArriveRfc.arrive_fin_to_closeWait inc.agreed inc.proto x noFin noClose
  let head := inc.proto ++ [.received x]
  have stays : ∀ es : List Event, (∀ e ∈ es, ∃ t, e = .cwndReduced t) →
      established inc.agreed (head ++ es) = true ∧
      timeWait inc.agreed (head ++ es) = false ∧
      closing inc.agreed (head ++ es) = false ∧
      lastAck inc.agreed (head ++ es) = false ∧
      ourFinAcked inc.agreed (head ++ es) = false := by
    intro es
    induction es using List.reverseRecOn with
    | nil =>
      intro _
      simpa only [List.append_nil, head] using And.intro afterEstablished initial
    | append_singleton prior event ih =>
      intro reactions
      obtain ⟨t, rfl⟩ := reactions event (List.mem_append_right _ (List.mem_singleton_self _))
      have previous := ih (fun e member => reactions e (List.mem_append_left _ member))
      have obs := TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed (head ++ prior) t
      rw [← List.append_assoc, obs.established, obs.time_wait, obs.closing, obs.last_ack, obs.our_fin_acked]
      exact previous
  intro inc'
  have hp : inc'.proto = head ++ proj rest := procInc_proto inc x m rest
  have ha : inc'.agreed = inc.agreed := rfl
  obtain ⟨after, tw, cl, la, fin⟩ := stays (proj rest) (proj_burst_cwnd rest burst noReceive)
  rw [hp, ha]
  exact ⟨by simp [phase, after, rowPhase, closed], tw, cl, la, fin⟩

#print axioms completed_fin_procInc_state

#print axioms rx_clauses_procInc

end TcpLayerTopDataGeneralGoTextRecv
