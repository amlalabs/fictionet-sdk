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
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read.NativeReceiveRttSample
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Proc.Burst.ProcRxReactBurstOk
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost
open TcpLayerArrive (ok_inj)

section C2Keep
open TcpLayerTopDataGeneralGo
open TcpLayerArrive (bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass zeroWindowAllow)
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataProcBurst TcpLayerTopDataProcBurstObs
  TcpLayerTopDataProcNoPend TcpLayerTopFrame in

/-- Record the selected native sample after the receive and transfer the Karn
and timeout fields to the resulting endpoint history. -/
theorem record_received_rtt_sample {B E : Type} {Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c after row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {sample : fictionet_core.rtt.TcpSample}
    (matched : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (establishedBefore : established inc.agreed inc.proto = true)
    (establishedAfter : established inc.agreed (inc.proto ++ [.received x]) = true)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (process : x.d.action = .process)
    (order : ∀ e ∈ entries inc.log, e.time ≤ x.t)
    (valid : (RttProofs.config c.rtt_config).Valid)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (native : NativeReceiveRttSample c after inc x sample valid)
    (sameRtt : row.rtt = after.rtt) (sameKarn : row.karn = after.karn) :
    let es := [Entry.received x m, Entry.rtt x.t (sample.acknowledged_at.val - sample.sent_at.val)]
    let inc' := procInc inc es
    EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
    Fld.karn_sync.holds lwB lwE l' nm row inc' ∧
    Fld.rto_sync.holds lwB lwE l' nm row inc' ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  obtain ⟨update, eligible, cleared, witness⟩ := native
  have rowUpdate : RttProofs.tcp row.rtt = RttSpec.FiniteTcp.observe
      ⟨RttProofs.config c.rtt_config, valid⟩ (RttProofs.tcp c.rtt) (RttProofs.sample sample) := by
    rw [sameRtt]
    exact update
  have rowCleared : row.karn.active = false := by rw [sameKarn]; exact cleared
  let r := sample.acknowledged_at.val - sample.sent_at.val
  let received := entries inc.log ++ [Entry.received x m]
  have establishedReceived : established inc.agreed (proj received) = true := by
    rw [show proj received = inc.proto ++ [.received x] from
      TcpLayerTopDataRfcRx.proj_snoc_received (entries inc.log) x m]
    exact establishedAfter
  have keep : rtoAfter tcpEndpointConfig.rto inc.agreed received =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
    rtoAfter_snoc_unchanged_est _ _ _ _ establishedBefore trivial
  have horizon : (rtoAfter tcpEndpointConfig.rto inc.agreed (received ++ [.rtt x.t r])).rto
      ≤ (RttSpec.clockLimit : Rat) := by
    rw [rtoAfter_snoc_rtt_est _ _ _ _ _ establishedReceived]
    dsimp only
    change min (60000 : Rat) _ ≤ _
    exact le_trans (min_le_left _ _) (by decide)
  obtain ⟨estimate, short, conservative⟩ := rtoAfter_snoc_rtt_observe _
    inc.agreed received x.t r ⟨RttProofs.config c.rtt_config, valid⟩
    (RttProofs.tcp c.rtt) (RttProofs.tcp row.rtt) (RttProofs.sample sample)
    establishedReceived rfl rfl (by dsimp; rw [config]; rfl)
    (by dsimp; rw [config]; rfl) (by dsimp; rw [config]; rfl)
    (by rw [keep]; exact contained) (by rw [keep]; exact (matched.rto_sync four).2)
    eligible rfl rowUpdate horizon
  let logged := procInc inc [Entry.received x m, Entry.rtt x.t r]
  have logEq : entries logged.log = received ++ [.rtt x.t r] := by
    dsimp only [logged, received]
    rw [procInc_entries, List.append_assoc, List.singleton_append]
  have agreement : logged.agreed = inc.agreed := rfl
  change EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig logged.agreed
      (entries logged.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
    Fld.karn_sync.holds lwB lwE l' nm row logged ∧
    Fld.rto_sync.holds lwB lwE l' nm row logged ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto logged.agreed (entries logged.log)).estimate
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [logEq, agreement]
    exact proc_rx_rtt_trace_ok trace pending process order witness
  · exact karn_cleared_by_rtt_reaction lwB lwE rowCleared
      (fun e h => by simp at h; subst e; exact Or.inl ⟨x.t, r, rfl⟩) (j := 0) rfl
  · dsimp only [Fld.holds]
    intro _
    rw [logEq, agreement]
    exact ⟨conservative, short⟩
  · rw [logEq, agreement]
    exact estimate

#print axioms record_received_rtt_sample

end C2Keep
end TcpLayerTopDataGeneralGoHost
