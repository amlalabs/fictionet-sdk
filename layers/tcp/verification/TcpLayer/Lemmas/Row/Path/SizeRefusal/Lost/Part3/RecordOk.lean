import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Part3.Cap
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Part3.Record

/-! # The lost size refusal's record and reduction against the row

From the synchronized row before the step (`RowMatchesInc`, `RowPathCong`):

* `lost_reduction_keeps_cap`: the reduction leaves the SMSS cap at or above
  the SMSS in force, so the fourth clause of `CongestionRecordsOk` asks for
  no record between the reduction and the lost segment's `.sent`;
* `lost_record_ok`: a record of the row's SMSS that raises neither cwnd nor
  ssthresh is a valid congestion step after IP's refusal, the reduction and
  a `.sent` without SYN.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowPath

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- The reduction of a lost size refusal does not push the SMSS cap below the
SMSS in force: the fourth clause of `CongestionRecordsOk` owes no record
before the next data segment. -/
theorem lost_reduction_keeps_cap {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E}
    {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (pathCong : RowPathCong row inc)
    (routes : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (four : HasFourTuple row.state)
    (establishedRow : established inc.agreed inc.proto = true)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (networkRead : network inc.pair = some net)
    (limit : Nat)
    (sendFits : row.agreed.send_mss.val + rowOptions row ≤ limit - 20)
    (lowers : limit < cfgPath rb key (rowIpVersion row) inc.proto)
    (t : Nat) :
    ∀ pc, congestionNow (entries inc.log ++ [.sizeRefusal t limit]) = some pc →
      ¬ smssCap (tcpLocalConfigOf rb key) net inc.agreed
        ((entries inc.log ++ [.sizeRefusal t limit]) ++ [.wire (.pathMtuReduced t limit)]) <
          pc.smss := by
  intro pc read
  obtain ⟨⟨previous, prior, _, _, previousMss⟩, _⟩ := matched.cong_sync four establishedRow
  rw [congestionNow_snoc_input, prior] at read
  obtain rfl := Option.some.inj read
  have cap := lost_cut_smssCap matched pathCong routes four establishedRow rb key net networkRead
    limit sendFits lowers t
  omega

/-- The congestion record after IP's refusal, the reduction and the lost
segment's `.sent` is a valid congestion step when it keeps the row's SMSS
and raises neither cwnd nor ssthresh over the record in force. -/
theorem lost_record_ok {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E}
    {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (pathCong : RowPathCong row inc)
    (routes : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (four : HasFourTuple row.state)
    (establishedRow : established inc.agreed inc.proto = true)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (networkRead : network inc.pair = some net)
    (limit : Nat)
    (sendFits : row.agreed.send_mss.val + rowOptions row ≤ limit - 20)
    (lowers : limit < cfgPath rb key (rowIpVersion row) inc.proto)
    (t : Nat) (tx : Tx) (more : SendMore) (notSyn : tx.seg.isSyn = false)
    (previous current : CongestionVars)
    (prior : congestionNow (entries inc.log) = some previous)
    (window : current.cwnd ≤ previous.cwnd) (threshold : current.ssthresh ≤ previous.ssthresh)
    (smss : current.smss = row.congestion.mss.val) :
    CongestionRecordOk (tcpLocalConfigOf rb key) net inc.agreed
      (entries inc.log ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more])
      current := by
  obtain ⟨⟨recorded, recordedRead, _, _, recordedMss⟩, _⟩ := matched.cong_sync four establishedRow
  obtain rfl := Option.some.inj (recordedRead.symm.trans prior)
  have cap := lost_cut_smssCap matched pathCong routes four establishedRow rb key net networkRead
    limit sendFits lowers t
  have split : entries inc.log ++
      [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .sent tx more] =
      ((entries inc.log ++ [.sizeRefusal t limit]) ++ [.wire (.pathMtuReduced t limit)]) ++
        [.sent tx more] := by
    simp
  refine congestion_record_after_lost_send _ net inc.agreed (entries inc.log) t limit tx more
    recorded current prior window threshold ?_ (by omega)
  rw [split, smssCap_snoc_sent _ net inc.agreed _ tx more notSyn, smss]
  exact cap

end TcpLayerSizeRefusal
