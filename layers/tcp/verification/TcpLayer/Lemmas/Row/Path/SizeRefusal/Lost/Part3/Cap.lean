import TcpLayer.Lemmas.Row.Path.SizeRefusal.Effect
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Input.Observers
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Path.Native.CapAfterWrite
import TcpLayer.Lemmas.Timers.Tick.RecordInputs

/-! # The SMSS a lost size refusal keeps fits the cap after the reduction

A size refusal taken as a lost segment names a limit `L` that lowers the
path limit of the log but keeps the send MSS: the send MSS with the options
every segment carries fits `L` less the IP header (`sendFits`). The row's
SMSS is its send MSS (`RowPathCong.cong_eq`), so it fits the SMSS cap of the
log after IP's refusal and the reduction.

This is the fact behind two reads of `CongestionRecordsOk`:

* its fourth clause (a record owed between a reduction and a later data
  segment when the reduction pushes the SMSS cap below the SMSS in force)
  does not ask for a record between the reduction and the lost segment's
  `.sent`, since the SMSS in force is the row's SMSS;
* the congestion record after the `.sent` keeps that SMSS, within the cap
  (with `smssCap_snoc_sent`).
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

/-- The SMSS of a synchronized row on a route-free log fits the SMSS cap of
the log after IP's refusal and the reduction to `limit`, when the send MSS
with its options fits `limit` less the IP header and `limit` lowers the path
limit. -/
theorem lost_cut_smssCap {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E}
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
    row.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb key) net inc.agreed
      ((entries inc.log ++ [.sizeRefusal t limit]) ++ [.wire (.pathMtuReduced t limit)]) := by
  have notSynSent := TcpLayerTopTimersTickRecordInputs.not_synSent_of_established
    matched establishedRow
  have hts := TcpLayerTopRowPathNative.ts_le_options matched four notSynSent
  obtain ⟨-, -, hcap, -⟩ := matched.cong_sync four establishedRow
  have sendEq : row.congestion.mss.val = row.agreed.send_mss.val := by
    rw [pathCong.cong_eq four]
  have hroute0 : routeOptionFloor net (entries inc.log) = 0 := by
    simp [routeOptionFloor, routes.1, routes.2]
  have hpeer : (peerSyn (proj (entries inc.log))).isSome = true := by
    unfold established at establishedRow
    exact (Bool.and_eq_true _ _ ▸ establishedRow).1
  have hsend : sendMssNow net.version inc.agreed (proj (entries inc.log)) = inc.agreed.sendMss := by
    unfold sendMssNow; simp [hpeer]
  have hver : net.version = rowIpVersion row := by
    rw [← matched.pair_eq four] at networkRead
    unfold endsToPair at networkRead
    cases kind : row.ends.network <;>
      simp only [kind, network, Option.some.injEq] at networkRead <;>
      subst net <;> simp [rowIpVersion, kind, Network.version]
  rw [smssCap_append_size_reduction, routeOptionFloor_snoc_input, hroute0]
  unfold smssCap effSndMss
  rw [proj_snoc_input, routeOptionFloor_snoc_input, hsend, hroute0, hver]
  change _ ≤ min (min (inc.agreed.sendMss + 20) (cfgPath rb key (rowIpVersion row) inc.proto) - _ - 0) _
  unfold rowOptions at hts sendFits
  generalize (if tsOkNow inc.agreed (proj (entries inc.log)) then 12 else 0) = ts at hts ⊢
  generalize cfgPath rb key (rowIpVersion row) inc.proto = P at lowers ⊢
  unfold fixedHeaderLen
  cases stamps : row.agreed.stamps <;> simp only [stamps] at hcap hts sendFits ⊢ <;>
    simp only [Nat.min_def] at hcap ⊢ <;> split_ifs at hcap ⊢ <;> omega

end TcpLayerSizeRefusal
