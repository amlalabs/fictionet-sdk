import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Heard
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # The row records keep what a repeated SYN leaves of a row

`heardRow` differs from its row in the ECN setting and the cold mask. No record needs ECN on, and
the two mask bits the records read are kept. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopHandshakeSynRecvHeard (heardRow)
open TcpLayerEcnRefused (refusesEcn)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecv

variable {deviceMtu : U32} {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A row that still has ECN on after an arrival heard no refusal in it. -/
theorem unrefused_of_on {off : Bool} {x : Rx} (refusal : off = refusesEcn inc.proto x)
    (on : (TcpEffect.ecnOffIf off row).agreed.ecn = .On) : refusesEcn inc.proto x = false := by
  cases off with
  | false => exact refusal.symm
  | true => cases on

theorem rowReads_heard {off : Bool} {mask : U8} (old : RowReads deviceMtu row inc)
    (received : row.state = .SynReceived) : RowReads deviceMtu (heardRow off mask row) inc := by
  cases off with
  | false =>
    exact RowReads.frame old [] (by parts_same) [] (by xparts_same) RObs.all (RObs.kept_of_eq rfl _)
      [.SynReceived] (state_mem_single received) (by reads_rest)
  | true =>
    refine RowReads.frame old [.agreed, .ecnState] (by parts_same) [.eceOwed] (by xparts_same)
      RObs.all (RObs.kept_of_eq rfl _) [.SynReceived] (state_mem_single received) ?_
    reads_rest
    case ecn_off_quiet => exact fun _ _ => rfl
    case ecn_may_mark => exact fun _ _ _ on => nomatch on
    case ecn_unrefused => exact ecnUnrefused_of_off rfl
    case awaited_fresh => exact old.awaited_fresh
    case awaited_open => exact old.awaited_open
    case awaited_quiet => exact fun state => ⟨(old.awaited_quiet state).1, fun _ _ => rfl⟩
    case shift_off => exact old.shift_off
    case syn_recv_fresh => exact synRecvFresh_of_same old.syn_recv_fresh rfl rfl rfl rfl rfl rfl rfl id
    case fast_recover_lt_ru => exact fun _ on => nomatch on

theorem rowRecords_heard {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwE : PoolProofs.Lawful eR eM}
    {off : Bool} {mask : U8} (old : RowRecords deviceMtu lwE row inc)
    (received : row.state = .SynReceived)
    (limited : (mask.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val))
    (iw : (mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val)) :
    RowRecords deviceMtu lwE (heardRow off mask row) inc :=
  ⟨rowRecovery_frame old.1 [] (by rr_parts_by []) RFld.all (fun f _ => RFld.logKept_same rfl f)
      (by rr_fields),
    rowReads_heard old.2.1 received,
    old.2.2.1.of_same (RowPathCong.same_state rfl) rfl rfl rfl rfl (fun _ => rfl),
    old.2.2.2.of_same_hist id rfl (fun _ => rfl) rfl (Nat.le_refl _) rfl old.2.2.2.first_owed
      old.2.2.2.sack_dups_le (Nat.le_refl _)⟩

end TcpLayerTopRowsInvPlusArriveSynRecv
