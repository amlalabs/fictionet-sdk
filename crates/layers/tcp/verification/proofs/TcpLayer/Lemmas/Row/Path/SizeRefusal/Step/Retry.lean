import TcpLayer.Inv.PathRetry.RowRetry
import TcpLayer.Lemmas.Row.Path

/-! # The options of a row with a retry armed

`RowRetry.after_size_reduction` (`Due/Retry.lean`) asks for the MSS budget only when a retry is armed.
A retry is armed only after our SYN is acknowledged (`FlightWf.retry_after_syn`), so the row's options are
those the log agreed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowPath
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerPathRetry

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {cookieKey : Option TcpCookieKey}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem size_armed_options {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {nm : Nat} {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ row)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (armed : row.flight.retry_end ≠ 0#u64) :
    rowOptions row = if inc.agreed.tsOk then 12 else 0 := by
  have synced : row.send.iss.val < row.send.una.val :=
    (hRows.slot_wf at_ row hslot).flight.bounds.retry_after_syn
      (fun zero => armed (UScalar.eq_of_val_eq zero))
  have notSynSent : row.state ≠ .SynSent := fun state => by
    rw [(hRows.syn_una_iss_sync at_ row hslot four).1 (.inl state)] at synced
    exact Nat.lt_irrefl _ synced
  obtain ⟨_, _, _, tsRead, _, _⟩ := matched.agreed_sync four notSynSent
  rw [tsRead]
  unfold rowOptions
  cases row.agreed.stamps <;> rfl

end TcpLayerSizeRefusal
