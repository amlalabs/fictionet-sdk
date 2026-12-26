import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Row.WaitsAgree

/-! # The recovery facts of a row say which segment it waits for (`WaitsAgree`) -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowRecovery

theorem RowRecovery.waits {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (recovery : RowRecovery row inc) (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (issUna : row.send.iss.val ≤ row.send.una.val)
    (unaMax : row.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826) :
    TcpLayerTopTimersTickRow.WaitsAgree row inc := by
  by_cases sent : row.send.una.val < row.send.max.val
  · obtain ⟨position, since, count⟩ := recovery.retrans_origin_sync four sent
    exact .of_outstanding sent position since count
  have all : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
  obtain ⟨put, none_⟩ := recovery.handoff_sync four all
  constructor
  · intro waiting
    obtain ⟨o, origin, seq, time, position, count⟩ := put ((TcpEffect.undelivered_iff.mp waiting).resolve_left sent)
    exact ⟨position, by simp [ordinaryRtoStallSince, origin, seq, time, Option.filter_some], count⟩
  · intro idle
    have quiet : row.retrans.first_handoff = .None := by
      cases held : row.retrans.first_handoff with
      | None => rfl
      | Deferred => exact absurd (TcpEffect.undelivered_iff.mpr (.inr held)) (Bool.eq_false_iff.mp idle)
    have empty := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four issUna unaMax flight
    rw [ite_eq_right sent] at empty
    unfold earliestRtoPosition
    rw [none_ quiet, show earliestOutstanding inc.agreed (proj (entries inc.log)) = none from empty]
    rfl

end TcpLayerTopRowRecovery
