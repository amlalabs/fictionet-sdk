import TcpLayer.Inv.PathRetry.RowRetry
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Row.Path

/-! # The facts an armed retry gives on the row of a size refusal

`RowRetry.after_size_reduction` (`Due/Retry.lean`) asks for the MSS budget and
the sent FIN only when a retry is armed. `size_armed_facts`: a retry is armed
only after our SYN is acknowledged (`FlightWf.retry_after_syn`), so the row's
options are those the log agreed, and a sent FIN lies below SND.MAX. -/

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
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The facts an armed retry gives: the row's options are those the log
agreed, and a sent FIN lies below SND.MAX. -/
theorem size_armed_facts {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ row)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (four : HasFourTuple row.state)
    (armed : row.flight.retry_end ≠ 0#u64) :
    rowOptions row = (if inc.agreed.tsOk then 12 else 0) ∧
      ∀ at' : U64, row.send.fin = .Sent at' → at'.val < row.send.max.val := by
  have synced : row.send.iss.val < row.send.una.val :=
    (hRows.slot_wf at_ row hslot).flight.bounds.retry_after_syn
      (fun zero => armed (UScalar.eq_of_val_eq zero))
  have wf := (hRows.slot_wf at_ row hslot).connected four
  have unaMax : row.send.una.val ≤ row.send.max.val :=
    Nat.le_trans wf.una_le_next wf.next_le_max
  have opening := (hRows.syn_una_iss_sync at_ row hslot four).1
  have notSynSent : row.state ≠ .SynSent := by
    intro state
    have same := opening (Or.inl state)
    rw [same] at synced
    exact Nat.lt_irrefl _ synced
  obtain ⟨_, _, _, tsRead, _, _⟩ := matched.agreed_sync four notSynSent
  refine ⟨?_, ?_⟩
  · rw [tsRead]
    unfold rowOptions
    cases row.agreed.stamps <;> rfl
  · intro at' finSent
    by_cases acknowledged : at'.val < row.send.una.val
    · omega
    · cases finAcked : ourFinAcked inc.agreed inc.proto
      · have member : inc ∈ cs (slotRecordId at_ row) := by rw [hcs]; simp
        obtain ⟨_, -, -, trace⟩ :=
          (hR.1 (slotRecordId at_ row) matched.in_names).2.2.2.2.2.2.2.2 inc member
        obtain ⟨_, maxRead, _⟩ := TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position_of_log
          matched four finAcked at' finSent trace wf.iss_le_una unaMax wf.fin_sent
          (hRows.send_max_le_buf at_ row hslot four)
        omega
      · have stateRead := (matched.state_sync four).2.2.2
        rw [finAcked] at stateRead
        have state : row.state = .FinWait2 ∨ row.state = .TimeWait := by
          cases state : row.state <;> rw [state] at stateRead <;>
            first | exact Or.inl rfl | exact Or.inr rfl | cases stateRead
        have member : inc ∈ cs (slotRecordId at_ row) := by rw [hcs]; simp
        obtain ⟨_, _, other, otherSent, below⟩ :=
          TcpLayerTopDataGeneralGoTakesText.finAcked_una_eq_max_of_wf
            ((hR.1 (slotRecordId at_ row) matched.in_names).2.2.2.2.2.2.2.2 inc member)
            (hRows.slot_wf at_ row hslot) (hRows.rows at_ row hslot) matched state
        rw [finSent] at otherSent
        cases otherSent
        exact (acknowledged below).elim

end TcpLayerSizeRefusal
