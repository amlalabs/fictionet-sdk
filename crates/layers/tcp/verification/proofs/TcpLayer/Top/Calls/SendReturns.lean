import TcpLayer.Effect.Stream.WriteSendAt
import TcpLayer.Lemmas.Data.Send.FreeRunsLeft
import TcpLayer.Lemmas.Data.Send.WriteTaken
import TcpLayer.Top.Calls.IoAnswersCore

/-! # The two forms of SEND return -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- `write_send_at` returns, at every place and whatever octets it is given. -/
theorem write_send_at_returns (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (now : U64) (place : Usize)
    (data : Slice U8) : ∃ answer s', stream.Tcp.write_send_at mem s now place data = ok (answer, s') := by
  obtain ⟨found, back, read, select⟩ := laws.rows.1 s.rows place
  cases found with
  | none => exact ⟨_, _, TcpEffect.write_send_at_vacant mem s now place data select⟩
  | some row =>
    cases owned : row.orphaned with
    | true => exact ⟨_, _, TcpEffect.write_send_at_released mem s now place data select owned⟩
    | false =>
      cases refusal : TcpEffect.sendRefusal row with
      | some e =>
        obtain ⟨_, told⟩ : ∃ te, tcp_error_of e = ok te := by
          rw [TcpEffect.tcp_error_of_eq]
          cases e <;> exact ⟨_, rfl⟩
        exact ⟨_, _, TcpEffect.write_send_at_refused mem s now place data select owned refusal told⟩
      | none =>
        obtain ⟨past, limit, -⟩ := TcpLayerTopDataUser.user_send_past_limit_spec
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
        cases past with
        | true => exact ⟨_, _, TcpEffect.write_send_at_past mem s now place data select owned refusal limit⟩
        | false =>
          obtain ⟨_, _, _, wrote, -⟩ := TcpLayerTopDataSend.write_taken mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) data (row_wf_of_rel rel read owned).1 refusal limit
          exact ⟨_, _, TcpEffect.write_send_at_taken mem s now place data select owned refusal limit wrote⟩

/-- `send_room` returns, for every name. -/
theorem send_room_returns (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (nm : TcpName) :
    ∃ lent back, stream.Tcp.send_room mem s nm = ok (lent, back) := by
  obtain ⟨found, back, named, -, -, live⟩ := TcpLayerTopDataSendRoom.named_mut_spec mem laws s nm
  cases found with
  | none => exact ⟨_, _, (TcpEffect.send_room_effect mem s nm _ _).mpr (.missing named)⟩
  | some row =>
    obtain ⟨_, _, free, -⟩ := TcpLayerTopDataSendRoom.free_runs_left (bufLaw laws) row.send_buffer
      (row_wf_of_rel rel (live row rfl).1 (TcpEffect.named_mut_live named).2.2).1
    exact ⟨_, _, (TcpEffect.send_room_effect mem s nm _ _).mpr (.live named free)⟩

end TcpTop
