import TcpLayer.Top.Calls.HostCounts
import TcpLayer.Top.Join.NumbersKept

/-! # A call on the host leaves the number of rows

`call_keeps_count`: whatever is asked, a host call, a settlement or a pull. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}

theorem call_keeps_count (laws : TcpStorageLaws mem) {mtu : U32} {now : U64} {question : TcpSettleCall}
    {answer : TcpSettleAnswer} (run : (tcpHostApiWithSettleOn mem mtu).call before now question = ok (answer, after)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows := by
  match question with
  | .inr (.inl _) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact TcpTop.settle_keeps_count laws settle
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact TcpTop.pull_report_at_keeps_count laws pull
  | .inl (call, data) =>
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    unfold TcpProtoSpec.HostCalls.inPlaceCall at inner
    cases call <;> dsimp only at inner
    case SendWritten =>
      obtain ⟨⟨room, back⟩, roomRun, inner⟩ := Library.bind_ok_inv inner
      simp only [uncurry_apply_pair] at inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      refine (TcpTop.host_call_keeps_count laws host).trans ?_
      split <;> exact (rowsKept_send_room laws roomRun _).count
    case ReceiveRead =>
      obtain ⟨_, _, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact TcpTop.host_call_keeps_count laws host
    all_goals
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact TcpTop.host_call_keeps_count laws host

#print axioms call_keeps_count

end TcpLayerTopJoin
