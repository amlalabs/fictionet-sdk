import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.ListenEmpty
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.SettleRel

/-! # No step queues something to send on a row in LISTEN

`ListensEmpty` after a call and after a settlement of the host with settlements. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {before after : Tcp M Bf Rn Rw Ow}

theorem ListensEmpty.of_step (laws : TcpStorageLaws mem) (empty : ListensEmpty mem before) {mtu : U32}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call before now question = ok (answer, after)) :
    ListensEmpty mem after := by
  match question with
  | .inl (_, _) =>
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact empty.of_call (callRows_in_place laws counted inner)
  | .inr (.inl (_, _)) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact empty.of_settle laws counted settle
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact empty.of_holders (RunsKept.of_pull laws pull).holders

end TcpLayerTopJoin
