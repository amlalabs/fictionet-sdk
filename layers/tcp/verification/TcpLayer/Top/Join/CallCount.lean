import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Top.Calls.HostCounts
import TcpLayer.Top.Join.NumbersKept

/-! # A call on the host leaves the number of rows

`call_keeps_count`: whatever is asked, a host call, a settlement or a pull. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}

/-- A pull keeps the number of rows. -/
private theorem pull_keeps_count (laws : TcpStorageLaws mem) {now : U64} {up}
    (run : (tcpTakes mem).pull before now = ok (up, after)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows := by
  have spec := TcpLayerTopClosePull.takes_pull_spec mem before now
  change (tcpTakes mem).pull before now = _ at spec
  rw [run] at spec
  split at spec
  · generalize made : (if before.clock.val < (TcpLayerStepClock.clockAt now).val then
      { before with clock := TcpLayerStepClock.clockAt now } else before) = clocked at spec
    have same : clocked.rows = before.rows := by rw [← made]; split <;> rfl
    have counts := spec.symm
    rw [TcpEffect.Tcp.pull_report_eq] at counts
    obtain ⟨count, read, _⟩ := Library.bind_ok_inv counts
    obtain ⟨_, _, _, pulled, out⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows clocked count read
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (spec.trans pulled)
    rcases out with ⟨_, _, skim⟩ | ⟨_, _, _, _, _, _, _, skim, _, _, _, _, counted, _⟩
    · exact skim.1.trans (congrArg _ same)
    · exact (counted.trans skim.1).trans (congrArg _ same)
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj spec
    rfl

theorem call_keeps_count (laws : TcpStorageLaws mem) {mtu : U32} {now : U64} {question : TcpSettleCall}
    {answer : TcpSettleAnswer} (run : (tcpHostApiWithSettleOn mem mtu).call before now question = ok (answer, after)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows := by
  match question with
  | .inr (.inl _) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (TcpTop.settle_others laws settle).count
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact pull_keeps_count laws pull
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
