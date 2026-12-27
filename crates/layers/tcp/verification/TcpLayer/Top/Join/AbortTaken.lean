import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Top.Answers.Host
import TcpLayer.Top.Answers.InPlace
import TcpLayer.Top.Join.RowsKept

/-! # A taken ABORT names a connection the host holds -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerStepClock

set_option autoImplicit false

namespace TcpLayerTopJoin

theorem abort_taken {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {who : fictionet_interface_streams.tcp.TcpName} {data : Slice U8} {octets : List U8}
    (run : TcpProtoSpec.HostCalls.inPlaceCall mem before now (.Abort who, data) = ok ((.Taken, octets), after)) :
    ∃ row, SlotSome mem before who.row row ∧ TcpEffect.namesLiveRow who row := by
  have abort : Tcp.host_abort mem (stepped before now) (effNow before now) who = ok (.Taken, after) :=
    TcpLayerAnswers.in_place_call run
  have rows : (stepped before now).rows = before.rows := by unfold stepped; split <;> rfl
  obtain ⟨entry, back, read, lent⟩ := laws.rows.1 before.rows who.row
  cases entry with
  | none =>
    rw [TcpEffect.Tcp.host_abort_eq, rows, lent, bind_ok] at abort
    simp only [uncurry_apply_pair] at abort
    cases (Library.ok_pair_inj abort).1
  | some row =>
    refine ⟨row, slotSome_of_read laws counted read, ?_⟩
    by_contra dead
    cases (TcpLayerAnswers.abort_answer laws.rows (rows ▸ read) abort).1 dead

end TcpLayerTopJoin
