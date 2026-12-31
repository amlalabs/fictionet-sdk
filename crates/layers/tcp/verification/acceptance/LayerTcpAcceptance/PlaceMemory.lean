import LayerTcpAcceptance.CallAnswers
import LayerTcpAcceptance.SettleFormMeets
import TcpLayer.Lemmas.Start.RowPlaces
import TcpLayer.Top.Answers.Send

/-! # Each place has the memory the log says

A row's send buffer is as long as that of its connection (`sendOctets`), and a place has memory when its next connection
gets some (`placeMemory`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerAnswers

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem GivesOf.rows (given : GivesOf mem laws c s l h) :
    ∃ cs, RowsInv mem laws ((c.host mem).after l) c.key c.cookieKey c.deviceMtu.val s cs (project l) := by
  obtain ⟨⟨-, _, base, -⟩, -⟩ := given
  obtain ⟨cs, _, rows, -⟩ := base.witness
  exact ⟨cs, rows.1⟩

theorem GivesOf.send_octets (given : GivesOf mem laws c s l h) {slot : Usize} {row : conn.Conn Bf Rn}
    (present : SlotSome mem s slot row) : sendOctets mem c l (slotRecordId slot row) = sendSize laws row := by
  obtain ⟨_, rows⟩ := given.rows
  exact (rows.slot_wf slot row present).send_storage.symm

theorem GivesOf.memory (given : GivesOf mem laws c s l h) (slot : Usize) :
    Tcp.has_memory mem s slot = ok true ↔ (placeMemory mem c l slot).HasMemory := by
  obtain ⟨_ | row, _, read, -⟩ := laws.rows.1 s.rows slot
  · exact iff_of_false (fun has => nomatch Library.ok_inj (has.symm.trans (TcpEffect.Tcp.has_memory_none read)))
      (given.2.vacant slot read)
  · have present := slotSome_of_read laws (counted_of_rel given.1) read
    obtain ⟨_, rows⟩ := given.rows
    have same : placeMemory mem c l slot = _ :=
      (rows.ungiven_places slot row present 0#u64 (.inl rfl)).trans (rows.slot_wf slot row present).places
    obtain ⟨_, run, has⟩ := TcpEffect.Tcp.has_memory_some read (TcpLayerTopStart.memoryHas_placesOf laws row)
    rw [run, Result.ok.injEq, has, same]

end TcpLayerAcceptance
