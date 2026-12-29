import TcpLayer.Top.Join.ResolutionHost.CallRows
import TcpLayer.Top.Join.ResolutionHost.ConnWaiter
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Stream.NamedMut

/-! # RELEASE marks the row its name holds, or is refused and keeps the rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem callRows_host_release_with_markers (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_release mem s now nm = ok (x, s')) : CallRows mem s s' (.Release nm) x ∧ CallWaitersKept mem s s' := by
  rw [TcpEffect.Tcp.host_release_eq] at run
  obtain ⟨⟨o, restore⟩, named, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have lookup := (TcpEffect.named_mut_effect mem s nm o restore).mp named
  cases lookup with
  | missing select =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.of_rowsKept (.of_vacant laws select rfl) (fun _ _ named => by cases named)
      (fun _ _ taken => by cases taken), .of_rows (laws.rows.2.2.2 _ _ _ select)⟩
  | stale select _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.of_rowsKept (.of_same_back laws select rfl) (fun _ _ named => by cases named)
      (fun _ _ taken => by cases taken), .of_write laws select rfl (fun _ _ => rfl)⟩
  | @live row back select current =>
    obtain ⟨closed, released, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨_, _, read, edit⟩ := laws.rows.1 s.rows nm.row
    obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans select))
    have prior := slotSome_of_read laws counted read
    obtain ⟨orphaned, kept, marker⟩ := TcpEffect.release_application_waiter_frame released
    exact ⟨.released rfl rfl (.of_write laws select rfl) prior current.2.1
      ((slot_write laws select rfl).2.2 _ prior).2 ⟨orphaned, kept⟩
      (fun side prior => TcpEffect.release_application_shut side prior released),
      .of_write laws select rfl (fun _ => marker)⟩

theorem callRows_host_release (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_release mem s now nm = ok (x, s')) : CallRows mem s s' (.Release nm) x :=
  (callRows_host_release_with_markers laws counted run).1

end TcpLayerTopJoin
