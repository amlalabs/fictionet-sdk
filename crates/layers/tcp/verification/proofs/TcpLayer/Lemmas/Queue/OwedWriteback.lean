import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel

/-! # A host whose owed ring was written back unchanged

`queue_owed` on a full ring writes its borrow back (`back places`) and
queues nothing: the owed arena reads the same (`view`) but need not be the
same value. Every group of the relation reads the arena only through `view`,
so each holds of the written-back host when it holds of the host
(`owed_writeback`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {h : List LayerEv}

theorem RowsBody.with_owed (inv : RowsBody mem laws config key cookieKey deviceMtu s cs l) (o : Ow) :
    RowsBody mem laws config key cookieKey deviceMtu { s with owed := o } cs l := by
  cases inv; constructor <;> assumption

theorem RowsInv.with_owed (inv : RowsInv mem laws config key cookieKey deviceMtu s cs l) (o : Ow) :
    RowsInv mem laws config key cookieKey deviceMtu { s with owed := o } cs l :=
  { toRowsBody := inv.toRowsBody.with_owed o
    names_given := inv.names_given
    gen_given := inv.gen_given
    handOffs_complete := inv.handOffs_complete
    handoff_recipient := inv.handoff_recipient
    handoff_isn_floor := inv.handoff_isn_floor
    paws_used := inv.paws_used
    sends_covered := inv.sends_covered
    first_values := inv.first_values
    timers_kept := inv.timers_kept }

theorem NotBeforeInv.with_owed (inv : NotBeforeInv deviceMtu mem laws s cs l) (o : Ow) :
    NotBeforeInv deviceMtu mem laws { s with owed := o } cs l := by
  cases inv; constructor <;> assumption

theorem DueInv.with_owed (inv : DueInv deviceMtu mem laws s cs l) (o : Ow) :
    DueInv deviceMtu mem laws { s with owed := o } cs l := by
  cases inv; constructor <;> assumption

/-- The relation and its record groups move to the host with its owed arena
written back unchanged. -/
theorem owed_writeback {next : Tcp M Bf Rn Rw Ow}
    (hview : (owedLaw laws).view next.owed = (owedLaw laws).view s.owed)
    (hshape : next = { s with owed := next.owed })
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (nb : NotBeforeInv deviceMtu mem laws s cs l)
    (due : DueInv deviceMtu mem laws s cs l) :
    TcpTopRel mem laws config key cookieKey deviceMtu next l h ∧ RowsInv mem laws config key cookieKey deviceMtu next cs l ∧
      NotBeforeInv deviceMtu mem laws next cs l ∧ DueInv deviceMtu mem laws next cs l := by
  obtain ⟨o, rfl⟩ : ∃ o, next = { s with owed := o } := ⟨next.owed, hshape⟩
  exact ⟨TcpLayerTopHandshakeArriveDispatch.tcpTopRel_of_owed_view_eq (s := s) hview rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl (fun _ => rfl) rel,
    rows.with_owed o, nb.with_owed o, due.with_owed o⟩

end TcpLayerTopInv
