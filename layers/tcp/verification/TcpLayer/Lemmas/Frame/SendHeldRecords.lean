import TcpLayer.Lemmas.Frame.SendHeldHost
import TcpLayer.Lemmas.RowsInvPlus.Kit

/-! # The row records across a write in a send room

The row records read no send ring storage: a row whose send ring storage was
written in its free room keeps them (`rowRecords_of_sendStorage`, the kit's
`rowRecords_of_append` with no log entry and every field kept), so
`RecordsInv` carries over to the host after a caller wrote in a send room
(`RowsHeld`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrameSendHeld

/-- A row whose send ring storage changed keeps its records against the same log. -/
theorem rowRecords_of_sendStorage {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg} (t : Bf)
    (h : RowRecords deviceMtu lwE row inc) :
    RowRecords deviceMtu lwE { row with send_buffer := { row.send_buffer with storage := t } } inc :=
  rowRecords_of_append (es := []) h rfl rfl rfl rfl (SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl
    (Nat.le_refl _) rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
      rfl rfl (Nat.le_refl _) rfl rfl rfl id rfl rfl
      (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl) rfl rfl id id id (fun _ => id) st)
    rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id rfl rfl rfl rfl rfl rfl id
    rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

theorem lastRecords_of_sendStorage {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {L : List (Inc Msg)} (t : Bf)
    (h : LastRecords deviceMtu lwE row L) :
    LastRecords deviceMtu lwE { row with send_buffer := { row.send_buffer with storage := t } } L :=
  h.of_kept (fun _ _ r => rowRecords_of_sendStorage t r)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {rows₁ : Rw}

theorem recordsInv_of_rowsHeld {cs : Nat → List (Inc Msg)}
    (H : RowsHeld mem laws s rows₁) (hrec : RecordsInv deviceMtu laws s cs) :
    RecordsInv deviceMtu laws { s with rows := rows₁ } cs := fun i r₁ hs => by
  obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
  exact ⟨lastRecords_of_sendStorage t (hrec.records i r hs0),
    (hrec.ends i r hs0).of_kept rfl rfl rfl rfl id rfl⟩

end TcpLayerTopFrameSendHeld
