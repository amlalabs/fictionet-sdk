import TcpLayer.Top.Calls.PutOffOnlyStart
import TcpLayer.Top.Join.TableGrown

/-! # What is put off, through a growth of the table

A row that comes is not put off, and is plain (`PutOffOnly.grown`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage TcpLayerTopInv TcpLayerTopJoin TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {rows : Rw}
  {added : List (conn.Conn Bf Rn)} {t : Nat} {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}

private theorem RowWithoutMemory.plain {row : conn.Conn Bf Rn} (made : RowWithoutMemory mem row) : PlainRow row :=
  have ⟨_, _, _, _, _, _, made⟩ := made
  emptied_plain (TcpEffect.closed_with_flight_clear made).2

theorem PutOffOnly.grown (laws : TcpStorageLaws mem) (put : PutOffOnly mem t Q s)
    (grown : RowsGrown mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst s.rows rows added)
    (without : ∀ row ∈ added, RowWithoutMemory mem row) : PutOffOnly mem t Q { s with rows } := by
  obtain ⟨n, counted⟩ := put.counted
  obtain ⟨n', counted', -⟩ := id (grown n counted)
  have back {i row} (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row)) :=
    (grown_slots laws ⟨n, counted⟩ grown).2 i row (slotSome_of_read (s := { s with rows }) laws ⟨n', counted'⟩ read)
  refine { put with
    counted := ⟨n', counted'⟩
    rows := fun now_ _ _ read marked => (back read).elim (fun ⟨_, _, _, old⟩ => put.rows now_ old marked) fun new => ?_
    reset := fun on now_ => (put.reset on now_).kept .of_same
    plain := { put.plain with
      rows := fun i _ read => (back read).elim (fun ⟨_, _, _, old⟩ => put.plain.rows i _ old) fun new => RowWithoutMemory.plain (without _ new) } }
  have mask := ((without _ new).fresh (laws := laws)).1.cold_mask
  exact absurd (by rw [show UScalar.val _ = 0 from congrArg (·.val) mask, Nat.zero_and]) marked

end TcpTop
