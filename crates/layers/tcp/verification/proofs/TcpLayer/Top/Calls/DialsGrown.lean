import TcpLayer.Top.Calls.DialClock
import TcpLayer.Top.Calls.DialsStand
import TcpLayer.Top.Calls.NameGrown

/-! # The dials, through a growth of the table

A row that comes is closed and has sent nothing, so it is no dial. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin TcpRowKept
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {rows : Rw} {added : List (conn.Conn Bf Rn)}
  {nm : TcpName} {chosen : Option Nat}

/-- A row that comes is closed and has sent nothing. -/
theorem row_without_memory {row : conn.Conn Bf Rn} (made : RowWithoutMemory mem row) :
    row.incarnation.state = .Closed ∧ SentNothing row :=
  have ⟨_, _, _, _, _, _, made⟩ := made
  cleared_row (TcpEffect.closed_with_flight_clear made).2

variable (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
  (more : RowsGrown mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst s.rows rows added)
  (without : ∀ row ∈ added, RowWithoutMemory mem row)
include counted more without

theorem DialsMarked.grown (laws : TcpStorageLaws mem) (marked : DialsMarked mem s) :
    DialsMarked mem { s with rows } := fun i row slot =>
  ((grown_slots laws counted more).2 i row slot).elim (marked i row) fun new =>
    have ⟨closed, unsent⟩ := row_without_memory (without row new)
    ⟨fun state => (nomatch closed.symm.trans state), fun _ => ⟨unsent, fun state => nomatch closed.symm.trans state⟩⟩

theorem DialClock.grown (laws : TcpStorageLaws mem) (clock : DialClock mem s nm chosen) :
    DialClock mem { s with rows } nm chosen := fun row slot same open_ =>
  ((grown_slots laws counted more).2 _ row slot).elim (clock row · same open_) fun new =>
    absurd (row_without_memory (without row new)).1 open_

omit counted in
theorem DialsStand.grown (stand : DialsStand mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) :
    DialsStand mem laws config key cookieKey deviceMtu { s with rows } l h := by
  obtain ⟨-, _, base, -⟩ := id rel
  obtain ⟨_, -, table, -⟩ := base.witness
  exact stand.same rel (stand.marked.grown (table.rows.count_ok.imp fun _ found => found.1) more without laws)
    fun _ named row slot same => ⟨row, named_slot_grown rel named more without slot same, same, .of_held (.refl row)⟩

end TcpTop
