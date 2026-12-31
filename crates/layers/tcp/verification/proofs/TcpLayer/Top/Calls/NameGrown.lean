import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Join.TableGrown

/-! # A table that grows keeps every connection

A row that comes at the end has no number, so it has no name of the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName} {rows : Rw} {added : List (conn.Conn Bf Rn)}

/-- A row that has a name of the log was there before. -/
theorem named_slot_grown (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (named : tcpNameId nm ∈ HostForm.names (toHostLog (project l)))
    (grown : RowsGrown mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst s.rows rows added)
    (without : ∀ row ∈ added, RowWithoutMemory mem row) {row : conn.Conn Bf Rn}
    (slot : SlotSome mem { s with rows } nm.row row) (same : row.generation = nm.generation) :
    SlotSome mem s nm.row row := by
  obtain ⟨numbered, -, counted⟩ := named_number rel named
  exact ((grown_slots laws counted grown).2 _ row slot).resolve_right fun new =>
    numbered (same.symm.trans ((without row new).unnumbered laws).1)

end TcpTop
