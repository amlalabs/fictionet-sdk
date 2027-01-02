import TcpLayer.Lemmas.RowsInvPlus.WithTurn
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.InPlace.Names

/-! # The relation of a host reads of the turn only that it is a place of the table -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

theorem TcpRel.with_turn {s a : Tcp M Bf Rn Rw Ow} {l l' : List TcpSettleEv} {h h' : List LayerEvSettle}
    (origin : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu a l' h')
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows) {turn : Usize}
    (place : turn = s.turn ∨
      ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧ turn.val < n.val) :
    TcpRel mem laws config key cookieKey deviceMtu { a with turn := turn } l' h' := by
  obtain ⟨_, _, start, _⟩ := origin
  obtain ⟨kept, hBase, inv, names, waits, trace, agrees, accounted, held, losses, skips, leads⟩ := rel
  have same : RowsKept mem a { a with turn := turn } := (RowsKept.refl a).of_same_rows rfl
  exact ⟨kept, hBase, start.with_turn inv count place, names.of_same_log same.holders, waits, trace, agrees,
    accounted.of_same_rows rfl, held.of_same_log same (.of_rows rfl), losses, skips, { leads with known := { leads.known with } }⟩

end TcpTop
