import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # `TcpTopInvPlus` reads of the turn only that it is a place of the table -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The turn of `a`, whose table has as many places as that of `s`, may be the turn of `s` or any of those places. -/
theorem TcpTopInvPlus.with_turn {config₀ : TcpHostConfig} {s a : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
    {h h' : List LayerEv}
    (origin : TcpTopInvPlus mem laws config₀ key cookieKey deviceMtu s l h)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu a l' h')
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows) {turn : Usize}
    (place : turn = s.turn ∨
      ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧ turn.val < n.val) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu { a with turn := turn } l' h' := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact { H with
    clock_inv := { H.clock_inv with
      turn_bound := fun n counted => by
        rw [count] at counted
        rcases place with rfl | ⟨_, again, inside⟩
        · exact origin.clock_inv.turn_bound n counted
        · cases Library.ok_inj (again.symm.trans counted); exact .inr inside }
    host_queue := { H.host_queue with }
    witness := ⟨cs, reads, ⟨{ rows.1 with }, rows.2⟩, { notBefore with }, { due with }⟩ }

end TcpLayerTopRowsInvPlus
