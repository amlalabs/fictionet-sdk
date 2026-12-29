import TcpLayer.Lemmas.Sack.RowRuns
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Lemmas.Start.ResetRowsPlaces

/-! # The run places of a new host's rows

`new_rowRuns`: each row of a new host has as many places for runs of reported text as the row it was given.
`rowRuns_of_reads`: two tables that read alike have the same `rowRuns`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerSackInv (tablePlaces)
open TcpLayerTopInv
open TcpProtoSpec.HostCalls (rowRuns)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
include laws

theorem rowRuns_of_reads {t t' : Rw}
    (same : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i) : rowRuns mem t' = rowRuns mem t :=
  TcpLayerSackInv.rowRuns_of_places laws (funext fun i => by rw [tablePlaces, tablePlaces, same])

theorem new_rowRuns {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {made keyed s : Tcp M Bf Rn Rw Ow}
    (new : Tcp.new mem config arenas key = ok (some made))
    (installed : TcpLayerTopStart.InstallsCookieKey mem made keyed cookieKey)
    (placed : Tcp.set_device_mtu mem keyed deviceMtu = ok s) : rowRuns mem s.rows = rowRuns mem arenas.rows := by
  have rows : s.rows = made.rows := by
    cases Library.ok_inj ((TcpEffect.Tcp.set_device_mtu_eq mem keyed _).symm.trans placed)
    cases cookieKey with
    | none => cases installed; rfl
    | some k => cases Library.ok_inj ((TcpEffect.set_cookie_key_eq mem made _).symm.trans installed); rfl
  obtain ⟨-, -, -, -, -, ⟨_, reset, rfl⟩⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp new
  rw [rows]
  exact TcpLayerSackInv.rowRuns_of_places laws (TcpLayerTopStart.reset_rows_places laws reset)

end TcpTop
