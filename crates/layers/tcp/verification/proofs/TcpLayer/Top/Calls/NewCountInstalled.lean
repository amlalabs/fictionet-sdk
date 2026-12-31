import TcpLayer.Top.Calls.NewCount
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Effect.Tcp.SetCookieKey

/-! # Row count of the host the stack starts from

The host a network starts from is the one `Tcp::new` gives, with the cookie key set when there is
one (`InstallsCookieKey`). Setting the key leaves the rows, so under lawful row storage that host's
row table has the count of the row arena `Tcp::new` was given. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- The cookie key changes no row. -/
theorem installed_rows {mem : memory.Memory M Bf Rn Rw Ow} {cookieKey : Option TcpCookieKey} {made host : Tcp M Bf Rn Rw Ow}
    (installed : TcpLayerTopStart.InstallsCookieKey mem made host cookieKey) : host.rows = made.rows := by
  cases cookieKey with
  | none => exact congrArg Tcp.rows (show host = made from installed)
  | some _ => cases Library.ok_inj ((TcpEffect.set_cookie_key_eq _ _ _).symm.trans installed); rfl

theorem new_rows_count_installed {mem : memory.Memory M Bf Rn Rw Ow}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {made host : Tcp M Bf Rn Rw Ow}
    (new : Tcp.new mem config arenas key = ok (some made))
    (installed : TcpLayerTopStart.InstallsCookieKey mem made host cookieKey) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok n ∧
      config.connections.val ≤ n.val := by
  obtain ⟨n, counted, kept, enough⟩ := new_rows_count_kept rows new
  exact ⟨n, counted, by rw [installed_rows installed]; exact kept, enough⟩

#print axioms new_rows_count_installed

end TcpTop
