import TcpLayer.Top.Join.NamesStart

/-! # The rows of a new host have generation 0 -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- `Tcp::new` leaves every row with generation 0, and the cookie key and the device's MTU change no row. -/
theorem fresh_rows_unnumbered {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {fresh host : Tcp M Bf Rn Rw Ow}
    (start : Tcp.new mem config arenas key = ok (some fresh))
    (installed : TcpLayerTopStart.InstallsCookieKey mem fresh host cookieKey) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem host i row) : row.generation = 0#u64 := by
  obtain ⟨_, _, _, read⟩ := slot
  exact (RowsUntagged.on_cookie_key (TcpLayerTop.RowsUntagged.of_new rows start) installed i row read).2.1

end TcpLayerTopJoin
