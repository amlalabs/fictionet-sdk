import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Lemmas.Start.RowPlaces

/-! # The sizes a TCP host tells

`Tcp::buffer_sizes` tells how long the buffers of the row at a place are, and how many runs of early data it holds. A call that leaves the rows alone, such as a
write of the key for cookies or of the device MTU, does not change the answer. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopStart
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow}

theorem buffer_sizes_of_read (laws : TcpStorageLaws mem) {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    Tcp.buffer_sizes mem s at_ =
      ok (some ⟨(placesOf laws row).receive_bytes, (placesOf laws row).send_bytes, (placesOf laws row).early_runs⟩) := by
  simp only [Tcp.buffer_sizes, read, Std.bind_ok, (bufLaw laws).as_ref, (runsLaw laws).as_ref, placesOf]

/-- `Tcp::buffer_sizes` tells the sizes of the row's memory. -/
theorem buffer_sizes_eq_places (laws : TcpStorageLaws mem) {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    Tcp.buffer_sizes mem s at_ =
      ok (some ⟨(rowPlaces mem s.rows at_.val).receive_bytes, (rowPlaces mem s.rows at_.val).send_bytes,
        (rowPlaces mem s.rows at_.val).early_runs⟩) := by
  rw [rowPlaces_of_read laws read, buffer_sizes_of_read laws read]

/-- A place without a row has no sizes to tell. -/
theorem buffer_sizes_none {at_ : Usize}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok none) :
    Tcp.buffer_sizes mem s at_ = ok none := by
  simp only [Tcp.buffer_sizes, read, Std.bind_ok]

theorem buffer_sizes_of_rows (same : s.rows = t.rows) : Tcp.buffer_sizes mem s = Tcp.buffer_sizes mem t := by
  funext at_
  simp only [Tcp.buffer_sizes, same]

theorem installs_buffer_sizes {cookieKey : Option TcpCookieKey} (installed : InstallsCookieKey mem s t cookieKey) :
    Tcp.buffer_sizes mem t = Tcp.buffer_sizes mem s := by
  cases cookieKey with
  | none => exact congrArg _ installed
  | some _ =>
    cases Library.ok_inj ((TcpEffect.set_cookie_key_eq _ _ _).symm.trans installed)
    exact buffer_sizes_of_rows rfl

end TcpTop
