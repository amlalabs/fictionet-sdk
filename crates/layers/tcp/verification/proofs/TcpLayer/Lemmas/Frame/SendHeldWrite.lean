import TcpLayer.Lemmas.Frame.SendHeldHost

/-! # A row written back with other octets in its free send room

`rows.row_mut(at)` hands out the row at a place, and the row is written back there. The other rows read
as before (`TcpStorageLaws.rows`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrameSendHeld

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {place : Usize} {row row1 : conn.Conn Bf Rn}
  {back : Option (conn.Conn Bf Rn) → Rw}

/-- Tables that read alike at every place hold the same rows. -/
theorem RowsHeld.of_reads {rows : Rw}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (reads : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) : RowsHeld mem laws s rows :=
  ⟨count, fun i r found => ⟨r, (reads i).symm.trans found, .refl r⟩,
    fun i r found => ⟨r, (reads i).trans found, .refl r⟩⟩

theorem RowsHeld.of_write
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows place = ok (some row, back))
    (held : SendHeld (bufLaw laws) row row1) : RowsHeld mem laws s (back (some row1)) := by
  obtain ⟨count, reads⟩ := laws.rows.2.1 s.rows place row back select row1
  obtain ⟨seated, _, read, select1⟩ := laws.rows.1 s.rows place
  obtain rfl : seated = some row := congrArg Prod.fst (Library.ok_inj (select1.symm.trans select))
  refine ⟨count, fun i r1 seen => ?_, fun i r seen => ?_⟩
  · rw [reads] at seen
    split at seen
    · next chosen =>
      obtain rfl := Option.some.inj (Library.ok_inj seen)
      exact ⟨row, by rw [chosen]; exact read, held⟩
    · exact ⟨r1, seen, .refl r1⟩
  · rw [reads]
    split
    · next chosen =>
      rw [chosen] at seen
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans seen))
      exact ⟨row1, rfl, held⟩
    · exact ⟨r, seen, .refl r⟩

end TcpLayerTopFrameSendHeld
