import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Lemmas.Flow.TakeByFindFor

/-! # The row that a segment is for is the one that a scan finds

With one connection for each pair the scan names the row that holds the connection of a segment, and the row filed for a
pair is the one that the scan names. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv (SlotSome)

set_option autoImplicit false

namespace TcpLayerFlow

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
  {network : fictionet_proto_tcp.segment.Network} {source destination : U16}

/-- The scan names the row that holds the connection of the segment. -/
theorem find_for_of_matched (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (one : OneConnection mem s.rows network source destination) {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
    (matched : TcpLayerTopHandshakeSpecs.MatchesPeerConn row network source destination) :
    Tcp.find_for mem s network source destination = ok (some i) := by
  obtain ⟨_, counted, below, read⟩ := slot
  exact find_for_connection laws one counted below (answers_of_matches read matched)

/-- Where the scan ends at no connection no row holds one. -/
theorem oneConnection_of_find_for {found : Option Usize} {count : Usize}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (scan : Tcp.find_for mem s network source destination = ok found)
    (free : ∀ i, found = some i → ¬ TcpLayerFindFor.Answers mem s.rows network source destination i .Connection) :
    OneConnection mem s.rows network source destination := by
  intro i _ answer _
  exfalso
  obtain ⟨count', counted', picks⟩ := (TcpLayerFindFor.find_for_effect ..).mp scan
  cases Library.ok_inj (counted.symm.trans counted')
  have below : i.val < count.val := by
    obtain ⟨row, read, -⟩ := conn_row_of_answers answer
    by_contra past
    cases Library.ok_inj (read.symm.trans (laws.2.2.1 s.rows count i counted (Nat.le_of_not_lt past)))
  cases picks with
  | connection _ answers _ => exact free _ rfl answers
  | listener _ _ others _ =>
    rcases others i below with is | is <;> cases TcpLayerFindFor.answers_unique answer is
  | none all => cases TcpLayerFindFor.answers_unique answer (all i below)

/-- The row that a segment is for is the one that the scan names. -/
theorem rowFor_of_find_for {found : Option Usize} {count : Usize}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (one : OneConnection mem s.rows network source destination)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (scan : Tcp.find_for mem s network source destination = ok found) :
    TcpEffect.rowFor mem s network source destination = ok found := by
  obtain ⟨filed, read⟩ := find_filed_ok laws counted network source destination
  unfold TcpEffect.rowFor
  rw [read, bind_ok]
  cases filed with
  | none => exact scan
  | some _ => exact (find_filed_find_for laws one read).symm.trans scan

end TcpLayerFlow
