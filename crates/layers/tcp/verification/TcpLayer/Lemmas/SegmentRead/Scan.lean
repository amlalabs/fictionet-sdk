import TcpLayer.Lemmas.Flow.OneConnection
import TcpLayer.Inv.TopInv.OfFrame

/-! # The scan picks the row of the segment's connection

With one connection for the segment's ports, `find_for` answers the row whose ends match. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerFlow (OneConnection)

set_option autoImplicit false

namespace TcpLayerSegmentRead

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- With one connection for the segment's ports, the scan picks its row. -/
theorem scan_finds (laws : TcpStorageLaws mem) {t : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t.rows i = ok (some b, put))
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok n)
    (one : OneConnection mem t.rows net sp dp)
    (ends : TcpLayerTopHandshakeSpecs.MatchesPeerConn b net sp dp) :
    Tcp.find_for mem t net sp dp = ok (some i) := by
  obtain ⟨n, counted⟩ := counted
  obtain ⟨o, _, read, borrow⟩ := laws.rows.1 t.rows i
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (row.symm.trans borrow)
  obtain ⟨m, matched, connection, -⟩ := TcpLayerTopHandshakeSpecs.matches_peer_spec b net sp dp
  obtain rfl := connection.mpr ends
  have here : TcpLayerFindFor.Answers mem t.rows net sp dp i .Connection := .inr ⟨b, read, matched⟩
  refine (TcpLayerFindFor.find_for_effect t net sp dp _).mpr ⟨n, counted, .connection ?_ here ?_⟩
  · by_contra past
    have none := laws.rows.2.2.1 t.rows n i counted (by omega)
    cases Library.ok_inj (read.symm.trans none)
  · intro j before
    obtain ⟨o, _, slot, -⟩ := laws.rows.1 t.rows j
    cases o with
    | none => exact .inr (.inl ⟨slot, rfl⟩)
    | some r =>
      obtain ⟨m, answer⟩ := TcpLayerFindFor.matches_peer_ok r net sp dp
      cases m with
      | Listener => exact .inl (.inr ⟨r, slot, answer⟩)
      | No => exact .inr (.inr ⟨r, slot, answer⟩)
      | Connection =>
        have same := one j i (.inr ⟨r, slot, answer⟩) here
        subst same
        omega

end TcpLayerSegmentRead
