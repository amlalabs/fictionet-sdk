import FictionetLayerTcp.Groups.cookie_Tcp_confirms_cookie
import TcpLayer.Lemmas.Handshake.Cookie.Path.ConfirmTotal
import TcpSegmentRfc

/-! # `Tcp::confirms_cookie`: a segment that opens a connection from a cookie, before it is taken

It answers on every host, and only a row in LISTEN confirms a cookie. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace TcpLayerCookieConfirmTotal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- No row confirms no cookie. -/
theorem confirms_cookie_none (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (bytes : Slice U8) (now : U64) :
    cookie.Tcp.confirms_cookie mem s none ends bytes now = ok false := rfl

theorem confirms_cookie_spec (laws : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (found : Option Usize) (ends : conn.Ends) {bytes : Slice U8} (now : U64)
    (long : TcpProtoSpec.fixedHeaderLen ≤ bytes.length) :
    ∃ confirms, cookie.Tcp.confirms_cookie mem s found ends bytes now = ok confirms ∧ (confirms = true →
      ∃ i row, found = some i ∧ mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) ∧
        row.incarnation.state = .Listen) := by
  have word (i : Usize) (fits : i.val + 4 ≤ bytes.length) : ∃ w, be32 bytes i = ok w :=
    (Library.ok_of_spec (TcpSegmentRfc.be32_spec bytes i fits)).imp fun _ => And.left
  unfold TcpProtoSpec.fixedHeaderLen at long
  match found with
  | none => exact ⟨false, rfl, nofun⟩
  | some i =>
  obtain ⟨_ | row, -, read, -⟩ := laws.1 s.rows i
  · exact ⟨false, by simp only [cookie.Tcp.confirms_cookie, read, bind_ok], nofun⟩
  obtain ⟨seq, readSeq⟩ := word 4#usize (by scalar_tac)
  obtain ⟨ack, readAck⟩ := word 8#usize (by scalar_tac)
  obtain ⟨flags, readFlags, -⟩ := Library.ok_of_spec (Slice.index_usize_spec bytes 13#usize (by scalar_tac))
  obtain ⟨r, confirmed⟩ := cookie_of_total mem s ends
    ⟨seq, ack, flags, 0#u16, 0#u16, 0#usize, 0#usize, none⟩ now
  by_cases state : row.incarnation.state = .Listen
  · exact ⟨core.option.Option.is_some r, by
      simp only [cookie.Tcp.confirms_cookie, read, state, readSeq, readAck, readFlags, confirmed, bind_ok, ↓reduceIte],
      fun _ => ⟨i, row, rfl, read, state⟩⟩
  · refine ⟨false, ?_, nofun⟩
    simp only [cookie.Tcp.confirms_cookie, read, bind_ok]
    cases is : row.incarnation.state <;> first
      | exact absurd is state
      | simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- Whether a cookie is confirmed is the same at each listening row. -/
theorem confirms_cookie_listening {s : Tcp M Bf Rn Rw Ow} {i j : Usize} {row other : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (state : row.incarnation.state = .Listen)
    (read' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some other))
    (state' : other.incarnation.state = .Listen) (ends : conn.Ends) (bytes : Slice U8) (now : U64) :
    cookie.Tcp.confirms_cookie mem s (some i) ends bytes now = cookie.Tcp.confirms_cookie mem s (some j) ends bytes now := by
  simp only [cookie.Tcp.confirms_cookie, read, state, read', state', bind_ok]

end TcpLayerCookieConfirmTotal
