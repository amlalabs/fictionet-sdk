import TcpLayer.Inv.TopInv.RowDefs.TsOffset
import TcpLayer.Lemmas.Handshake.Open.TsOffset

/-! # A row that takes the timestamp offset of its ends when a condition holds

`host_set` (a SET that turns the Timestamps offer on) and the TIME-WAIT arm of
`arrive_row_with` (a reopen that offers Timestamps) end the same way: when
their condition holds, the row takes the offset of its ends (RFC 7323 section
5.4), and otherwise it is kept. `Stamped key row row' cond` says what that
answers; `seat_stamped` gives it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTsStamped

variable {B E : Type}

/-- Row `row'` is row `row` with the offset of its ends seated when `cond` holds. -/
structure Stamped (key : Std.Array U8 32#usize) (row row' : conn.Conn B E) (cond : Bool) : Prop where
  /-- Only the timestamp offset changes. -/
  rest : ∃ off, row' = { row with incarnation.send_cold := { row.send_cold with ts_offset := off } }
  /-- When `cond` holds the row takes the offset of its ends. -/
  seated : cond = true →
    row'.send_cold.ts_offset.val =
      (tcpTsOffset key
        (match row.ends.network with
         | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
         | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv)
        (UInt16.ofNat row.ends.local_port.val)
        (UInt16.ofNat row.ends.remote_port.val)) % 4294967296
  /-- Otherwise the row is kept. -/
  kept : cond = false → row' = row

theorem seat_stamped (key : Std.Array U8 32#usize) (row : conn.Conn B E) (cond : Bool) :
    ∃ row', (if cond then do
        let off ← ts_offset key row.incarnation.ends
        ok { row with incarnation.send_cold := { row.incarnation.send_cold with ts_offset := off } }
      else ok row) = ok row' ∧ Stamped key row row' cond := by
  cases cond
  · refine ⟨row, rfl, ?_⟩
    exact
      { rest := ⟨row.send_cold.ts_offset, rfl⟩
        seated := fun h => nomatch h
        kept := fun _ => rfl }
  · obtain ⟨off, computed, value⟩ := TcpLayerTopHandshakeOpen.ts_offset_spec key row.incarnation.ends
    refine ⟨{ row with incarnation.send_cold := { row.send_cold with ts_offset := off } },
      by simp only [↓reduceIte, computed, bind_ok], ?_⟩
    exact
      { rest := ⟨off, rfl⟩
        seated := fun _ => value
        kept := fun h => nomatch h }

theorem Stamped.state {key : Std.Array U8 32#usize} {row row' : conn.Conn B E} {cond : Bool}
    (st : Stamped key row row' cond) : row'.state = row.state := by
  obtain ⟨_, rfl⟩ := st.rest; rfl

theorem Stamped.ends {key : Std.Array U8 32#usize} {row row' : conn.Conn B E} {cond : Bool}
    (st : Stamped key row row' cond) : row'.ends = row.ends := by
  obtain ⟨_, rfl⟩ := st.rest; rfl

/-- A row that took the offset of its ends has its `TsOffsetSync`. -/
theorem Stamped.tsOffsetSync_of_seated {key : Std.Array U8 32#usize} {row row' : conn.Conn B E}
    {cond : Bool} (st : Stamped key row row' cond) (seated : cond = true) :
    TsOffsetSync key row' := by
  intro _ _
  have value := st.seated seated
  simp only
  rw [st.ends]
  exact value

end TcpLayerTsStamped
