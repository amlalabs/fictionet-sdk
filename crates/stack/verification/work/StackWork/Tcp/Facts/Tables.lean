import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitEmpty
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A row's tables within their places, read off the invariant

For a row in a slot, under `TcpTopInvPlus`: its SACK scoreboard and its early
runs hold at most their tables' places (`RunsInv.len_le`), its flight at most
its arena's places (`FlightCapWf`), its send buffer at most its storage's
octets (`RingWf`; a row that is let go holds none, `letGo_empty`), and, with a four-tuple, SND.NXT lies at most two past
SND.UNA and the send buffer's octets (`send_max_le_buf`, `iss_le_una`: the
SYN's and the FIN's places). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

/-- The places of a flight table: its arena's length, none without an arena. -/
noncomputable def flightPlaces {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} (lw : PoolProofs.Lawful eR eM)
    (f : flight.Flight E) : Nat :=
  match f.arena with
  | none => 0
  | some a => (lw.view a).length

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}

theorem row_tables {l : _} {h : _} (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    row.sacked.len.val ≤ ((runsLaw laws).view row.sacked.rows).length ∧
    row.early.len.val ≤ ((runsLaw laws).view row.early.rows).length ∧
    row.flight.len.val ≤ flightPlaces (runsLaw laws) row.flight ∧
    row.send_buffer.len.val ≤ ((bufLaw laws).view row.send_buffer.storage).length ∧
    (HasFourTuple row.incarnation.state →
      row.incarnation.send.next.val - row.incarnation.send.una.val ≤
        row.send_buffer.len.val + 2) := by
  obtain ⟨cs, reads, plus, notBefore, -⟩ := inv.witness
  have rows := plus.1
  have wf := rows.slot_wf i row slot
  refine ⟨wf.sack_board.len_le, wf.early_runs.len_le, ?_, ?_, ?_⟩
  · have cap := wf.flight.bounds.cap.cap_ok
    unfold flightPlaces
    cases ha : row.flight.arena with
    | none =>
      simp only [ha] at cap ⊢
      omega
    | some a =>
      simp only [ha] at cap ⊢
      rcases cap with ⟨-, -, h0⟩ | ⟨hc, hz, hp⟩
      · omega
      · by_cases h0 : row.flight.capacity.val = 0
        · have := (hz h0).2
          omega
        · have := (hp (by omega)).2
          omega
  · by_cases gone : LetGo row
    · rw [TcpLayerTopCloseArriveCommon.letGo_empty reads rows notBefore slot gone]
      exact Nat.zero_le _
    · exact (wf.send_wf gone).stored ▸ wf.send_ring.2.1
  · intro hft
    have hb := (rows.rows i row slot).send_max_le_buf hft
    have hiss := (wf.connected hft).iss_le_una
    have hnext := (wf.connected hft).next_le_max
    simp only [fictionet_layer_tcp.conn.Conn.send] at hiss hnext
    simp only [fictionet_layer_tcp.conn.Conn.send, textStart, Nat.max_def] at hb
    repeat' split at hb
    all_goals omega

end StackWork.Tcp
