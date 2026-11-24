import TcpLayerTopHandshakeConnSpecs

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: host-step `*_spec` lemmas

Exact `*_spec` lemmas, each the only place its function's body is unfolded,
for the host functions a segment for a `SynSent` row runs through:

* `has_spec`: `arrive.has`.
* `tick_row_for_take_synSent_quiet_spec`: `Tcp.tick_row_for_take` on a
  `SynSent` slot whose timers are not due: only the row's clock moves.
* `row_would_owe_reset_synSent_spec`: `Tcp.row_would_owe_reset` on a
  `SynSent` slot (RFC 9293 section 3.10.7.3, the unacceptable-ACK reset).
* `syn_unsent_synSent_spec`: `user.Conn.syn_unsent` in `SynSent`.
* `arrive_row_with_synSent_spec`: `arrive_row_with` on a `SynSent` row whose
  clock is already `now` and whose timers are not due: the ISS is seated
  first when the segment is a bare SYN and the row's ISS is still due, then
  `arrive.Conn.arrive_syn_sent` runs.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentTake

private theorem ok_inj' {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  cases h; rfl

theorem has_spec (flags bit : U8) :
    arrive.has flags bit = ok ((flags &&& bit) != 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]

/-! ## `Tcp.tick_row_for_take` on a quiet `SynSent` slot -/

theorem tick_row_for_take_synSent_quiet_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (i : Usize) (row : conn.Conn Bf Rn) (now : U64)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (hst : row.state = .SynSent)
    (hwake : seq.reached row.timers.wake now = ok false)
    (htwf : row.reopen.tw_at_far = false)
    (hrep : row.reports.pending = true → s.reports_owed = true)
    (hadv : row.retrans.negative_advice_owed = true → s.advice_owed = true) :
    ∃ (nw : U64) (rows2 : Rw),
      nw.val = max row.now.val now.val ∧
      Tcp.tick_row_for_take mem s i now = ok (false, { s with rows := rows2 }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows2 =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows2 j =
        if j = i then ok (some { row with now := nw })
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s.rows i
  rw [hrow] at ho
  obtain rfl := ok_inj' ho
  let nw : U64 := if now > row.now then now else row.now
  have hnw_eq : (if now > row.now then ok now else ok row.now : Result U64) = ok nw := by
    dsimp only [nw]; split <;> rfl
  have hnw : nw.val = max row.now.val now.val := by
    dsimp only [nw]
    split
    · rename_i h; have : row.now.val < now.val := h; omega
    · rename_i h; have : ¬ row.now.val < now.val := h; omega
  obtain ⟨hcnt, hget⟩ := laws.rows.2.1 s.rows i row back hmut { row with now := nw }
  refine ⟨nw, back (some { row with now := nw }), hnw, ?_, hcnt, hget⟩
  unfold Tcp.tick_row_for_take
  rw [hmut, bind_ok]
  simp only [hnw_eq, bind_ok, hwake, htwf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hst]
  cases hp : row.reports.pending <;> cases ha : row.retrans.negative_advice_owed <;>
    simp only [↓reduceIte, bind_ok, Bool.false_eq_true]
  · rw [hadv ha]
  · rw [hrep hp]
  · rw [hrep hp, hadv ha]

/-! ## `Tcp.row_would_owe_reset` on a `SynSent` slot -/

theorem row_would_owe_reset_synSent_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (i : Usize) (row : conn.Conn Bf Rn) (seg : arrive.Seg)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (hst : row.state = .SynSent)
    (huna : row.send.una.val < 2 ^ 62) :
    ∃ ack : U64, seq.lift_seq row.send.una seg.ack = ok ack ∧
      Tcp.row_would_owe_reset mem s i seg =
        ok (if ((seg.flags &&& arrive.RST) != 0#u8) = true then false
            else if ((seg.flags &&& arrive.ACK) != 0#u8) = true then
              ((ack <= row.send.iss) || (ack > row.send.max))
            else false) := by
  obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec row.send.una seg.ack huna)
  refine ⟨ack, hack, ?_⟩
  unfold Tcp.row_would_owe_reset
  rw [hrow, bind_ok]
  dsimp only
  rw [has_spec, bind_ok]
  by_cases hr : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr, hst]
    dsimp only
    rw [has_spec, bind_ok]
    by_cases ha : ((seg.flags &&& arrive.ACK) != 0#u8) = true
    · rw [if_pos ha, if_pos ha, hack, bind_ok]
    · rw [if_neg ha, if_neg ha]

/-! ## `user.Conn.syn_unsent` in `SynSent` -/

theorem syn_unsent_synSent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (hst : c.state = .SynSent) :
    user.Conn.syn_unsent bR bM eR eM c =
      ok (match c.isn with | .Due => true | .Seated => false) := by
  unfold user.Conn.syn_unsent
  cases hi : c.isn with
  | Due => simp only [bind_ok, ↓reduceIte, hst]
  | Seated => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

/-! ## `arrive_row_with` on a quiet `SynSent` row -/

/-- The segment a `SynSent` row with a still-due ISS seats its ISS for: a bare
`<SYN>` (no `ACK`, no `RST`). Written as `arrive_row_with` tests it. -/
def seatsIss {B E : Type} (row : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  (((match row.isn with | .Due => true | .Seated => false) &&
      (¬ ((seg.flags &&& arrive.ACK) != 0#u8))) &&
      (¬ ((seg.flags &&& arrive.RST) != 0#u8))) &&
    ((seg.flags &&& arrive.SYN) != 0#u8)

theorem seatsIss_iff {B E : Type} (row : conn.Conn B E) (seg : arrive.Seg) :
    seatsIss row seg = true ↔
      row.isn = .Due ∧ (seg.flags &&& arrive.ACK) = 0#u8 ∧
        (seg.flags &&& arrive.RST) = 0#u8 ∧ (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
  unfold seatsIss
  cases row.isn <;> simp [bne_iff_ne]

theorem arrive_row_with_synSent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (hnow : row.now = now)
    (hwake : seq.reached row.timers.wake now = ok false)
    (hst : row.state = .SynSent) :
    arrive_row_with bR bM eR eM row key decoded seg bytes net sp dp ce now =
      (do
        let row2 ← if seatsIss row seg then seat_syn_iss bR bM eR eM row key now else ok row
        arrive.Conn.arrive_syn_sent bR bM eR eM row2 decoded.options.mss
          decoded.options.window_scale decoded.options.sack_permitted seg bytes
          row2.agreed.receive_shift) := by
  subst hnow
  unfold arrive_row_with seatsIss
  have hng : ¬ (row.now > row.now) := fun h => Nat.lt_irrefl _ h
  have hid : ({ row with now := row.now } : conn.Conn B E) = row := rfl
  simp only [hng, ↓reduceIte, bind_ok, hwake, Bool.false_eq_true, hid, hst]
  rw [syn_unsent_synSent_spec bR bM eR eM row hst, bind_ok, has_spec, bind_ok, has_spec, bind_ok,
    has_spec, bind_ok]

end TcpLayerTopHandshakeSynSentTake
