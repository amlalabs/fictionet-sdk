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
  first when the segment is a bare SYN and the row's SYN is still unsent,
  then `arrive.Conn.arrive_syn_sent` runs.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentTake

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
  obtain rfl := TcpLayerArrive.ok_inj ho
  let nw : U64 := if now > row.now then now else row.now
  have hnw_eq : (if now > row.now then ok now else ok row.now : Result U64) = ok nw := by
    dsimp only [nw]; split <;> rfl
  have hnw : nw.val = max row.now.val now.val := by
    dsimp only [nw]
    split
    · rename_i h; have : row.now.val < now.val := h; omega
    · rename_i h; have : ¬ row.now.val < now.val := h; omega
  have hb : (if row.reports.pending = true then ok true else ok s.reports_owed : Result Bool) =
      ok s.reports_owed := by
    cases hp : row.reports.pending with
    | false => simp
    | true => simp [hrep hp]
  obtain ⟨hcnt, hget⟩ := laws.rows.2.1 s.rows i row back hmut { row with now := nw }
  refine ⟨nw, back (some { row with now := nw }), hnw, ?_, hcnt, hget⟩
  unfold Tcp.tick_row_for_take
  rw [hmut, bind_ok]
  simp only [uncurry_apply_pair, hnw_eq, bind_ok]
  rw [hwake, bind_ok]
  simp only [htwf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
  rw [hst]
  simp only [bind_ok, uncurry_apply_pair]
  rw [hb, bind_ok]
  cases ha : row.retrans.negative_advice_owed with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | true =>
    simp only [↓reduceIte]
    rw [hadv ha]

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
  · simp only [hr, ↓reduceIte]
  · simp only [hr, ↓reduceIte, hst, Bool.false_eq_true]
    rw [has_spec, bind_ok]
    by_cases ha : ((seg.flags &&& arrive.ACK) != 0#u8) = true
    · simp only [ha, ↓reduceIte, hack, bind_ok]
    · simp only [ha, ↓reduceIte, Bool.false_eq_true]

/-! ## `user.Conn.syn_unsent` in `SynSent` -/

theorem syn_unsent_synSent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (hst : c.state = .SynSent) :
    user.Conn.syn_unsent bR bM eR eM c =
      ok (match c.isn with
        | .Due => decide (c.send.max = c.send.iss)
        | .Seated => false) := by
  unfold user.Conn.syn_unsent
  cases hi : c.isn with
  | Due => simp only [bind_ok, ↓reduceIte, hst]
  | Seated => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

/-! ## `arrive_row_with` on a quiet `SynSent` row -/

/-- The segment a `SynSent` row whose SYN is still unsent seats its ISS for:
a bare `<SYN>` (no `ACK`, no `RST`). Written as `arrive_row_with` tests it. -/
def seatsIss {B E : Type} (row : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  (((match row.isn with
      | .Due => decide (row.send.max = row.send.iss)
      | .Seated => false) &&
      (¬ ((seg.flags &&& arrive.ACK) != 0#u8))) &&
      (¬ ((seg.flags &&& arrive.RST) != 0#u8))) &&
    ((seg.flags &&& arrive.SYN) != 0#u8)

theorem seatsIss_iff {B E : Type} (row : conn.Conn B E) (seg : arrive.Seg) :
    seatsIss row seg = true ↔
      row.isn = .Due ∧ row.send.max = row.send.iss ∧
        ((seg.flags &&& arrive.ACK) != 0#u8) = false ∧
        ((seg.flags &&& arrive.RST) != 0#u8) = false ∧
        ((seg.flags &&& arrive.SYN) != 0#u8) = true := by
  unfold seatsIss
  cases row.isn <;>
    cases ((seg.flags &&& arrive.ACK) != 0#u8) <;>
    cases ((seg.flags &&& arrive.RST) != 0#u8) <;>
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;>
    simp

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
  cases row
  dsimp only at hnow hwake hst
  subst hnow hst
  unfold arrive_row_with
  have hng : ∀ x : U64, ¬ (x > x) := fun x h => Nat.lt_irrefl _ h
  simp only [hng, ↓reduceIte, bind_ok]
  rw [hwake, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  rw [syn_unsent_synSent_spec bR bM eR eM _ rfl, bind_ok, has_spec, bind_ok, has_spec, bind_ok,
    has_spec, bind_ok]
  rfl

/-! ## `arrive.Conn.arrive_syn_sent`: the branches that keep the row (RFC 9293 section 3.10.7.3) -/

/-- First check, unacceptable `ACK` (`SEG.ACK =< ISS` or `SEG.ACK > SND.NXT`): a reset
`<SEQ=SEG.ACK><CTL=RST>` unless the segment is itself a reset; the row only owes a pull. -/
theorem arrive_syn_sent_badAck_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hbad : ((ack <= c.send.iss) || (ack > c.send.max)) = true) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok ((if ((seg.flags &&& arrive.RST) != 0#u8) = true then arrive.Reply.None
           else arrive.Reply.Reset seg.ack), { c with owes := true }) := by
  unfold arrive.Conn.arrive_syn_sent
  rw [has_spec, bind_ok]
  simp only [hackf, ↓reduceIte]
  rw [hlift, bind_ok]
  simp only [hbad, ↓reduceIte]
  unfold arrive.reset_for
  rw [has_spec, bind_ok]
  by_cases hr : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · simp only [hr, ↓reduceIte, bind_ok]
  · simp only [hr, ↓reduceIte, Bool.false_eq_true, bind_ok]
    rw [has_spec, bind_ok]
    simp only [hackf, ↓reduceIte, bind_ok]

/-- Second check with an acceptable `ACK`: a `RST` closes the connection (`reset`). -/
theorem arrive_syn_sent_rstAck_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hgood : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (hacc : ((c.send.una < ack) && (ack <= c.send.max)) = true) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      (do
        let c' ← arrive.Conn.reset bR bM eR eM { c with owes := true }
        ok (arrive.Reply.None, c')) := by
  unfold arrive.Conn.arrive_syn_sent
  rw [has_spec, bind_ok]
  simp only [hackf, ↓reduceIte]
  rw [hlift, bind_ok]
  simp only [hgood, Bool.false_eq_true, ↓reduceIte]
  rw [has_spec, bind_ok]
  simp only [hrst, hacc, ↓reduceIte]

/-- Second check: a `RST` without an acceptable `ACK` is dropped; the row only owes a pull. -/
theorem arrive_syn_sent_rstDrop_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (hnot : ((seg.flags &&& arrive.ACK) != 0#u8) = false ∨
      (((ack <= c.send.iss) || (ack > c.send.max)) = false ∧
        ((c.send.una < ack) && (ack <= c.send.max)) = false)) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (arrive.Reply.None, { c with owes := true }) := by
  unfold arrive.Conn.arrive_syn_sent
  rw [has_spec, bind_ok]
  rcases hnot with hna | ⟨hgood, hnacc⟩
  · simp only [hna, Bool.false_eq_true, ↓reduceIte]
    rw [has_spec, bind_ok]
    simp only [hrst, ↓reduceIte]
  · by_cases hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true
    · simp only [hackf, ↓reduceIte]
      rw [hlift, bind_ok]
      simp only [hgood, Bool.false_eq_true, ↓reduceIte]
      rw [has_spec, bind_ok]
      simp only [hrst, hnacc, Bool.false_eq_true, ↓reduceIte]
    · simp only [hackf, Bool.false_eq_true, ↓reduceIte]
      rw [has_spec, bind_ok]
      simp only [hrst, ↓reduceIte]

/-- Fourth/fifth check: neither `SYN` nor `RST` (and no unacceptable `ACK`): dropped; the
row only owes a pull. -/
theorem arrive_syn_sent_noSyn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hnrst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hnsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hgood : ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      ((ack <= c.send.iss) || (ack > c.send.max)) = false) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (arrive.Reply.None, { c with owes := true }) := by
  unfold arrive.Conn.arrive_syn_sent
  rw [has_spec, bind_ok]
  by_cases hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true
  · simp only [hackf, ↓reduceIte]
    rw [hlift, bind_ok]
    simp only [hgood hackf, Bool.false_eq_true, ↓reduceIte]
    rw [has_spec, bind_ok]
    simp only [hnrst, Bool.false_eq_true, ↓reduceIte]
    rw [has_spec, bind_ok]
    simp only [hnsyn, Bool.false_eq_true, ↓reduceIte]
  · simp only [hackf, Bool.false_eq_true, ↓reduceIte]
    rw [has_spec, bind_ok]
    simp only [hnrst, Bool.false_eq_true, ↓reduceIte]
    rw [has_spec, bind_ok]
    simp only [hnsyn, Bool.false_eq_true, ↓reduceIte]

end TcpLayerTopHandshakeSynSentTake
