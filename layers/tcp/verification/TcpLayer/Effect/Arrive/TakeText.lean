import FictionetLayerTcp.Groups.arrive_Conn_write_uncovered_loop
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64
import FictionetLayerTcp.Groups.arrive_Conn_hold_early
import FictionetLayerTcp.Groups.arrive_Conn_take_text

/-! # `Conn::take_text`, the one place proofs read it

`take_text` takes a segment's text, which starts at the 64-bit number
`position`, into the receive buffer. Three things can happen
(`TakeTextRun`):

- the text starts past RCV.NXT: it is held early (`hold_early`);
- all of it was taken before: the row only owes an ACK;
- some of it is new: `TakeTextFit` says which octets fit, `TakeTextReceived`
  how they go into the buffer, and `text_taken` follows.

`take_text_effect` is the only proof that unfolds
`fictionet_layer_tcp.arrive.Conn.take_text`. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type _}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The octets of `bytes` from `start`, `count` of them. -/
def textFrom (bytes : Slice U8) (start count : Usize) : Result (Slice U8) := do
  let stop ← start + count
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
    { start := start, «end» := stop }

/-- The segment has text at RCV.NXT: after the `skip` octets taken before,
`offered` are new, the first of them at `start` in the segment's octets, and
`count` of them fit the receive window and the buffer's room. -/
structure TakeTextFit (row : conn.Conn B E) (seg : arrive.Seg) (position : U64)
    (skip offered count start : Usize) : Prop where
  notPast : ¬ position > row.incarnation.recv.next
  skipped : ∃ gap : U64, gap.val = row.incarnation.recv.next.val - position.val ∧
    skip = UScalar.cast .Usize gap
  someNew : ¬ skip ≥ seg.text
  offered_val : offered.val = seg.text.val - skip.val
  count_val : ∃ window room : U64,
    conn.Conn.receive_window iR iM eR eM row = ok window ∧
    conn.Conn.room iR iM eR eM row = ok room ∧
    count.val = min (min offered.val window.val) room.val
  start_val : start.val = seg.at.val + skip.val

/-- The octets go into the buffer: the row after it and how many were taken.
With no text held early they are written at RCV.NXT. With text held early they
stop at a held FIN and are written around the held runs; the runs they reach
are then joined, unless the segment's own FIN comes right after them. -/
inductive TakeTextReceived (row : conn.Conn B E) (flags : U8) (bytes : Slice U8)
    (offered count start : Usize) : conn.Conn B E → Usize → Prop
  | plain {taken : Usize} {data : Slice U8} {buffer : ring.Ring B} {next : U64}
      (noneHeld : row.early.len = 0#usize)
      (text : textFrom bytes start count = ok data)
      (write : ring.Ring.write iR iM row.recv_buffer data = ok (taken, buffer))
      (next_val : next.val = row.incarnation.recv.next.val + taken.val) :
      TakeTextReceived row flags bytes offered count start
        { row with incarnation.recv.next := next, recv_buffer := buffer } taken
  | around {capped : Usize} {finRoom : U64} {data : Slice U8} {written joined : conn.Conn B E}
      {buffer : ring.Ring B} {next : U64}
      (someHeld : row.early.len ≠ 0#usize)
      (finRun : arrive.Conn.fin_room iR iM eR eM row = ok finRoom)
      (capped_val : capped.val = min count.val finRoom.val)
      (text : textFrom bytes start capped = ok data)
      (write : arrive.Conn.write_uncovered iR iM eR eM row row.incarnation.recv.next data =
        ok written)
      (extend : ring.Ring.extend iR iM written.recv_buffer capped = ok buffer)
      (next_val : next.val = written.incarnation.recv.next.val + capped.val)
      (join : (if ((flags &&& arrive.FIN) != 0#u8 && decide (capped = offered)) &&
            decide (next < written.incarnation.recv.edge) then
          ok { written with incarnation.recv.next := next, recv_buffer := buffer }
        else arrive.Conn.join_early_held iR iM eR eM
          { written with incarnation.recv.next := next, recv_buffer := buffer }) = ok joined) :
      TakeTextReceived row flags bytes offered count start joined capped

/-- A call of `take_text` on `row`: whether all of the text was taken, and the
row it leaves. -/
inductive TakeTextRun (row : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (position : U64) : Bool → conn.Conn B E → Prop
  | early {out : conn.Conn B E}
      (past : position > row.incarnation.recv.next)
      (hold : arrive.Conn.hold_early iR iM eR eM row seg.at seg.text bytes position = ok out) :
      TakeTextRun row seg bytes position false out
  | old {gap : U64}
      (notPast : ¬ position > row.incarnation.recv.next)
      (gap_val : gap.val = row.incarnation.recv.next.val - position.val)
      (noneNew : UScalar.cast .Usize gap ≥ seg.text) :
      TakeTextRun row seg bytes position (decide (UScalar.cast .Usize gap = seg.text))
        { row with incarnation.ack_owed := true }
  | new {skip offered count start taken : Usize} {received out : conn.Conn B E}
      (fit : TakeTextFit iR iM eR eM row seg position skip offered count start)
      (receive : TakeTextReceived iR iM eR eM row seg.flags bytes offered count start received taken)
      (acked : arrive.Conn.text_taken iR iM eR eM { received with changed := true } = ok out) :
      TakeTextRun row seg bytes position (decide (taken = offered)) out

private theorem cast_min (a : Usize) (b : U64) :
    (UScalar.cast .Usize (lesser (UScalar.cast .U64 a) b)).val = min a.val b.val := by
  have wide : (UScalar.cast .U64 a).val = a.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.hBounds (by
      cases System.Platform.numBits_eq with
      | inl h => simp [UScalarTy.numBits, h]
      | inr h => simp [UScalarTy.numBits, h]))
  rw [UScalar.cast_val_eq, lesser_val, wide]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) a.hBounds)

private theorem cast_min3 (a : Usize) (b c : U64) :
    (UScalar.cast .Usize (lesser (lesser (UScalar.cast .U64 a) b) c)).val =
      min (min a.val b.val) c.val := by
  have := cast_min a (lesser b c)
  rw [lesser_val] at this
  rw [Nat.min_assoc, ← this]
  congr 2
  apply UScalar.eq_of_val_eq
  simp only [lesser_val, Nat.min_assoc]

private theorem wide_val (a : Usize) : (UScalar.cast .U64 a).val = a.val := by
  have := cast_min a (UScalar.cast .U64 a)
  rw [UScalar.cast_val_eq] at this ⊢
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.hBounds (by
    cases System.Platform.numBits_eq with
    | inl h => simp [UScalarTy.numBits, h]
    | inr h => simp [UScalarTy.numBits, h]))

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem sub_iff {ty : UScalarTy} {x y z : UScalar ty} (le : y.val ≤ x.val) :
    x - y = ok z ↔ z.val = x.val - y.val := by
  obtain ⟨d, run, val⟩ := ok_of_spec (UScalar.sub_spec le)
  constructor
  · intro h; obtain rfl := Library.ok_inj (run.symm.trans h); omega
  · intro h; rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by omega))

private theorem add_val {ty : UScalarTy} {x y z : UScalar ty} (run : x + y = ok z) :
    z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [run] at this
  exact this.2.1

private theorem add_run {ty : UScalarTy} {x y z : UScalar ty} (val : z.val = x.val + y.val) :
    x + y = ok z := by
  have fits : x.val + y.val ≤ UScalar.max ty := by
    rw [← val, UScalar.max]
    exact Nat.le_sub_one_of_lt z.hBounds
  obtain ⟨s, run, sval⟩ := ok_of_spec (UScalar.add_spec (x := x) (y := y) fits)
  rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by omega))

variable {iR iM eR eM} in
private theorem TakeTextFit.runs {row : conn.Conn B E} {seg : arrive.Seg} {position : U64}
    {skip offered count start : Usize}
    (fit : TakeTextFit iR iM eR eM row seg position skip offered count start) :
    ∃ gap window room : U64, row.incarnation.recv.next - position = ok gap ∧
      skip = UScalar.cast .Usize gap ∧ conn.Conn.receive_window iR iM eR eM row = ok window ∧
      conn.Conn.room iR iM eR eM row = ok room ∧ seg.text - skip = ok offered ∧
      count = UScalar.cast .Usize (lesser (lesser (UScalar.cast .U64 offered) window) room) ∧
      seg.at + skip = ok start := by
  obtain ⟨notPast, ⟨gap, gapVal, rfl⟩, someNew, offeredVal,
    ⟨window, room, windowRun, roomRun, countVal⟩, startVal⟩ := fit
  exact ⟨gap, window, room, (sub_iff (Nat.le_of_not_lt notPast)).mpr gapVal, rfl, windowRun,
    roomRun, (sub_iff (Nat.le_of_lt (Nat.lt_of_not_le someNew))).mpr offeredVal,
    UScalar.eq_of_val_eq (countVal.trans (cast_min3 _ _ _).symm), add_run startVal⟩

/-- `take_text` ends exactly as `TakeTextRun` says. -/
theorem take_text_effect (row : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (position : U64) (whole : Bool) (out : conn.Conn B E) :
    arrive.Conn.take_text iR iM eR eM row seg bytes position = ok (whole, out) ↔
      TakeTextRun iR iM eR eM row seg bytes position whole out := by
  unfold arrive.Conn.take_text
  constructor
  · intro run
    split at run
    · rename_i past
      obtain ⟨_, hold, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .early past hold
    rename_i notPast
    have le : position.val ≤ row.incarnation.recv.next.val := Nat.le_of_not_lt notPast
    obtain ⟨gap, gapRun, run⟩ := Library.bind_ok_inv run
    have gapVal := (sub_iff le).mp gapRun
    simp only [lift, bind_ok, min64_eq, TcpLayerHas.has_eq] at run
    split at run
    · rename_i noneNew
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .old notPast gapVal noneNew
    rename_i someNew
    obtain ⟨window, windowRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨offered, offeredRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨room, roomRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨start, startRun, run⟩ := Library.bind_ok_inv run
    have offeredVal := (sub_iff (Nat.le_of_lt (Nat.lt_of_not_le someNew))).mp offeredRun
    have fit : TakeTextFit iR iM eR eM row seg position (UScalar.cast .Usize gap) offered
        (UScalar.cast .Usize (lesser (lesser (UScalar.cast .U64 offered) window) room)) start :=
      ⟨notPast, ⟨gap, gapVal, rfl⟩, someNew, offeredVal,
        ⟨window, room, windowRun, roomRun, cast_min3 _ _ _⟩, add_val startRun⟩
    obtain ⟨⟨first, taken⟩, receive, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, acked, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    split at receive
    · rename_i noneHeld
      obtain ⟨stop, stopRun, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨data, slice, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨⟨n, buffer⟩, write, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨next, nextRun, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj receive
      exact .new fit (.plain noneHeld (by rw [textFrom, stopRun, bind_ok]; exact slice) write
        (by rw [add_val nextRun, wide_val])) acked
    · rename_i someHeld
      obtain ⟨finRoom, finRun, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨stop, stopRun, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨data, slice, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨written, write, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨buffer, extend, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨next, nextRun, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨joined, join, receive⟩ := Library.bind_ok_inv receive
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj receive
      exact .new fit (.around someHeld finRun (cast_min _ _)
        (by rw [textFrom, stopRun, bind_ok]; exact slice) write extend
        (by rw [add_val nextRun, wide_val]) join) acked
  · intro run
    cases run with
    | early past hold => simp only [past, ↓reduceIte, hold, bind_ok]
    | @old gap notPast gapVal noneNew =>
      simp only [notPast, ↓reduceIte, (sub_iff (Nat.le_of_not_lt notPast)).mpr gapVal, bind_ok,
        lift, noneNew]
    | @new _ offered _ start _ _ _ fit receive acked =>
      obtain ⟨gap, window, room, gapRun, rfl, windowRun, roomRun, offeredRun, rfl, startRun⟩ :=
        fit.runs
      simp only [fit.notPast, ↓reduceIte, gapRun, bind_ok, lift, fit.someNew, windowRun, offeredRun,
        min64_eq, roomRun, startRun]
      cases receive with
      | @plain _ data buffer next noneHeld text write nextVal =>
        obtain ⟨stop, stopRun, slice⟩ := Library.bind_ok_inv text
        have nextRun := add_run (x := row.incarnation.recv.next) (z := next)
          (nextVal.trans (congrArg (_ + ·) (wide_val _).symm))
        simp only [noneHeld, ↓reduceIte, stopRun, bind_ok, slice, write, uncurry_apply_pair, nextRun,
          acked]
      | @around _ finRoom data written joined buffer next someHeld finRun cappedVal text write extend
          nextVal join =>
        obtain rfl := UScalar.eq_of_val_eq (cappedVal.trans (cast_min _ _).symm)
        obtain ⟨stop, stopRun, slice⟩ := Library.bind_ok_inv text
        have nextRun := add_run (x := written.incarnation.recv.next)
          (y := UScalar.cast .U64 (UScalar.cast .Usize (lesser (UScalar.cast .U64 (UScalar.cast .Usize
            (lesser (lesser (UScalar.cast .U64 offered) window) room))) finRoom)))
          (z := next) (by rw [wide_val]; exact nextVal)
        simp only [someHeld, ↓reduceIte, finRun, bind_ok, stopRun, slice, write, extend,
          uncurry_apply_pair, nextRun, TcpLayerHas.has_eq, join, acked]

/-- Text past RCV.NXT is held early. -/
theorem take_text_past {row : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {position : U64}
    (past : position > row.incarnation.recv.next) :
    arrive.Conn.take_text iR iM eR eM row seg bytes position = (do
      let out ← arrive.Conn.hold_early iR iM eR eM row seg.at seg.text bytes position
      ok (false, out)) := by
  unfold arrive.Conn.take_text
  simp only [past, ↓reduceIte]

/-- Text taken before only owes an ACK. -/
theorem take_text_old {row : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {position gap : U64} (notPast : ¬ position > row.incarnation.recv.next)
    (gap_val : gap.val = row.incarnation.recv.next.val - position.val)
    (noneNew : UScalar.cast .Usize gap ≥ seg.text) :
    arrive.Conn.take_text iR iM eR eM row seg bytes position =
      ok (decide (UScalar.cast .Usize gap = seg.text), { row with incarnation.ack_owed := true }) :=
  (take_text_effect iR iM eR eM row seg bytes position _ _).mpr (.old notPast gap_val noneNew)

/-- New text next to text held early, without the segment's own FIN right
after it: the held runs it reaches are joined and the text is counted, and
`take_text` fails exactly when one of these two does. -/
theorem take_text_joins {row written : conn.Conn B E} {seg : arrive.Seg} {bytes data : Slice U8}
    {position finRoom next : U64} {skip offered count start capped : Usize} {buffer : ring.Ring B}
    (fit : TakeTextFit iR iM eR eM row seg position skip offered count start)
    (someHeld : row.early.len ≠ 0#usize)
    (finRun : arrive.Conn.fin_room iR iM eR eM row = ok finRoom)
    (capped_val : capped.val = min count.val finRoom.val)
    (text : textFrom bytes start capped = ok data)
    (write : arrive.Conn.write_uncovered iR iM eR eM row row.incarnation.recv.next data = ok written)
    (extend : ring.Ring.extend iR iM written.recv_buffer capped = ok buffer)
    (next_val : next.val = written.incarnation.recv.next.val + capped.val)
    (notHere : ¬ (((seg.flags &&& arrive.FIN) != 0#u8 && decide (capped = offered)) &&
      decide (next < written.incarnation.recv.edge)) = true) :
    arrive.Conn.take_text iR iM eR eM row seg bytes position = (do
      let joined ← arrive.Conn.join_early_held iR iM eR eM
        { written with incarnation.recv.next := next, recv_buffer := buffer }
      let out ← arrive.Conn.text_taken iR iM eR eM { joined with changed := true }
      ok (decide (capped = offered), out)) := by
  obtain ⟨gap, window, room, gapRun, rfl, windowRun, roomRun, offeredRun, rfl, startRun⟩ := fit.runs
  obtain rfl := UScalar.eq_of_val_eq (capped_val.trans (cast_min _ _).symm)
  obtain ⟨stop, stopRun, slice⟩ := Library.bind_ok_inv text
  have nextRun := add_run (x := written.incarnation.recv.next)
    (y := UScalar.cast .U64 (UScalar.cast .Usize (lesser (UScalar.cast .U64 (UScalar.cast .Usize
      (lesser (lesser (UScalar.cast .U64 offered) window) room))) finRoom)))
    (z := next) (by rw [wide_val]; exact next_val)
  unfold arrive.Conn.take_text
  simp only [fit.notPast, ↓reduceIte, gapRun, bind_ok, lift, fit.someNew, windowRun, offeredRun,
    min64_eq, roomRun, startRun, someHeld, finRun, stopRun, slice, write, extend, nextRun,
    TcpLayerHas.has_eq, notHere, Bool.false_eq_true, Std.bind_assoc, uncurry_apply_pair]

/-- `textFrom` answers exactly the octets it names, when they are there. -/
theorem textFrom_run {bytes : Slice U8} {start count : Usize}
    (there : start.val + count.val ≤ bytes.length) :
    ∃ data, textFrom bytes start count = ok data ∧
      data.val = bytes.val.slice start.val (start.val + count.val) ∧ data.length = count.val := by
  have top : bytes.length ≤ UScalar.max .Usize := by
    rw [UScalar.max, ← Slice.len_val]
    exact Nat.le_sub_one_of_lt bytes.len.hBounds
  obtain ⟨stop, stopRun, stopVal⟩ := ok_of_spec
    (UScalar.add_spec (x := start) (y := count) (Nat.le_trans there top))
  obtain ⟨data, slice, contents, size⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := start, «end» := stop }
      bytes (by change start.val ≤ stop.val; omega) (by change stop.val ≤ bytes.length; omega))
  dsimp only at contents size
  exact ⟨data, by rw [textFrom, stopRun, bind_ok]; exact slice, by rw [contents, stopVal],
    by rw [size, stopVal, Nat.add_sub_cancel_left]⟩

/-- What an answer of `textFrom` says. -/
theorem textFrom_inv {bytes data : Slice U8} {start count : Usize}
    (run : textFrom bytes start count = ok data) :
    start.val + count.val ≤ bytes.length ∧
      data.val = bytes.val.slice start.val (start.val + count.val) ∧ data.length = count.val := by
  obtain ⟨stop, stopRun, slice⟩ := Library.bind_ok_inv run
  have stopVal := add_val stopRun
  have there : start.val + count.val ≤ bytes.length := by
    simp only [core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index] at slice
    split at slice
    · rename_i inside
      have : stop.val ≤ bytes.length := by have := inside.2; scalar_tac
      omega
    · simp at slice
  obtain ⟨_, again, contents, size⟩ := textFrom_run there
  obtain rfl := Library.ok_inj (again.symm.trans run)
  exact ⟨there, contents, size⟩

variable {iR iM eR eM}

/-- Any relation between two rows that is transitive, holds over the fields
`take_text` sets itself, and holds over each call it makes, holds over
`take_text`. -/
theorem take_text_keeps {K : conn.Conn B E → conn.Conn B E → Prop}
    (trans : ∀ {x y z}, K x y → K y z → K x z)
    (sets : ∀ (x : conn.Conn B E) (next : U64) (buffer : ring.Ring B) (owed changed : Bool),
      K x { x with
        incarnation.recv.next := next, incarnation.ack_owed := owed
        recv_buffer := buffer, changed := changed })
    (hold : ∀ {x y at_ text bytes position},
      arrive.Conn.hold_early iR iM eR eM x at_ text bytes position = ok y → K x y)
    (write : ∀ {x y start data},
      arrive.Conn.write_uncovered iR iM eR eM x start data = ok y → K x y)
    (join : ∀ {x y}, arrive.Conn.join_early_held iR iM eR eM x = ok y → K x y)
    (taken : ∀ {x y}, arrive.Conn.text_taken iR iM eR eM x = ok y → K x y)
    {row out : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {position : U64} {whole : Bool}
    (run : arrive.Conn.take_text iR iM eR eM row seg bytes position = ok (whole, out)) :
    K row out := by
  cases (take_text_effect iR iM eR eM row seg bytes position whole out).mp run with
  | early _ held => exact hold held
  | old => exact sets row row.incarnation.recv.next row.recv_buffer true row.changed
  | @new _ _ _ _ _ received _ _ receive acked =>
    have reached : K row received := by
      cases receive with
      | @plain _ _ buffer next =>
        exact sets row next buffer row.incarnation.ack_owed row.changed
      | @around _ _ _ written _ buffer next _ _ _ _ wrote _ _ joins =>
        have placed := trans (write wrote)
          (sets written next buffer written.incarnation.ack_owed written.changed)
        split at joins
        · obtain rfl := Library.ok_inj joins
          exact placed
        · exact trans placed (join joins)
    exact trans reached (trans (sets received received.incarnation.recv.next received.recv_buffer
      received.incarnation.ack_owed true) (taken acked))

end TcpEffect
