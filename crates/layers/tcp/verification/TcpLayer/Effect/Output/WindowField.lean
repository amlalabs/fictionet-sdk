import FictionetLayerTcp.Groups.output_Conn_window_field
import Library
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Sub0

/-! # `Conn::window_field`, the one place proofs read it

`window_field` encodes the 16-bit TCP window field from `window_offered`:
unshifted and clamped to `65535` on SYN segments. Other segments start
with the shifted, clamped offer and can round up to keep an earlier
advertised edge when there is room.

`window_field_effect` states both outcomes as `WindowFieldRun`. This is the
only file that unfolds `output.Conn.window_field`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The smallest scaled field that reaches the edge last put on the wire. -/
def roundedWindowField (self : conn.Conn B E) : Result U64 := do
  let row := self.incarnation
  let shift := row.agreed.receive_shift
  let distance ← seq.sub0 row.recv.edge row.last_ack_sent
  let fields ← distance >>> shift
  let width ← fields <<< shift
  let previous ← row.last_ack_sent + width
  let kept ← seq.sub0 previous row.recv.next
  let unit ← 1#u64 <<< shift
  let extra ← unit - 1#u64
  core.num.U64.saturating_add kept extra >>> shift

/-- The round-up candidate, read in octets relative to the next acknowledgment. -/
def roundedWindowVal (edge lastAck next shift : Nat) : Nat :=
  let scale := 2 ^ shift
  let previous := lastAck + (edge - lastAck) / scale * scale
  min U64.max (previous - next + (scale - 1)) / scale

theorem roundedWindowField_total (self : conn.Conn B E)
    (hshift : self.incarnation.agreed.receive_shift.val < 64) :
    ∃ rounded, roundedWindowField self = ok rounded ∧
      rounded.val = roundedWindowVal self.incarnation.recv.edge.val self.incarnation.last_ack_sent.val
        self.incarnation.recv.next.val self.incarnation.agreed.receive_shift.val := by
  let row := self.incarnation
  let shift := row.agreed.receive_shift
  have hs : shift.val < UScalarTy.U64.numBits := hshift
  obtain ⟨distance, hd, hdv⟩ := sub0_exists row.recv.edge row.last_ack_sent
  obtain ⟨fields, hf, hfv, _⟩ := Library.ok_of_spec (UScalar.ShiftRight_spec distance shift hs)
  obtain ⟨width, hw, hwv, _⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_spec fields shift (UScalar.size .U64) hs rfl)
  have widthBound : fields.val * 2 ^ shift.val ≤ distance.val := by
    rw [hfv, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ _
  have widthVal : width.val = fields.val * 2 ^ shift.val := by
    rw [hwv, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; exact widthBound.trans_lt distance.hBounds)
  have fits : row.last_ack_sent.val + width.val ≤ UScalar.max .U64 := by
    have widthDistance : width.val ≤ row.recv.edge.val - row.last_ack_sent.val := by
      rw [widthVal, ← hdv]
      exact widthBound
    have edgeBound := row.recv.edge.hBounds
    have ackBound := row.last_ack_sent.hBounds
    scalar_tac
  obtain ⟨previous, hp, hpv⟩ := Library.ok_of_spec (UScalar.add_spec (x := row.last_ack_sent) (y := width) fits)
  obtain ⟨kept, hk, hkv⟩ := sub0_exists previous row.recv.next
  obtain ⟨unit, hu, huv, _⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_spec 1#u64 shift (UScalar.size .U64) hs rfl)
  have powFit : 2 ^ shift.val < UScalar.size .U64 := by
    rw [UScalar.size_def]
    exact Nat.pow_lt_pow_right (by decide) hs
  have unitVal : unit.val = 2 ^ shift.val := by
    rw [huv, Nat.shiftLeft_eq, show (1#u64 : U64).val = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt powFit]
  obtain ⟨extra, he, hev⟩ := Library.ok_of_spec
    (UScalar.sub_spec (x := unit) (y := 1#u64) (by rw [unitVal]; exact Nat.one_le_two_pow))
  obtain ⟨rounded, hr, hrv, _⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_spec (core.num.U64.saturating_add kept extra) shift hs)
  refine ⟨rounded, ?_, ?_⟩
  · unfold roundedWindowField
    change (do
      let distance ← seq.sub0 row.recv.edge row.last_ack_sent
      let fields ← distance >>> shift
      let width ← fields <<< shift
      let previous ← row.last_ack_sent + width
      let kept ← seq.sub0 previous row.recv.next
      let unit ← 1#u64 <<< shift
      let extra ← unit - 1#u64
      core.num.U64.saturating_add kept extra >>> shift) = ok rounded
    rw [hd, bind_ok, hf, bind_ok, hw, bind_ok, hp, bind_ok, hk, bind_ok, hu, bind_ok, he, bind_ok, hr]
  · unfold roundedWindowVal
    rw [hrv, Nat.shiftRight_eq_div_pow, Library.u64_saturating_add_val, hkv, hpv, widthVal, hfv,
      Nat.shiftRight_eq_div_pow, hdv, hev.1, unitVal]
    rfl

/-- The larger field is used only when it fits the header, buffer, and sequence space. -/
def tryRoundedWindow (self : conn.Conn B E) (field : U64) : Result (Option U64) := do
  let row := self.incarnation
  if row.agreed.receive_shift = 0#u8 then ok none else
    let rounded ← roundedWindowField self
    if field < rounded then
      if rounded ≤ 65535#u64 then
        let window ← rounded <<< row.agreed.receive_shift
        let room ← conn.Conn.room iR iM eR eM self
        if window ≤ room then
          let limit ← seq.LIMIT - 1#u64
          if core.num.U64.saturating_add row.recv.next window < limit then
            ok (some rounded)
          else ok none
        else ok none
      else ok none
    else ok none

/-- What a run of `window_field` answers. -/
inductive WindowFieldRun (self : conn.Conn B E) (flags : U8) : U16 → Prop
  | syn {offered clamped : U64}
      (is_syn : (flags &&& arrive.SYN) ≠ 0#u8)
      (offered_ok : conn.Conn.window_offered iR iM eR eM self = ok offered)
      (clamp_ok : seq.min64 offered 65535#u64 = ok clamped) :
      WindowFieldRun self flags (UScalar.cast .U16 clamped)
  | scaled {offered shifted field : U64} {rounded : Option U64}
      (not_syn : (flags &&& arrive.SYN) = 0#u8)
      (offered_ok : conn.Conn.window_offered iR iM eR eM self = ok offered)
      (shift_ok : (offered >>> self.incarnation.agreed.receive_shift) = ok shifted)
      (clamp_ok : seq.min64 shifted 65535#u64 = ok field)
      (rounded_ok : tryRoundedWindow iR iM eR eM self field = ok rounded) :
      WindowFieldRun self flags (UScalar.cast .U16 (rounded.getD field))

private theorem window_field_eq (self : conn.Conn B E) (flags : U8) :
    output.Conn.window_field iR iM eR eM self flags = (do
      let offered ← conn.Conn.window_offered iR iM eR eM self
      if (flags &&& arrive.SYN) != 0#u8 then
        let clamped ← seq.min64 offered 65535#u64
        ok (UScalar.cast .U16 clamped)
      else
        let shifted ← offered >>> self.incarnation.agreed.receive_shift
        let field ← seq.min64 shifted 65535#u64
        let rounded ← tryRoundedWindow iR iM eR eM self field
        ok (UScalar.cast .U16 (rounded.getD field))) := by
  unfold output.Conn.window_field
  simp only [lift, bind_ok]
  split
  · rfl
  · congr 1
    funext offered
    congr 1
    funext shifted
    congr 1
    funext field
    unfold tryRoundedWindow roundedWindowField
    dsimp only
    split
    · rw [bind_ok]
      rfl
    · simp only [Std.bind_assoc]
      congr 1
      funext distance
      congr 1
      funext roundedDistance
      congr 1
      funext width
      congr 1
      funext previous
      congr 1
      funext kept
      congr 1
      funext unit
      congr 1
      funext extra
      congr 1
      funext rounded
      split
      · split
        · simp only [Std.bind_assoc]
          congr 1
          funext window
          congr 1
          funext room
          split
          · rw [Std.bind_assoc]
            congr 1
            funext limit
            split <;> (rw [bind_ok]; rfl)
          · rw [bind_ok]; rfl
        · rw [bind_ok]; rfl
      · rw [bind_ok]; rfl

theorem window_field_to_run {self : conn.Conn B E} {flags : U8} {out : U16}
    (h : output.Conn.window_field iR iM eR eM self flags = ok out) :
    WindowFieldRun iR iM eR eM self flags out := by
  rw [window_field_eq] at h
  obtain ⟨offered, ho, h⟩ := Library.bind_ok_inv h
  by_cases hsyn : (flags &&& arrive.SYN) = 0#u8
  · simp only [hsyn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨shifted, hs, h⟩ := Library.bind_ok_inv h
    obtain ⟨field, hc, h⟩ := Library.bind_ok_inv h
    obtain ⟨rounded, hr, h⟩ := Library.bind_ok_inv h
    have hout := Library.ok_inj h
    subst hout
    exact .scaled hsyn ho hs hc hr
  · simp only [bne_iff_ne, ne_eq, hsyn, not_false_eq_true, ↓reduceIte] at h
    obtain ⟨clamped, hc, h⟩ := Library.bind_ok_inv h
    have hout := Library.ok_inj h
    subst hout
    exact .syn hsyn ho hc

theorem window_field_of_run {self : conn.Conn B E} {flags : U8} {out : U16}
    (run : WindowFieldRun iR iM eR eM self flags out) :
    output.Conn.window_field iR iM eR eM self flags = ok out := by
  rw [window_field_eq]
  cases run with
  | syn hne ho hc =>
    rw [ho, bind_ok]
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, hc, bind_ok]
  | scaled heq ho hs hc hr =>
    rw [ho, bind_ok]
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hs, hc, hr, bind_ok]

/-- The exact effect of the window encoder. -/
theorem window_field_effect (self : conn.Conn B E) (flags : U8) (out : U16) :
    output.Conn.window_field iR iM eR eM self flags = ok out ↔
      WindowFieldRun iR iM eR eM self flags out :=
  ⟨window_field_to_run iR iM eR eM, window_field_of_run iR iM eR eM⟩

/-- The field selected by a run is unique. -/
theorem WindowFieldRun.det {self : conn.Conn B E} {flags : U8} {r1 r2 : U16}
    (h1 : WindowFieldRun iR iM eR eM self flags r1)
    (h2 : WindowFieldRun iR iM eR eM self flags r2) : r1 = r2 :=
  Library.ok_inj ((window_field_of_run iR iM eR eM h1).symm.trans
    (window_field_of_run iR iM eR eM h2))

/-- An accepted round up records why it fit. -/
private theorem tryRoundedWindow_some {self : conn.Conn B E} {field rounded : U64}
    (run : tryRoundedWindow iR iM eR eM self field = ok (some rounded)) :
    self.incarnation.agreed.receive_shift ≠ 0#u8 ∧
      roundedWindowField self = ok rounded ∧ field < rounded ∧ rounded ≤ 65535#u64 ∧
      ∃ window room limit : U64,
        (rounded <<< self.incarnation.agreed.receive_shift) = ok window ∧
        conn.Conn.room iR iM eR eM self = ok room ∧ window ≤ room ∧
        seq.LIMIT - 1#u64 = ok limit ∧ core.num.U64.saturating_add self.incarnation.recv.next window < limit := by
  unfold tryRoundedWindow at run
  dsimp only at run
  split at run
  · cases Library.ok_inj run
  · rename_i shifted
    obtain ⟨candidate, candidateRead, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i higher
      split at run
      · rename_i header
        obtain ⟨window, width, run⟩ := Library.bind_ok_inv run
        obtain ⟨room, space, run⟩ := Library.bind_ok_inv run
        split at run
        · rename_i fits
          obtain ⟨limit, belowLimit, run⟩ := Library.bind_ok_inv run
          split at run
          · rename_i inRange
            obtain rfl := Option.some.inj (Library.ok_inj run)
            exact ⟨shifted, candidateRead, higher, header, window, room, limit,
              width, space, fits, belowLimit, inRange⟩
          · cases Library.ok_inj run
        · cases Library.ok_inj run
      · cases Library.ok_inj run
    · cases Library.ok_inj run

/-- An increased field has the rounded value and fits the buffer and sequence space. -/
theorem tryRoundedWindow_some_values {self : conn.Conn B E} {field rounded : U64}
    (hshift : self.incarnation.agreed.receive_shift.val ≤ 14)
    (run : tryRoundedWindow iR iM eR eM self field = ok (some rounded)) :
    0 < self.incarnation.agreed.receive_shift.val ∧ field.val < rounded.val ∧ rounded.val ≤ 65535 ∧
      rounded.val = roundedWindowVal self.incarnation.recv.edge.val self.incarnation.last_ack_sent.val
        self.incarnation.recv.next.val self.incarnation.agreed.receive_shift.val ∧
      ∃ room, conn.Conn.room iR iM eR eM self = ok room ∧
        rounded.val * 2 ^ self.incarnation.agreed.receive_shift.val ≤ room.val ∧
        self.incarnation.recv.next.val + rounded.val * 2 ^ self.incarnation.agreed.receive_shift.val <
          seq.LIMIT.val - 1 := by
  obtain ⟨scaled, candidate, higher, header, window, room, limit, width, space, fits, limitRead, inRange⟩ :=
    tryRoundedWindow_some iR iM eR eM run
  have hs : self.incarnation.agreed.receive_shift.val < 64 := by omega
  obtain ⟨read, candidateRead, candidateVal⟩ := roundedWindowField_total self hs
  have same : read = rounded := Library.ok_inj (candidateRead.symm.trans candidate)
  subst read
  have fieldBound : rounded.val ≤ 65535 := header
  obtain ⟨win, winRead, winVal, _⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_spec rounded self.incarnation.agreed.receive_shift (UScalar.size .U64) hs rfl)
  have same : win = window := Library.ok_inj (winRead.symm.trans width)
  subst win
  have windowVal : window.val = rounded.val * 2 ^ self.incarnation.agreed.receive_shift.val := by
    rw [winVal, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    have scaleSmall : 2 ^ self.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
      Nat.pow_le_pow_right (by decide) hshift
    rw [UScalar.size_def]
    exact lt_of_le_of_lt (Nat.mul_le_mul fieldBound scaleSmall) (by decide)
  obtain ⟨l, lRead, lVal⟩ := Library.ok_of_spec
    (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) (by rw [seq.LIMIT_val]; decide))
  have same : l = limit := Library.ok_inj (lRead.symm.trans limitRead)
  subst l
  have fitsVal : window.val ≤ room.val := fits
  have range : (core.num.U64.saturating_add self.incarnation.recv.next window).val < limit.val := inRange
  rw [Library.u64_saturating_add_val, lVal.1, windowVal] at range
  have maxBound : seq.LIMIT.val ≤ U64.max := by scalar_tac
  have positive : 0 < self.incarnation.agreed.receive_shift.val := by
    by_contra! zero
    exact scaled (UScalar.eq_of_val_eq (by scalar_tac))
  exact ⟨positive, higher, fieldBound, candidateVal, room, space, by rw [← windowVal]; exact fitsVal, by scalar_tac⟩

/-- The extra read is total under the same buffer and scale conditions as the base field. -/
theorem tryRoundedWindow_total (self : conn.Conn B E) (field : U64)
    (hshift : self.incarnation.agreed.receive_shift.val < 64)
    (roomRead : ∃ room, conn.Conn.room iR iM eR eM self = ok room) :
    ∃ choice, tryRoundedWindow iR iM eR eM self field = ok choice := by
  unfold tryRoundedWindow
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨rounded, read, _⟩ := roundedWindowField_total self hshift
    rw [read, bind_ok]
    split
    · split
      · obtain ⟨window, width, _, _⟩ := Library.ok_of_spec
          (UScalar.ShiftLeft_spec rounded self.incarnation.agreed.receive_shift (UScalar.size .U64) hshift rfl)
        obtain ⟨room, space⟩ := roomRead
        rw [width, bind_ok, space, bind_ok]
        split
        · obtain ⟨limit, belowLimit, _⟩ := Library.ok_of_spec
            (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) (by rw [seq.LIMIT_val]; decide))
          rw [belowLimit, bind_ok]
          split <;> exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

end TcpEffect
