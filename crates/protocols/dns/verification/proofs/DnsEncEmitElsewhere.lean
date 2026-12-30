import DnsEncEmitLoop
import DnsEncCheck

/-! # Writing a message into another buffer

`WriteMessage::emit` writes one piece after another until one has no room. If it wrote a message whole into one buffer, it returns for every
other one (`emit_elsewhere`). Into a longer buffer it writes the same octets. That holds for any message, so a proof about a buffer that
holds every message says something about every other buffer too. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

set_option autoImplicit false

namespace DnsEncEmit

open DnsEncWalk

variable {qs : Slice dns_message.Question} {an ns ar : Slice dns_message.Record} {bytes : Slice U8} {ch : dns_message.Chains}

/-- `Piece::copy` finds no octets for a piece, whatever it is to write them into. -/
theorem copy_none {x : dns_message.Piece} {at' written : Usize} {out out1 : Slice U8}
    (none_ : dns_message.Piece.copy x bytes at' out written = ok (none, out1)) (long : Slice U8) :
    out1 = out ∧ dns_message.Piece.copy x bytes at' long written = ok (none, long) := by
  unfold dns_message.Piece.copy at none_ ⊢
  cases x with
  | Bytes span =>
    obtain ⟨part, found, rest⟩ := bind_inv _ _ _ none_
    cases part with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq, true_and] at rest
      exact ⟨rest.symm, by simp only [found, bind_ok]⟩
    | some part =>
      obtain ⟨⟨_, _⟩, -, rest⟩ := bind_inv _ _ _ rest
      simp at rest
  | Header | Question | Record =>
    simp [Library.bind_eq_ok, Aeneas.Std.uncurry_apply_pair] at none_

/-- The loop after the last piece, or at a piece that is refused: it says that it is done. -/
theorem emit_loop_stops {P P1 : dns_message.Pieces} {i written : Usize} {out : Slice U8}
    {next : core.result.Result (Option dns_message.Piece) dns_message.Error}
    (isNext : dns_message.Pieces.next P qs an ns ar bytes ch = ok (next, P1)) (ends : ∀ x, next ≠ .Ok (some x)) :
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P i out written =
      ok (written, true, P1, none, 0#usize, out) := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take, isNext]
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
  rcases next with (_ | x) | _
  · rfl
  · exact absurd rfl (ends x)
  · rfl

/-- The loop at a piece that has no octets: it says that it is done. -/
theorem emit_loop_unread {P P1 : dns_message.Pieces} {x : dns_message.Piece} {i written : Usize} {out : Slice U8}
    (isNext : dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Ok (some x), P1))
    (unread : dns_message.Piece.copy x bytes 0#usize out written = ok (none, out)) :
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P i out written =
      ok (written, true, P1, none, 0#usize, out) := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take]
  simp only [Aeneas.Std.uncurry_apply_pair, isNext, bind_ok, unread]

/-- `copy_part` returns, whether the whole part fits or not. -/
theorem copy_part_returns (part out : Slice U8) (written : Usize) (inside : written.val ≤ out.length) :
    ∃ copied, dns_message.copy_part part 0#usize out written = ok copied := by
  unfold dns_message.copy_part
  simp only [lift, bind_ok]
  generalize isTake : core.cmp.impls.OrdUsize.min _ _ = take
  have few : take.val = min part.length (out.length - written.val) := by
    rw [← isTake, ord_usize_min_val, sat_sub_eq, sat_sub_eq, Slice.len_val, Slice.len_val]; rfl
  have most : out.length ≤ Usize.max := Slice.length_ineq out
  have zero : (0#usize).val = 0 := rfl
  have isEnd : (core.num.Usize.saturating_add 0#usize take).val = take.val := by rw [sat_add_eq _ _ (by scalar_tac)]; simp
  have isOutEnd : (core.num.Usize.saturating_add written take).val = written.val + take.val := sat_add_eq _ _ (by omega)
  obtain ⟨source, read, octets⟩ := get_range part 0#usize (core.num.Usize.saturating_add 0#usize take) ⟨by simp, by omega⟩
  obtain ⟨target, back, write, isLength, -⟩ := get_mut_range out written (core.num.Usize.saturating_add written take) ⟨by omega, by omega⟩
  have same : target.length = source.length := by
    simp only [Slice.length, octets, List.length_take, List.length_drop] at isLength few ⊢
    omega
  rw [read, bind_ok, write, bind_pair_ok]
  simp only [bind_ok, copy_from_slice_ok target source same]
  exact ⟨_, rfl⟩

theorem copy_fixed_returns {N : Usize} (part : Std.Array U8 N) (out : Slice U8) (written : Usize) (inside : written.val ≤ out.length) :
    ∃ copied, dns_message.copy_fixed part 0#usize out written = ok copied := by
  unfold dns_message.copy_fixed
  simp only [↓reduceIte, lift, bind_ok]
  obtain ⟨target, back, write⟩ : ∃ target back, core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
      { start := written, «end» := core.num.Usize.saturating_add written N } = ok (target, back) := by
    unfold core.slice.Slice.get_mut
    simp only [core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
    split <;> exact ⟨_, _, rfl⟩
  have keeps := get_mut_gen _ _ _ _ _ write
  rw [write, bind_pair_ok]
  cases target with
  | none => exact copy_part_returns _ _ _ (by rw [(keeps none).1]; exact inside)
  | some target =>
    dsimp only
    split
    · rename_i whole
      rw [copy_from_slice_ok target _ (by
        have := congrArg UScalar.val whole
        rw [Slice.len_val] at this
        simp [Slice.length, this]), bind_ok]
      exact ⟨_, rfl⟩
    · exact copy_part_returns _ _ _ (by rw [(keeps _).1]; exact inside)

/-- A piece that was copied into one buffer can be copied into another, as far as there is room. -/
theorem copy_elsewhere {x : dns_message.Piece} {out other : Slice U8} {written : Usize} {copied}
    (run : dns_message.Piece.copy x bytes 0#usize out written = ok copied) (inside : written.val ≤ other.length) :
    ∃ copied', dns_message.Piece.copy x bytes 0#usize other written = ok copied' := by
  unfold dns_message.Piece.copy at run ⊢
  cases x with
  | Header | Question | Record =>
    dsimp only at run ⊢
    repeat (obtain ⟨_, step, run⟩ := bind_inv _ _ _ run; rw [step, bind_ok])
    obtain ⟨⟨_, _⟩, copy⟩ := copy_fixed_returns _ other written inside
    rw [copy, bind_pair_ok]
    exact ⟨_, rfl⟩
  | Bytes span =>
    dsimp only at run ⊢
    obtain ⟨part, read, -⟩ := bind_inv _ _ _ run
    rw [read, bind_ok]
    cases part with
    | none => exact ⟨_, rfl⟩
    | some part =>
      obtain ⟨⟨_, _⟩, copy⟩ := copy_part_returns part other written inside
      dsimp only
      rw [copy, bind_pair_ok]
      exact ⟨_, rfl⟩

/-- The loop at a piece that has no room: it returns. -/
theorem emit_loop_full {P P1 : dns_message.Pieces} {x : dns_message.Piece} {i written : Usize} {out out1 : Slice U8}
    {copied : Option (Usize × Bool)} (isNext : dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Ok (some x), P1))
    (copy : dns_message.Piece.copy x bytes 0#usize out written = ok (copied, out1)) (part : ∀ length, copied ≠ some (length, true)) :
    ∃ r, dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P i out written = ok r := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take]
  simp only [Aeneas.Std.uncurry_apply_pair, isNext, bind_ok, copy]
  match copied, part with
  | none, _ => exact ⟨_, rfl⟩
  | some (_, false), _ => simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  | some (length, true), part => exact absurd rfl (part length)

/-- A loop that is done with `out` returns for every other buffer. With a longer one that begins with the same octets it does the same. -/
theorem emit_loop_elsewhere (o : Option dns_message.Piece) (P : dns_message.Pieces) (i : Usize) (out : Slice U8) (written : Usize) :
    Ok (dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop o qs an ns ar bytes ch P i out written) fun r =>
      o = none → r.2.1 = true → written.val ≤ out.length → ∀ other : Slice U8, written.val ≤ other.length →
        ∃ r', dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P i other written = ok r' ∧
          (out.length ≤ other.length → (spec other).take written.val = (spec out).take written.val →
            r'.1 = r.1 ∧ r'.2.1 = true ∧ (spec r'.2.2.2.2.2).take r.1.val = (spec r.2.2.2.2.2).take r.1.val) := by
  revert o P i out written
  apply dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop.fixpoint_induct qs an ns ar bytes ch
    (motive := fun f => ∀ o P i out written, Ok (f o P i out written) fun r =>
      o = none → r.2.1 = true → written.val ≤ out.length → ∀ other : Slice U8, written.val ≤ other.length →
        ∃ r', dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P i other written = ok r' ∧
          (out.length ≤ other.length → (spec other).take written.val = (spec out).take written.val →
            r'.1 = r.1 ∧ r'.2.1 = true ∧ (spec r'.2.2.2.2.2).take r.1.val = (spec r.2.2.2.2.2).take r.1.val))
  · exact Ok.admissible5 _
  · rintro f ih o P i out written r run rfl done inside other inside'
    dsimp only at run
    rw [Library.option_take] at run
    simp only [Aeneas.Std.uncurry_apply_pair] at run
    obtain ⟨⟨next, P1⟩, isNext, run⟩ := bind_inv _ _ _ run
    match next, isNext, run with
    | .Err _, isNext, run | .Ok none, isNext, run =>
      obtain rfl : _ = r := ok.injEq .. ▸ run
      exact ⟨_, emit_loop_stops isNext (by simp), fun _ same => ⟨rfl, rfl, same⟩⟩
    | .Ok (some x), isNext, run =>
      obtain ⟨⟨copied, out1⟩, copy, run⟩ := bind_inv _ _ _ run
      match copied, copy, run with
      | none, copy, run =>
        obtain rfl : _ = r := ok.injEq .. ▸ run
        obtain ⟨rfl, unread⟩ := copy_none copy other
        exact ⟨_, emit_loop_unread isNext unread, fun _ same => ⟨rfl, rfl, same⟩⟩
      | some (_, false), _, run =>
        simp only [lift, bind_ok] at run
        obtain rfl : _ = r := ok.injEq .. ▸ run
        cases done
      | some (len, true), copy, run =>
        simp only [lift, bind_ok] at run
        obtain ⟨whole, isLen, fits, octets⟩ := copy_full x bytes out written len out1 inside copy
        by_cases room : written.val + (pieceOcts bytes x).length ≤ other.length
        swap
        · obtain ⟨⟨copied, _⟩, copy'⟩ := copy_elsewhere copy inside'
          obtain ⟨_, full⟩ := emit_loop_full (i := i) isNext copy' (by
            rintro length rfl
            obtain ⟨-, isLength, fits', -⟩ := copy_full x bytes other written length _ inside' copy'
            omega)
          exact ⟨_, full, fun longer => absurd fits (by omega)⟩
        obtain ⟨len', other1, copy', isLen', keeps, octets'⟩ := copy_piece x bytes other written whole room
        obtain rfl : len' = len := UScalar.eq_of_val_eq (isLen'.trans isLen.symm)
        have sum : (core.num.Usize.saturating_add written len').val = written.val + len'.val :=
          sat_add_eq _ _ (by have := Slice.length_ineq out; simp only [Slice.length] at fits; omega)
        have front {b b1 : Slice U8} (room : written.val + len'.val ≤ b.length)
            (after : spec b1 = (spec b).take written.val ++ pieceOcts bytes x ++ (spec b).drop (written.val + len'.val)) :
            (spec b1).take (written.val + len'.val) = (spec b).take written.val ++ pieceOcts bytes x := by
          rw [after]
          refine List.take_left' ?_
          have : (spec b).length = b.length := by simp [spec_val, Slice.length]
          rw [List.length_append, List.length_take, isLen]
          omega
        rw [emit_loop_step qs an ns ar bytes ch P P1 x i written len' other other1 isNext copy']
        have same1 := copy_gen x bytes _ out written _ out1 copy
        obtain ⟨r', loop, repeats⟩ := ih none P1 _ out1 _ r run rfl done (by rw [sum, same1.1]; exact fits) other1 (by rw [sum, keeps]; omega)
        exact ⟨r', loop, fun longer same => repeats (by rw [same1.1, keeps]; exact longer)
          (by rw [sum, front (by omega) octets', front fits octets, same])⟩

/-- For a message that `emit` wrote whole into `out` it returns for every other buffer. Into a longer one it writes the same octets. -/
theorem emit_elsewhere {msg : dns_message.Message} {scratch scratch' : dns_message.Scratch} {writer writer' : dns_message.WriteMessage}
    {out out' : Slice U8} {length : Usize} (accepted : dns_message.Message.emitter msg bytes scratch = ok (.Ok writer, scratch'))
    (run : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit writer out = ok ((length, true), writer', out')) (other : Slice U8) :
    ∃ length' done writer' other',
      dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit writer other = ok ((length', done), writer', other') ∧
      (out.length ≤ other.length → length' = length ∧ done = true ∧ (spec other').take length.val = (spec out').take length.val) := by
  obtain ⟨_, _, -, rfl⟩ := DnsEncAccept.emitter_inv _ _ _ _ _ accepted
  unfold dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit at run ⊢
  obtain ⟨r, loop, run⟩ := bind_inv _ _ _ run
  obtain ⟨length1, done, P, current, at_, out1⟩ := r
  simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := run
  obtain ⟨_, loop', same⟩ := emit_loop_elsewhere _ _ _ _ _ _ loop rfl rfl (Nat.zero_le _) other (Nat.zero_le _)
  exact ⟨_, _, _, _, by rw [loop', bind_six_ok], fun longer => same longer rfl⟩

end DnsEncEmit
