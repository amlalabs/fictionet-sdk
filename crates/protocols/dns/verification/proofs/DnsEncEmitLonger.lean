import DnsEncEmitLoop
import DnsEncCheck

/-! # A message that was written whole is written whole into a longer buffer

`WriteMessage::emit` says that it is done when it wrote the last piece. Into a longer buffer the same writer then writes the same octets
(`emit_longer`). That holds for any message, so a proof about a buffer that holds every message says something about shorter ones too. -/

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

/-- A loop that is done with `out` does the same with a longer buffer that begins with the same octets. -/
theorem emit_loop_longer (o : Option dns_message.Piece) (P : dns_message.Pieces) (i : Usize) (out : Slice U8) (written : Usize) :
    Ok (dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop o qs an ns ar bytes ch P i out written) fun r =>
      o = none → r.2.1 = true → written.val ≤ out.length → ∀ long : Slice U8, out.length ≤ long.length →
        (spec long).take written.val = (spec out).take written.val →
        ∃ long' : Slice U8, dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P i long written =
            ok (r.1, true, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, long') ∧
          (spec long').take r.1.val = (spec r.2.2.2.2.2).take r.1.val := by
  revert o P i out written
  apply dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop.fixpoint_induct qs an ns ar bytes ch
    (motive := fun f => ∀ o P i out written, Ok (f o P i out written) fun r =>
      o = none → r.2.1 = true → written.val ≤ out.length → ∀ long : Slice U8, out.length ≤ long.length →
        (spec long).take written.val = (spec out).take written.val →
        ∃ long' : Slice U8, dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P i long written =
            ok (r.1, true, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, long') ∧
          (spec long').take r.1.val = (spec r.2.2.2.2.2).take r.1.val)
  · exact Ok.admissible5 _
  · rintro f ih o P i out written r run rfl done inside long longer same
    dsimp only at run
    rw [Library.option_take] at run
    simp only [Aeneas.Std.uncurry_apply_pair] at run
    obtain ⟨⟨next, P1⟩, isNext, run⟩ := bind_inv _ _ _ run
    match next, isNext, run with
    | .Err _, isNext, run | .Ok none, isNext, run =>
      obtain rfl : _ = r := ok.injEq .. ▸ run
      exact ⟨long, emit_loop_stops isNext (by simp), same⟩
    | .Ok (some x), isNext, run =>
      obtain ⟨⟨copied, out1⟩, copy, run⟩ := bind_inv _ _ _ run
      match copied, copy, run with
      | none, copy, run =>
        obtain rfl : _ = r := ok.injEq .. ▸ run
        obtain ⟨rfl, unread⟩ := copy_none copy long
        exact ⟨long, emit_loop_unread isNext unread, same⟩
      | some (_, false), _, run =>
        simp only [lift, bind_ok] at run
        obtain rfl : _ = r := ok.injEq .. ▸ run
        cases done
      | some (len, true), copy, run =>
        simp only [lift, bind_ok] at run
        obtain ⟨whole, isLen, fits, octets⟩ := copy_full x bytes out written len out1 inside copy
        obtain ⟨len', long1, copy', isLen', keeps, octets'⟩ := copy_piece x bytes long written whole (by omega)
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
        rw [emit_loop_step qs an ns ar bytes ch P P1 x i written len' long long1 isNext copy']
        have same1 := copy_gen x bytes _ out written _ out1 copy
        exact ih none P1 _ out1 _ r run rfl done (by rw [sum, same1.1]; exact fits) long1 (by rw [same1.1, keeps]; exact longer)
          (by rw [sum, front (by omega) octets', front fits octets, same])

/-- A message that `emit` wrote whole into `out` it also writes whole into a longer buffer, with the same octets. -/
theorem emit_longer {msg : dns_message.Message} {scratch scratch' : dns_message.Scratch} {writer writer' : dns_message.WriteMessage}
    {out out' long : Slice U8} {length : Usize} (accepted : dns_message.Message.emitter msg bytes scratch = ok (.Ok writer, scratch'))
    (run : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit writer out = ok ((length, true), writer', out'))
    (longer : out.length ≤ long.length) :
    ∃ long', dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit writer long = ok ((length, true), writer', long') ∧
      (spec long').take length.val = (spec out').take length.val := by
  obtain ⟨_, _, -, rfl⟩ := DnsEncAccept.emitter_inv _ _ _ _ _ accepted
  unfold dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit at run ⊢
  obtain ⟨r, loop, run⟩ := bind_inv _ _ _ run
  obtain ⟨length1, done, P, current, at_, out1⟩ := r
  simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := run
  obtain ⟨long', loop', same⟩ := emit_loop_longer _ _ _ _ _ _ loop rfl rfl (Nat.zero_le _) long longer rfl
  exact ⟨long', by rw [loop', bind_six_ok], same⟩

end DnsEncEmit
