import FictionetProtoModbus
import FictionetProtoSsh

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus fictionet_proto_ssh

namespace SshProofs

set_option linter.unusedSimpArgs false

private theorem value_of_spec {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- Modbus Application Protocol section 4.4: the address interval fits
exactly when its exclusive end is at most the size of the address space. -/
theorem address_range (address quantity : U16) :
    modbus.in_range address quantity = ok (decide (address.val + quantity.val ≤ 65536)) := by
  have h : modbus.in_range address quantity ⦃ r =>
      r = decide (address.val + quantity.val ≤ 65536) ⦄ := by
    unfold modbus.in_range
    step
    step
    step
    · scalar_tac
  obtain ⟨r, hr, heq⟩ := value_of_spec h
  simpa [heq] using hr

/-- Modbus Application Protocol section 7: decoding and encoding any
exception code preserves the code, including unassigned codes. -/
theorem exception_round_trip (code : U8) :
    (do let e ← modbus.Exception.impl.from_code code; modbus.Exception.impl.code e) = ok code := by
  unfold modbus.Exception.impl.from_code
  split <;> simp_all [modbus.Exception.impl.code] <;> rfl

/-- RFC 4253 section 8: the share guard accepts exactly a nonnegative
leading byte together with a multibyte value or a single byte above one.
Canonical encoding and the negotiated prime are separate checks. -/
theorem share_guard (first : Option U8) (length : Usize) :
    ssh_transport.share first length = ok (decide (∃ byte, first = some byte ∧
      byte.val ≤ 127 ∧ (1 < length.val ∨ 1 < byte.val))) := by
  cases first with
  | none => simp [ssh_transport.share]
  | some byte =>
    simp [ssh_transport.share, core.option.Option.is_some_and,
        ssh_transport.share.closure.Insts.CoreOpsFunctionFnOnceTupleU8Bool,
        ssh_transport.share.closure.Insts.CoreOpsFunctionFnOnceTupleU8Bool.call_once]
    split_ifs <;> simp_all

/-- RFC 4254 section 8: every terminal-mode byte has a bounded transition;
argument bytes count down, stop opcodes stop, and other opcodes take four bytes. -/
theorem modes_transition (s : ssh_connection.ReadModes) (byte : U8) :
    ssh_connection.ReadModes.impl.check s byte = ok
      (if s.stopped then s
       else if s.argument ≠ 0#u8 then
         { s with argument := core.num.U8.saturating_sub s.argument 1#u8 }
       else if byte = 0#u8 ∨ 160 ≤ byte.val then { s with stopped := true }
       else { s with argument := 4#u8 }) := by
  by_cases hs : s.stopped = true
  · simp [ssh_connection.ReadModes.impl.check, hs]
  · by_cases ha : s.argument = 0#u8
    · by_cases hz : byte = 0#u8
      · simp [ssh_connection.ReadModes.impl.check, hs, ha, hz]
      · by_cases hb : 160 ≤ byte.val <;>
          simp [ssh_connection.ReadModes.impl.check, hs, ha, hz, hb]
    · simp [ssh_connection.ReadModes.impl.check, hs, ha, lift]

/-- RFC 4251 section 5: finishing any field validator returns a protocol
result, including malformed names, incomplete UTF-8, and nonminimal zero. -/
theorem finish_total (s : ssh.ContentState) :
    ∃ result, ssh.ContentState.impl.finish s = ok result := by
  cases hk : s.kind <;>
    simp only [ssh.ContentState.impl.finish, hk, ssh.ContentState.impl.finish_name, bind_ok] <;>
    repeat' first | split | simp_all

/-- RFC 4251 section 5: an unfinished UTF-8 sequence is rejected at its boundary. -/
theorem utf8_incomplete (s : ssh.ContentState) (kind : s.kind = .Utf8)
    (incomplete : s.continuation ≠ 0#u8) :
    ssh.ContentState.impl.finish s = ok (.Err .Utf8) := by
  simp [ssh.ContentState.impl.finish, kind, incomplete]

/-- RFC 4251 section 5: the single zero byte is not the mpint encoding of zero. -/
theorem mpint_zero_rejected (s : ssh.ContentState) (kind : s.kind = .Mpint)
    (single : s.count = 1#usize) (zero : s.first = 0#u8) :
    ssh.ContentState.impl.finish s = ok (.Err .Mpint) := by
  simp [ssh.ContentState.impl.finish, kind, single, zero]

/-- RFC 4251 section 5: zero-length mpints are accepted. -/
theorem mpint_empty_accepted (s : ssh.ContentState) (kind : s.kind = .Mpint)
    (empty : s.count = 0#usize) :
    ssh.ContentState.impl.finish s = ok (.Ok ()) := by
  simp [ssh.ContentState.impl.finish, kind, empty]

/-- RFC 4251 section 5: a redundant positive or negative sign byte is rejected. -/
theorem mpint_sign_rejected (s : ssh.ContentState) (byte : U8)
    (kind : s.kind = .Mpint) (single : s.count = 1#usize)
    (redundant : (s.first = 0#u8 ∧ byte < 128#u8) ∨
      (s.first = 255#u8 ∧ byte ≥ 128#u8)) :
    ssh.ContentState.impl.push s byte = ok (.Err .Mpint, s) := by
  rcases redundant with ⟨hf, hb⟩ | ⟨hf, hb⟩ <;>
    simp [ssh.ContentState.impl.push, kind, single, hf, hb]

/-- RFC 4251 sections 5 and 6: a single name cannot be empty or end with its
extension separator; every other completed name is accepted by this check. -/
theorem name_boundary (s : ssh.ContentState)
    (kind : s.kind = .Name ∨ s.kind = .Names) :
    ssh.ContentState.impl.finish_name s = ok
      (if s.name_len = 0#usize ∨ s.last = 64#u8 then .Err .Name else .Ok ()) := by
  rcases kind with hk | hk <;>
    simp [ssh.ContentState.impl.finish_name, hk] <;> split_ifs <;> simp_all

/-- RFC 4251 section 5: every binary-string and mpint content transition
returns a protocol result, including counter overflow and malformed signs. -/
theorem content_total (s : ssh.ContentState) (byte : U8)
    (kind : s.kind = .Binary ∨ s.kind = .Mpint) :
    ∃ result state, ssh.ContentState.impl.push s byte = ok (result, state) ∧
      state.kind = s.kind := by
  suffices total : ssh.ContentState.impl.push s byte ⦃ fun r => r.2.kind = s.kind ⦄ by
    obtain ⟨⟨result, state⟩, h, hkind⟩ := value_of_spec total
    exact ⟨result, state, h, hkind⟩
  rcases kind with hk | hk <;>
    simp only [ssh.ContentState.impl.push, hk, lift, bind_ok]
  all_goals
    repeat' first
      | simp_all [
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, lift]
      | split

/-- RFC 4251 section 5: every byte of a binary string or mpint returns a
protocol result, preserving its content kind even on malformed input. -/
theorem string_byte_total (s : ssh.ReadOctets) (byte : U8)
    (kind : s.state.kind = .Binary ∨ s.state.kind = .Mpint) :
    ∃ result state, ssh.ReadOctets.impl.byte s byte = ok (result, state) ∧
      state.state.kind = s.state.kind := by
  obtain ⟨result, state, hpush, hkind⟩ := content_total s.state byte kind
  obtain ⟨finish, hfinish⟩ := finish_total s.state
  obtain ⟨finish1, hfinish1⟩ := finish_total state
  suffices total : ssh.ReadOctets.impl.byte s byte ⦃ fun r => r.2.state.kind = s.state.kind ⦄ by
    obtain ⟨⟨result, state⟩, h, hkind⟩ := value_of_spec total
    exact ⟨result, state, h, hkind⟩
  unfold ssh.ReadOctets.impl.byte
  split
  · step
    simp only [lift, bind_ok, hfinish,
      Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from]
    repeat' first
      | simp_all [core.result.Result.map_err,
          ssh.ReadOctets.byte.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError,
          ssh.ReadOctets.byte.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
          ssh.ReadOctets.byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError,
          ssh.ReadOctets.byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, lift, uncurry_apply_pair]
      | split
  · simp only [hpush, bind_ok, uncurry_apply_pair]
    cases result <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from]
    all_goals
      repeat' first
        | simp_all [hfinish1, core.result.Result.map_err,
            ssh.ReadOctets.byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError,
            ssh.ReadOctets.byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
            core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, lift, uncurry_apply_pair]
        | split

/-- RFC 4253 section 6.6 and RFC 4251 section 5: the RSA integer reader's
completion check preserves the span exactly when a nonnegative first
byte is present. Minimality remains the inner mpint reader's responsibility. -/
theorem positive_completion {I : Type} (source : fictionet_core.Source I U8)
    (first : Option U8) (span : fictionet_codec.parse.Span) :
    ssh_host.SMReadPositiveU8.step.closure.Insts.CoreOpsFunctionFnOnceTupleFedSpanResultFedSpanError.call_once
      source first (.Last span) = ok
      (if ∃ byte, first = some byte ∧ byte.val ≤ 127 then .Ok (.Last span) else .Err .Mpint) := by
  cases first with
  | none =>
    simp [ssh_host.SMReadPositiveU8.step.closure.Insts.CoreOpsFunctionFnOnceTupleFedSpanResultFedSpanError.call_once,
      fictionet_codec.parse.Fed.impl.found]
  | some byte =>
    simp [ssh_host.SMReadPositiveU8.step.closure.Insts.CoreOpsFunctionFnOnceTupleFedSpanResultFedSpanError.call_once,
      fictionet_codec.parse.Fed.impl.found]
    split_ifs <;> simp_all

/-- RFC 4253 section 8: the DH reader's completion check preserves the
span exactly when its sign and small-value guard accepts it. This does
not establish the negotiated group's upper bound. -/
theorem share_completion {I : Type} (source : fictionet_core.Source I U8)
    (first : Option U8) (span : fictionet_codec.parse.Span) :
    ssh_transport.SMReadShareU8.step.closure.Insts.CoreOpsFunctionFnOnceTupleFedSpanResultFedSpanError.call_once
      source first (.Last span) = ok
      (if ∃ byte, first = some byte ∧ byte.val ≤ 127 ∧
        (1 < (core.num.Usize.saturating_sub span.end span.start).val ∨ 1 < byte.val)
       then .Ok (.Last span) else .Err .Mpint) := by
  simp only [ssh_transport.SMReadShareU8.step.closure.Insts.CoreOpsFunctionFnOnceTupleFedSpanResultFedSpanError.call_once,
    fictionet_codec.parse.Fed.impl.found, fictionet_codec.parse.Span.impl.len,
    lift, bind_ok, share_guard]
  split_ifs <;> simp_all

/-- RFC 4254 section 8: the terminal-mode reader's completion check
accepts its input span exactly when it encountered a stop opcode. -/
theorem modes_completion {I : Type} (source : fictionet_core.Source I U8)
    (stopped : Bool) (found : fictionet_codec.parse.Fed fictionet_codec.parse.Span) :
    ssh_connection.SMReadModesU8.step.closure.Insts.CoreOpsFunctionFnOnceTupleFedSpanResultFedSpanError.call_once
      source stopped found = ok (if stopped then .Ok found else .Err (.Shape .Cut)) := by
  cases stopped <;>
    simp [ssh_connection.SMReadModesU8.step.closure.Insts.CoreOpsFunctionFnOnceTupleFedSpanResultFedSpanError.call_once,
      core.convert.IntoFrom.into, ssh.Error.Insts.CoreConvertFromFlaw,
      ssh.Error.Insts.CoreConvertFromFlaw.from]

#print axioms address_range
#print axioms exception_round_trip
#print axioms share_guard
#print axioms modes_transition
#print axioms finish_total
#print axioms utf8_incomplete
#print axioms mpint_zero_rejected
#print axioms mpint_empty_accepted
#print axioms mpint_sign_rejected
#print axioms name_boundary
#print axioms content_total
#print axioms string_byte_total
#print axioms positive_completion
#print axioms share_completion
#print axioms modes_completion

end SshProofs
