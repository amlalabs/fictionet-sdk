import FictionetDnsDhcp

open Aeneas Aeneas.Std Result
open fictionet_dns_dhcp

namespace DnsDhcp

noncomputable section

private theorem returned {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ value, m = ok value ∧ P value := by
  cases m <;> simp_all

/-- RFC 2132 sections 2, 3.2 and 9.6: an option stream finishes exactly
when its last value is complete, End was received, and the concatenated
message type has one octet. This describes every internal option state. -/
theorem options_end_iff (s : dhcp.Options) :
    dhcp.Options.end s = ok (core.result.Result.Ok ()) ↔
      s.left = 0#u8 ∧ s.length_next = false ∧ s.ended = true ∧ s.type_length = 1#u8 := by
  simp only [dhcp.Options.end]
  split_ifs <;> simp_all
  scalar_tac

/-- RFC 2132 section 3.1: Pad consumes one octet and leaves an option
boundary unchanged, including the accumulated message type length. -/
theorem options_pad (s : dhcp.Options) (boundary : s.left = 0#u8)
    (no_length : s.length_next = false) :
    dhcp.Options.push s dhcp.opt.PAD = ok (core.result.Result.Ok (), s) := by
  by_cases ended : s.ended = true
  · simp [dhcp.Options.push, ended]
  · simp [dhcp.Options.push, dhcp.opt.PAD, boundary, no_length, ended]
    split
    · rfl
    · exfalso; rename_i h; revert h; decide
    · exfalso; rename_i h _; exact h rfl

/-- RFC 2132 section 3.2: End at an option boundary finishes the stream
without changing the preceding option information. -/
theorem options_end_marker (s : dhcp.Options) (boundary : s.left = 0#u8)
    (no_length : s.length_next = false) (not_ended : s.ended = false) :
    dhcp.Options.push s 255#u8 =
      ok (core.result.Result.Ok (), { s with ended := true }) := by
  simp [dhcp.Options.push, boundary, no_length, not_ended]
  split
  · exfalso; rename_i h; revert h; decide
  · rfl
  · exfalso; rename_i _ h; exact h rfl

/-- RFC 2132 section 3.2: after End, Pad is accepted and every other
octet is rejected. The RFC says subsequent octets should be Pad; the
rejection of other octets is this implementation's stricter policy. -/
theorem options_after_end (s : dhcp.Options) (byte : U8) (ended : s.ended = true) :
    dhcp.Options.push s byte =
      ok (if byte = dhcp.opt.PAD then core.result.Result.Ok ()
          else core.result.Result.Err dhcp.Error.Padding, s) := by
  simp only [dhcp.Options.push, ended, ite_true]
  split <;> rfl

/-- RFC 2132 section 2: ordinary option codes enter a length state,
without inspecting or discarding unknown option codes. -/
theorem options_code (s : dhcp.Options) (byte : U8)
    (boundary : s.left = 0#u8) (no_length : s.length_next = false)
    (not_ended : s.ended = false) (not_pad : byte ≠ 0#u8) (not_end : byte ≠ 255#u8) :
    dhcp.Options.push s byte =
      ok (core.result.Result.Ok (), { s with code := byte, length_next := true }) := by
  simp [dhcp.Options.push, boundary, no_length, not_ended]
  split
  · exact False.elim (not_pad rfl)
  · exact False.elim (not_end rfl)
  · rfl

section Ranges

-- Aeneas leaves the standard library range test opaque. Its rule is an
-- explicit hypothesis, shared by DHCP message types and UTF eight bounds.
variable (ranges : ∀ (low high byte : U8),
  fictionet_dns_dhcp.core.ops.range.RangeInclusive.contains
    core.cmp.PartialOrdU8 core.cmp.PartialOrdU8 core.cmp.PartialOrdU8
    ⟨low, high, false⟩ byte = ok (decide (low.val ≤ byte.val ∧ byte.val ≤ high.val)))

include ranges

/-- Every DHCP option byte returns either success or a protocol error,
for every internal state, assuming the standard library range rule. -/
theorem options_byte_total (s : dhcp.Options) (byte : U8) :
    ∃ r s1, dhcp.Options.push s byte = ok (r, s1) := by
  unfold dhcp.Options.push
  cases U8.checked_add s.type_length byte <;>
    simp only [lift, bind_ok, bind_tc_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,
      core.ops.range.RangeInclusive.new, ranges]
  all_goals repeat' (first | exact ⟨_, _, rfl⟩ | split)

set_option backward.split false in
/-- RFC 8914 section 2 and RFC 3629 section 4: each EDE byte returns
without panic, including invalid UTF eight, length overflow and arbitrary
internal states. A byte leaves publication and completion to the driver. -/
theorem ede_byte_total (s : dns_options.ReadEde) (byte : U8) :
    ∃ r s1, dns_options.ReadEde.byte s byte = ok (r, s1) ∧
      s1.done = s.done ∧ s1.out = s.out := by
  by_cases hh : s.have < 2#u8
  · rw [dns_options.ReadEde.byte, ite_eq_left hh]
    obtain ⟨up, hup, _, _⟩ := returned
      (U16.ShiftLeft_IScalar_spec s.code 8#i32 (by simp) (by simp))
    simp only [hup, bind_ok, lift]
    exact ⟨_, _, rfl, rfl, rfl⟩
  · rw [dns_options.ReadEde.byte, ite_eq_right hh]
    cases Usize.checked_add s.text 1#usize <;>
      simp only [lift, bind_ok, bind_tc_ok, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,
        core.ops.range.RangeInclusive.new, ranges]
    all_goals repeat' (first | exact ⟨_, _, rfl, rfl, rfl⟩ | split)

/-- RFC 2132 section 9.6: the message type octet accepts the defined
values one through eight and rejects every other value. -/
theorem options_type_value (s : dhcp.Options) (byte : U8)
    (reading : s.ended = false) (value_next : s.length_next = false)
    (pending : s.left ≠ 0#u8) (message_type : s.code = dhcp.opt.MESSAGE_TYPE) :
    dhcp.Options.push s byte = ok
      ((if 1 ≤ byte.val ∧ byte.val ≤ 8 then core.result.Result.Ok ()
        else core.result.Result.Err dhcp.Error.MessageType),
       { s with left := core.num.U8.saturating_sub s.left 1#u8 }) := by
  by_cases valid : 1 ≤ byte.val ∧ byte.val ≤ 8 <;>
    simp [dhcp.Options.push, reading, value_next, pending, message_type,
      lift, core.ops.range.RangeInclusive.new, ranges, dhcp.DISCOVER, dhcp.INFORM, valid]

/-- RFC 8914 section 2 and RFC 3629 section 4: a continuation byte is
accepted exactly within the stored bounds. Acceptance consumes one
continuation and resets the remaining bounds to the ordinary tail range. -/
theorem ede_continuation (s : dns_options.ReadEde) (byte : U8) (next : Usize)
    (code_complete : ¬ s.have < 2#u8) (pending : s.left ≠ 0#u8)
    (fits : Usize.checked_add s.text 1#usize = some next)
    (length_ok : ¬ next > core.num.Usize.saturating_sub
      (core.convert.num.FromUsizeU16.from core.num.U16.MAX) 2#usize) :
    ∃ r s1, dns_options.ReadEde.byte s byte = ok (r, s1) ∧
      (r = core.result.Result.Ok () ↔ s.low.val ≤ byte.val ∧ byte.val ≤ s.high.val) ∧
      (r = core.result.Result.Ok () →
        s1.left = core.num.U8.saturating_sub s.left 1#u8 ∧
        s1.low = 128#u8 ∧ s1.high = 191#u8) := by
  rw [dns_options.ReadEde.byte, ite_eq_right code_complete]
  simp only [fits, lift, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp [length_ok, pending, core.ops.range.RangeInclusive.new, ranges]
  split <;> exact ⟨_, _, rfl, by simp_all, by simp_all⟩

end Ranges

/-- RFC 8914 section 2 and RFC 3629 section 4: every ASCII octet,
including NUL, extends complete text without changing the error code. -/
theorem ede_ascii (s : dns_options.ReadEde) (byte : U8) (next : Usize)
    (code_complete : ¬ s.have < 2#u8) (no_tail : s.left = 0#u8)
    (fits : Usize.checked_add s.text 1#usize = some next)
    (length_ok : ¬ next > core.num.Usize.saturating_sub
      (core.convert.num.FromUsizeU16.from core.num.U16.MAX) 2#usize)
    (ascii : byte ≤ 127#u8) :
    dns_options.ReadEde.byte s byte =
      ok (core.result.Result.Ok (), { s with text := next }) := by
  have lower : 0#u8 ≤ byte := by scalar_tac
  rw [dns_options.ReadEde.byte, ite_eq_right code_complete]
  simp [fits, lift, core.result.Result.Insts.CoreOpsTry.branch,
    no_tail, lower, ascii]
  scalar_tac

set_option backward.split false in
/-- RFC 8914 section 2 and RFC 3629 sections 3 and 4: continuation
octets used as leaders, overlong two octet leaders, and octets above the
Unicode maximum's leader are rejected at a character boundary. -/
theorem ede_bad_start (s : dns_options.ReadEde) (byte : U8) (next : Usize)
    (code_complete : ¬ s.have < 2#u8) (no_tail : s.left = 0#u8)
    (fits : Usize.checked_add s.text 1#usize = some next)
    (length_ok : ¬ next > core.num.Usize.saturating_sub
      (core.convert.num.FromUsizeU16.from core.num.U16.MAX) 2#usize)
    (invalid : (128 ≤ byte.val ∧ byte.val < 194) ∨ 244 < byte.val) :
    dns_options.ReadEde.byte s byte =
      ok (core.result.Result.Err dns_options.Error.Text, { s with text := next }) := by
  rw [dns_options.ReadEde.byte, ite_eq_right code_complete]
  simp only [fits, lift, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch]
  rw [ite_eq_right length_ok]
  simp only [no_tail, bne_self_eq_false, Bool.false_eq_true, ite_false]
  repeat' (first | rfl | (exfalso; scalar_tac) | split)
  all_goals exfalso; revert invalid; decide

/-- RFC 8914 section 2: completion publishes the accumulated code and a
text span beginning after its two octets, including empty text. -/
theorem ede_end_value (s : dns_options.ReadEde) (endpoint : Usize)
    (reading : s.done = false) (code_complete : ¬ s.have < 2#u8)
    (text_complete : s.left = 0#u8)
    (fits : Usize.checked_add s.text 2#usize = some endpoint) :
    dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end s =
      ok (core.result.Result.Ok (), { s with
        done := true
        out := some (core.result.Result.Ok (fictionet_codec.parse.Fed.Last
          ⟨s.code, ⟨2#usize, endpoint⟩⟩)) }) := by
  have nonempty : s.have ≠ 0#u8 := by scalar_tac
  simp [dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end,
    reading, nonempty, code_complete, text_complete, fits, lift,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- RFC 8914 section 2 and RFC 3629 section 4: a text boundary with a
pending UTF eight continuation is rejected, rather than published. -/
theorem ede_end_truncated_text (s : dns_options.ReadEde)
    (reading : s.done = false) (code_complete : ¬ s.have < 2#u8)
    (pending : s.left ≠ 0#u8) :
    dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end s =
      ok (core.result.Result.Err dns_options.Error.Text, { s with done := true }) := by
  have nonempty : s.have ≠ 0#u8 := by scalar_tac
  simp [dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end,
    reading, nonempty, code_complete, pending]

/-- RFC 8914 section 2: a single code octet at the boundary is a cut
field, and cannot publish an EDE value. -/
theorem ede_end_truncated_code (s : dns_options.ReadEde)
    (reading : s.done = false) (one_octet : s.have = 1#u8) :
    dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end s =
      ok (core.result.Result.Err (.Shape fictionet_codec.error.Flaw.Cut),
        { s with done := true }) := by
  simp [dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end,
    reading, one_octet,
    dns_options.Error.Insts.CoreConvertFromFlaw.from]

/-- Completing any EDE state returns success or a protocol error,
including arithmetic overflow and partial fields. -/
theorem ede_end_total (s : dns_options.ReadEde) :
    ∃ r s1, dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end s = ok (r, s1) := by
  unfold dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end
  cases Usize.checked_add s.text 2#usize <;>
    simp only [lift, bind_ok, bind_tc_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.convert.IntoFrom.into,
      dns_options.Error.Insts.CoreConvertFromFlaw.from]
  all_goals repeat' (first | exact ⟨_, _, rfl⟩ | split)

private def byteSource : fictionet_core.Source (List U8) U8 where
  next
    | [] => ok (none, [])
    | byte :: rest => ok (some byte, rest)

-- This list recursion is a proof model. Its connection to the translated
-- machine is proved below; all byte decisions call the translated code.
private def feedEde : List U8 → dns_options.ReadEde → Result dns_options.ReadEde
  | [], s => ok s
  | byte :: rest, s => do
    if s.done then ok s
    else
      let (r, s1) ← dns_options.ReadEde.byte s byte
      match r with
      | .Ok _ => feedEde rest s1
      | .Err error => ok { s1 with done := true, out := some (.Err error) }

private theorem feedEde_done (bytes : List U8) (s : dns_options.ReadEde)
    (done : s.done = true) : feedEde bytes s = ok s := by
  cases bytes <;> simp [feedEde, done]

section Cutting

variable (ranges : ∀ (low high byte : U8),
  fictionet_dns_dhcp.core.ops.range.RangeInclusive.contains
    core.cmp.PartialOrdU8 core.cmp.PartialOrdU8 core.cmp.PartialOrdU8
    ⟨low, high, false⟩ byte = ok (decide (low.val ≤ byte.val ∧ byte.val ≤ high.val)))

include ranges

open dns_options.ReadEde.Insts.Fictionet_coreSMU8 (step step_loop)

omit ranges in
private theorem ede_loop_cons (byte : U8) (rest : List U8)
    (s : dns_options.ReadEde) (did : Bool) :
    step_loop byteSource (byte :: rest) s did = (do
      let (r, s1) ← dns_options.ReadEde.byte s byte
      match r with
      | .Ok _ => step_loop byteSource rest s1 true
      | .Err error => ok ({ s1 with done := true, out := some (.Err error) }, rest, true)) := by
  rw [step_loop]
  simp only [byteSource, bind_ok]
  rfl

private theorem ede_loop_total (bytes : List U8) (s : dns_options.ReadEde) (did : Bool) :
    ∃ s1 rest did1, step_loop byteSource bytes s did = ok (s1, rest, did1) := by
  induction bytes generalizing s did with
  | nil =>
    rw [step_loop]
    exact ⟨s, [], did, by simp [byteSource]⟩
  | cons byte rest ih =>
    obtain ⟨r, s1, hb, _, _⟩ := ede_byte_total ranges s byte
    rw [ede_loop_cons, hb]
    simp only [bind_ok]
    cases r with
    | Ok value => exact ih s1 true
    | Err error => exact ⟨_, _, _, rfl⟩

private theorem ede_loop_feed (bytes : List U8) (s : dns_options.ReadEde) (did : Bool)
    (reading : s.done = false) :
    (do let (s1, _, _) ← step_loop byteSource bytes s did; ok s1) = feedEde bytes s := by
  induction bytes generalizing s did with
  | nil => rw [step_loop]; simp [byteSource, feedEde]
  | cons byte rest ih =>
    obtain ⟨r, s1, hb, hd, _⟩ := ede_byte_total ranges s byte
    rw [ede_loop_cons, feedEde]
    simp only [reading, Bool.false_eq_true, ite_false]
    simp only [hb, bind_ok]
    cases r with
    | Ok value => exact ih s1 true (hd.trans reading)
    | Err error =>
      change Std.bind (ok ({ s1 with done := true, out := some (.Err error) }, rest, true))
        (fun result => ok result.1) = ok _
      rw [bind_ok]

private def runEde (s : dns_options.ReadEde) (bytes : List U8) (now : U64) := do
  let (_, s1, _) ← step byteSource s now bytes
  ok s1

private theorem ede_run_feed (s : dns_options.ReadEde) (bytes : List U8) (now : U64) :
    runEde s bytes now = feedEde bytes s := by
  by_cases done : s.done = true
  · simp [runEde, step, done, feedEde_done bytes s done]
  · have reading : s.done = false := by simpa using done
    obtain ⟨s1, rest, did, hloop⟩ := ede_loop_total ranges bytes s false
    have hfeed := ede_loop_feed ranges bytes s false reading
    rw [hloop] at hfeed
    simp only [bind_ok] at hfeed
    unfold runEde step
    simp only [reading, Bool.false_eq_true, ite_false, hloop, bind_ok]
    cases did <;> simpa using hfeed

private theorem ede_feed_append (first second : List U8) (s : dns_options.ReadEde) :
    feedEde (first ++ second) s =
      (do let s1 ← feedEde first s; feedEde second s1) := by
  induction first generalizing s with
  | nil => simp [feedEde]
  | cons byte rest ih =>
    by_cases done : s.done = true
    · simp [feedEde_done, done]
    · obtain ⟨r, s1, hb, _, _⟩ := ede_byte_total ranges s byte
      simp only [List.cons_append, feedEde, done, hb, bind_ok]
      cases r with
      | Ok value => exact ih s1
      | Err error => simp [feedEde_done]

/-- RFC 8914 section 2: any two chunks give the same complete EDE state
as their concatenation, including the accumulated code, text length and
pending error. The transport boundary is supplied only after both chunks.
The source here yields each chunk's bytes once, in order, then None. -/
theorem ede_cut (s : dns_options.ReadEde) (first second : List U8) (now : U64) :
    runEde s (first ++ second) now =
      (do let s1 ← runEde s first now; runEde s1 second now) := by
  simp_rw [ede_run_feed ranges]
  exact ede_feed_append ranges first second s

/-- RFC 8914 section 2: placing the transport boundary after the two
chunks yields exactly the same publication, including its code and text
span, or the same boundary error, as placing it after their concatenation. -/
theorem ede_cut_values (s : dns_options.ReadEde) (first second : List U8) (now : U64) :
    (do let s1 ← runEde s (first ++ second) now
        dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end s1) =
      (do let s1 ← runEde s first now
          let s2 ← runEde s1 second now
          dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end s2) := by
  rw [ede_cut ranges]
  exact Std.bind_assoc _ _ _

/-- The real EDE driver returns on every finite chunk, even when a byte
is invalid or the internal state was not made by the constructor. -/
theorem ede_step_total (s : dns_options.ReadEde) (bytes : List U8) (now : U64) :
    ∃ wake s1 rest, step byteSource s now bytes = ok (wake, s1, rest) := by
  by_cases done : s.done = true
  · exact ⟨none, s, bytes, by simp [step, done]⟩
  · obtain ⟨s1, rest, did, hloop⟩ := ede_loop_total ranges bytes s false
    simp only [step, done, hloop, bind_ok]
    cases did <;> exact ⟨_, _, _, rfl⟩

end Cutting

#print axioms options_byte_total
#print axioms options_type_value
#print axioms ede_byte_total
#print axioms ede_continuation
#print axioms ede_ascii
#print axioms ede_bad_start
#print axioms ede_end_value
#print axioms ede_end_truncated_text
#print axioms ede_end_truncated_code
#print axioms ede_end_total
#print axioms ede_cut
#print axioms ede_cut_values
#print axioms ede_step_total
#print axioms options_end_iff
#print axioms options_pad
#print axioms options_end_marker
#print axioms options_after_end
#print axioms options_code

end

end DnsDhcp
