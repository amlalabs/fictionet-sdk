import FictionetProtoDhcp
import FictionetProtoDns
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp fictionet_proto_dns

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

/-- Every DHCP option byte returns either success or a protocol error,
for every internal state. -/
theorem options_byte_total (s : dhcp.Options) (byte : U8) :
    ∃ r s1, dhcp.Options.push s byte = ok (r, s1) := by
  unfold dhcp.Options.push
  cases U8.checked_add s.type_length byte <;>
    simp only [lift, bind_ok, bind_tc_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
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
        core.convert.FromSame.from]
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
  simp [dhcp.Options.push, reading, value_next, pending, message_type,
    lift, dhcp.DISCOVER, dhcp.INFORM]
  split_ifs <;> simp_all
  omega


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
  ready := fictionet_core.Source.ready.default U8
  skip := fictionet_core.Source.skip.default U8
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

open dns_options.ReadEde.Insts.Fictionet_coreSMU8 (step step_loop)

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
    obtain ⟨r, s1, hb, _, _⟩ := ede_byte_total s byte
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
    obtain ⟨r, s1, hb, hd, _⟩ := ede_byte_total s byte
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
    obtain ⟨s1, rest, did, hloop⟩ := ede_loop_total bytes s false
    have hfeed := ede_loop_feed bytes s false reading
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
    · obtain ⟨r, s1, hb, _, _⟩ := ede_byte_total s byte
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
  simp_rw [ede_run_feed]
  exact ede_feed_append first second s


/-- The real EDE driver returns on every finite chunk, even when a byte
is invalid or the internal state was not made by the constructor. -/
theorem ede_step_total (s : dns_options.ReadEde) (bytes : List U8) (now : U64) :
    ∃ wake s1 rest, step byteSource s now bytes = ok (wake, s1, rest) := by
  by_cases done : s.done = true
  · exact ⟨none, s, bytes, by simp [step, done]⟩
  · obtain ⟨s1, rest, did, hloop⟩ := ede_loop_total bytes s false
    simp only [step, done, hloop, bind_ok]
    cases did <;> exact ⟨_, _, _, rfl⟩

end Cutting

namespace EdeSpec

/-- RFC 3629 section 4: the remaining octets of one UTF eight character.
Each pair is an inclusive octet range in the RFC grammar. -/
def continuation (byte : Nat) : Option (List (Nat × Nat)) :=
  if byte ≤ 127 then some []
  else if 194 ≤ byte ∧ byte ≤ 223 then some [(128, 191)]
  else if byte = 224 then some [(160, 191), (128, 191)]
  else if (225 ≤ byte ∧ byte ≤ 236) ∨ (238 ≤ byte ∧ byte ≤ 239) then
    some [(128, 191), (128, 191)]
  else if byte = 237 then some [(128, 159), (128, 191)]
  else if byte = 240 then some [(144, 191), (128, 191), (128, 191)]
  else if 241 ≤ byte ∧ byte ≤ 243 then some [(128, 191), (128, 191), (128, 191)]
  else if byte = 244 then some [(128, 143), (128, 191), (128, 191)]
  else none

/-- RFC 3629 section 4: an octet consumes the next grammar range or
starts a new character. This definition does not call the Rust parser. -/
def octet (ranges : List (Nat × Nat)) (byte : Nat) :
    Option (List (Nat × Nat)) :=
  match ranges with
  | [] => continuation byte
  | (low, high) :: rest => if low ≤ byte ∧ byte ≤ high then some rest else none

/-- RFC 8914 section 2: text is bounded by the option length. The named
limit counts text octets, excluding the two octets of INFO CODE. A limit
error takes precedence only once that boundary is actually crossed. -/
def text (limit used : Nat) (ranges : List (Nat × Nat)) :
    List U8 → Except dns_options.Error Nat
  | [] => if ranges = [] then .ok used else .error .Text
  | byte :: rest =>
    if used ≥ limit then .error .Length
    else match octet ranges byte.val with
      | none => .error .Text
      | some next => text limit (used + 1) next rest

/-- RFC 8914 section 2: INFO CODE is two octets in network order and
EXTRA TEXT is the remainder, with the UTF eight grammar above. Values
are the code and the single text span. -/
def message (limit : Nat) : List U8 → Except dns_options.Error (Option (Nat × Nat × Nat))
  | [] => .error (.Shape fictionet_codec.error.Flaw.Cut)
  | [_] => .error (.Shape fictionet_codec.error.Flaw.Cut)
  | high :: low :: bytes => do
    let count ← text limit 0 [] bytes
    pure (some (high.val * 256 + low.val, 2, count + 2))

/-- RFC 8914 section 2: the encoding is the high and low octets of
INFO CODE followed by the text, without a terminator or stored length. -/
def encoding (code : U16) (bytes : List U8) : List U8 :=
  (⟨(code.bv >>> 8).setWidth 8⟩ : U8) :: (⟨code.bv.setWidth 8⟩ : U8) :: bytes

/-- Every successful grammar derivation consumes every text octet once. -/
theorem text_count (bytes : List U8) (limit used : Nat) (pending : List (Nat × Nat))
    (count : Nat) (accepted : text limit used pending bytes = .ok count) :
    count = used + bytes.length := by
  induction bytes generalizing used pending with
  | nil =>
    simp only [text] at accepted
    split at accepted <;> simp_all
  | cons byte rest ih =>
    simp only [text] at accepted
    split at accepted
    · simp at accepted
    · cases ho : octet pending byte.val with
      | none => simp [ho] at accepted
      | some next =>
        simp only [ho] at accepted
        have h := ih (used + 1) next accepted
        simp only [List.length_cons]
        omega

/-- For every numeric code and text admitted by the RFC grammar and
the length parameter, the specification's encoding parses back to that
code and to a text span covering exactly the encoded text. -/
theorem round_trip (code : U16) (bytes : List U8) (limit count : Nat)
    (valid : text limit 0 [] bytes = .ok count) :
    message limit (encoding code bytes) = .ok (some (code.val, 2, bytes.length + 2)) := by
  have splitCode : code.bv = ((code.bv >>> 8).setWidth 8) ++ (code.bv.setWidth 8) := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    interval_cases i <;>
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] <;> simp
  have value : code.val =
      ((code.bv >>> 8).setWidth 8).toNat * 256 + (code.bv.setWidth 8).toNat := by
    calc
      code.val = (((code.bv >>> 8).setWidth 8) ++ (code.bv.setWidth 8)).toNat :=
        congrArg BitVec.toNat splitCode
      _ = _ := BitVec.toNat_append_eq_mul_add _ _
  have span := text_count bytes limit 0 [] count valid
  simp only [encoding, message, valid]
  change Except.ok (some (((code.bv >>> 8).setWidth 8).toNat * 256 +
    (code.bv.setWidth 8).toNat, 2, count + 2)) = _
  rw [← value, span]
  simp only [Nat.zero_add]

end EdeSpec

section Grammar

private def ranges (s : dns_options.ReadEde) : List (Nat × Nat) :=
  if s.left.val = 0 then []
  else (s.low.val, s.high.val) :: List.replicate (s.left.val - 1) (128, 191)

private def textState (s : dns_options.ReadEde) : Prop :=
  s.have = 2#u8 ∧ s.text.val ≤ 65533 ∧
  (s.left = 0#u8 → s.low = 128#u8 ∧ s.high = 191#u8)

private theorem usize_add_one (s : Usize) (h : s.val ≤ 65533) :
    ∃ next, Usize.checked_add s 1#usize = some next ∧ next.val = s.val + 1 := by
  have bound : s.val + 1 ≤ Usize.max := by scalar_tac
  have add := Usize.checked_add_bv_spec s 1#usize
  cases hnext : Usize.checked_add s 1#usize with
  | none => simp only [hnext] at add; scalar_tac
  | some next =>
    simp only [hnext] at add
    exact ⟨next, rfl, by simpa using add.2.1⟩

private theorem ranges_sub (s : dns_options.ReadEde) (pending : s.left ≠ 0#u8) :
    ranges { s with left := core.num.U8.saturating_sub s.left 1#u8, low := 128#u8, high := 191#u8 } =
      List.replicate (s.left.val - 1) (128, 191) := by
  have hv : (core.num.U8.saturating_sub s.left 1#u8).val = s.left.val - 1 := by
    simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    scalar_tac
  simp only [ranges, hv]
  split
  · simp_all
  · rw [show s.left.val - 1 = (s.left.val - 1 - 1) + 1 by omega,
      List.replicate_succ]
    simp

private theorem wireLimit : core.num.Usize.saturating_sub
    (core.convert.num.FromUsizeU16.from core.num.U16.MAX) 2#usize = 65533#usize := by
  apply UScalar.eq_of_val_eq
  change (max 0 ((core.convert.num.FromUsizeU16.from core.num.U16.MAX).val - 2)) %
    2 ^ UScalarTy.Usize.numBits = 65533
  rw [core.convert.num.FromUsizeU16.from_val_eq]
  cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, U16.rMax, *]

set_option maxHeartbeats 2000000 in
private theorem leader (s : dns_options.ReadEde) (byte : U8) (next : Usize)
    (state : textState s) (boundary : s.left = 0#u8)
    (fits : Usize.checked_add s.text 1#usize = some next)
    (size : next.val ≤ 65533) :
    ∃ r s1, dns_options.ReadEde.byte s byte = ok (r, s1) ∧
      s1.code = s.code ∧ s1.have = s.have ∧
      (match EdeSpec.continuation byte.val with
       | none => r = .Err .Text
       | some pending => r = .Ok () ∧ textState s1 ∧ ranges s1 = pending ∧ s1.text = next) := by
  obtain ⟨hhave, _, bounds⟩ := state
  obtain ⟨low, high⟩ := bounds boundary
  have lower : 0#u8 ≤ byte := by scalar_tac
  have limit : ¬ next > core.num.Usize.saturating_sub
      (core.convert.num.FromUsizeU16.from core.num.U16.MAX) 2#usize := by
    rw [wireLimit]
    scalar_tac
  obtain ⟨r, s1, hb, _, _⟩ := ede_byte_total s byte
  refine ⟨r, s1, hb, ?_⟩
  rw [dns_options.ReadEde.byte, ite_eq_right (by rw [hhave]; decide)] at hb
  simp only [fits, lift, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch] at hb
  simp only [limit, ite_false, boundary, bne_self_eq_false, Bool.false_eq_true,
    lower, ite_true] at hb
  repeat' split at hb
  all_goals simp only [ok.injEq, Prod.mk.injEq] at hb
  all_goals obtain ⟨rfl, rfl⟩ := hb
  all_goals try (exfalso; scalar_tac)
  all_goals simp only [textState, ranges, hhave, low, high]
  all_goals scalar_tac_preprocess
  all_goals try simp only [show (224#8#uscalar : U8).val = 224 from rfl,
    show (237#8#uscalar : U8).val = 237 from rfl,
    show (240#8#uscalar : U8).val = 240 from rfl,
    show (244#8#uscalar : U8).val = 244 from rfl] at *
  all_goals simp_all [EdeSpec.continuation]
  all_goals first | scalar_tac | (split_ifs <;> simp_all <;> scalar_tac)

private theorem text_octet (s : dns_options.ReadEde) (byte : U8) (next : Usize)
    (state : textState s) (fits : Usize.checked_add s.text 1#usize = some next)
    (size : next.val ≤ 65533) :
    ∃ r s1, dns_options.ReadEde.byte s byte = ok (r, s1) ∧
      s1.code = s.code ∧ s1.have = s.have ∧
      (match EdeSpec.octet (ranges s) byte.val with
       | none => r = .Err .Text
       | some pending => r = .Ok () ∧ textState s1 ∧ ranges s1 = pending ∧ s1.text = next) := by
  by_cases boundary : s.left = 0#u8
  · simpa [EdeSpec.octet, ranges, boundary] using leader s byte next state boundary fits size
  · obtain ⟨hhave, _, _⟩ := state
    have nonzero : s.left.val ≠ 0 := by scalar_tac
    have limit : ¬ next > 65533#usize := by scalar_tac
    rw [dns_options.ReadEde.byte, ite_eq_right (by rw [hhave]; decide)]
    simp only [fits, lift, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, wireLimit, limit, ite_false,
      boundary, bne_iff_ne, ne_eq, not_false_eq_true, ite_true]
    by_cases below : byte < s.low
    · simp only [below, ite_true]
      refine ⟨_, _, rfl, rfl, rfl, ?_⟩
      simp [ranges, nonzero, EdeSpec.octet, show ¬ s.low.val ≤ byte.val by scalar_tac]
    · simp only [below, ite_false]
      by_cases above : byte > s.high
      · simp only [above, ite_true]
        refine ⟨_, _, rfl, rfl, rfl, ?_⟩
        simp [ranges, nonzero, EdeSpec.octet, show ¬ byte.val ≤ s.high.val by scalar_tac]
      · simp only [above, ite_false]
        refine ⟨_, _, rfl, rfl, rfl, ?_⟩
        have accepted : s.low.val ≤ byte.val ∧ byte.val ≤ s.high.val := by scalar_tac
        simp only [ranges, nonzero, ite_false, EdeSpec.octet, accepted]
        refine ⟨trivial, ⟨hhave, size, by simp⟩, ?_, trivial⟩
        simpa only [ranges] using ranges_sub s boundary

private def publication (s : dns_options.ReadEde) :
    Except dns_options.Error (Option (Nat × Nat × Nat)) :=
  match s.out with
  | none => .ok none
  | some (.Err error) => .error error
  | some (.Ok (.More value)) | some (.Ok (.Last value)) =>
    .ok (some (value.code.val, value.text.start.val, value.text.end.val))

private def finish (s : dns_options.ReadEde) :
    Result (Except dns_options.Error (Option (Nat × Nat × Nat))) := do
  let (r, s1) ← dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end s
  match r with
  | .Err error => ok (.error error)
  | .Ok _ => ok (publication s1)

private theorem finish_error (s : dns_options.ReadEde) (error : dns_options.Error) :
    finish { s with done := true, out := some (.Err error) } = ok (.error error) := by
  simp [finish, dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end, publication]

private theorem finish_text (s : dns_options.ReadEde) (state : textState s)
    (reading : s.done = false) :
    finish s = ok ((EdeSpec.text 65533 s.text.val (ranges s) []).map
      (fun count => some (s.code.val, 2, count + 2))) := by
  obtain ⟨hhave, size, _⟩ := state
  have complete : ¬ s.have < 2#u8 := by rw [hhave]; decide
  by_cases boundary : s.left = 0#u8
  · have hsum := Usize.checked_add_bv_spec s.text 2#usize
    cases heq : Usize.checked_add s.text 2#usize with
    | none => simp only [heq] at hsum; scalar_tac
    | some endpoint =>
      simp only [heq] at hsum
      have span : endpoint.val = s.text.val + 2 := by simpa using hsum.2.1
      simp [finish, dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end,
        reading, complete, boundary, heq, lift,
        core.result.Result.Insts.CoreOpsTry.branch, publication, ranges, EdeSpec.text, span, Except.map]
  · have nonzero : s.left.val ≠ 0 := by scalar_tac
    simp [finish, dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end,
      reading, complete, boundary, ranges, nonzero, EdeSpec.text, Except.map]

private theorem text_limit (s : dns_options.ReadEde) (byte : U8)
    (hhave : s.have = 2#u8) (full : s.text.val = 65533) :
    ∃ s1, dns_options.ReadEde.byte s byte = ok (.Err .Length, s1) := by
  obtain ⟨next, fits, span⟩ := usize_add_one s.text (by omega)
  have over : next > 65533#usize := by scalar_tac
  refine ⟨{ s with text := next }, ?_⟩
  rw [dns_options.ReadEde.byte, ite_eq_right (by rw [hhave]; decide)]
  simp only [fits, lift, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, wireLimit]
  rw [ite_eq_left over]

private theorem text_refinement (bytes : List U8) (s : dns_options.ReadEde)
    (state : textState s) (reading : s.done = false) :
    (do let s1 ← feedEde bytes s; finish s1) =
      ok ((EdeSpec.text 65533 s.text.val (ranges s) bytes).map
        (fun count => some (s.code.val, 2, count + 2))) := by
  induction bytes generalizing s with
  | nil => simpa [feedEde] using finish_text s state reading
  | cons byte rest ih =>
    have ⟨hhave, size, _⟩ := state
    by_cases full : s.text.val ≥ 65533
    · obtain ⟨s1, hb⟩ := text_limit s byte hhave (by omega)
      simp [feedEde, reading, hb, finish_error, EdeSpec.text, full, Except.map]
    · obtain ⟨next, fits, span⟩ := usize_add_one s.text size
      obtain ⟨r, s1, hb, code, _, rule⟩ := text_octet s byte next state fits (by omega)
      obtain ⟨_, _, hb1, done, _⟩ := ede_byte_total s byte
      rw [hb] at hb1
      simp only [ok.injEq, Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl⟩ := hb1
      cases ho : EdeSpec.octet (ranges s) byte.val with
      | none =>
        simp only [ho] at rule
        subst r
        simp [feedEde, reading, hb, finish_error, EdeSpec.text, full, ho, Except.map]
      | some pending =>
        simp only [ho] at rule
        obtain ⟨rfl, state1, ranges1, text1⟩ := rule
        simp only [feedEde, reading, Bool.false_eq_true, ite_false, hb, bind_ok]
        change (do let s2 ← feedEde rest s1; finish s2) = _
        apply Eq.trans (ih s1 state1 (done.trans reading))
        simp [EdeSpec.text, full, ho, code, ranges1, text1, span]

private def initial : dns_options.ReadEde :=
  ⟨0#u16, 0#u8, 0#usize, 0#u8, 128#u8, 191#u8, false, none⟩

private theorem shift_eight (word : U16) :
    word <<< 8#i32 = ok (⟨word.bv <<< 8⟩ : U16) := by
  change UScalar.shiftLeft_IScalar word 8#i32 = _
  simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, IScalar.toNat]

private theorem first_code (high : U8) :
    dns_options.ReadEde.byte initial high = ok (.Ok (),
      { initial with code := core.convert.num.FromU16U8.from high, «have» := 1#u8 }) := by
  simp [dns_options.ReadEde.byte, initial, shift_eight, lift]
  constructor
  · apply UScalar.eq_of_val_eq
    change (0#16 ||| (core.convert.num.FromU16U8.from high).bv).toNat = _
    simp
    scalar_tac
  · simp [core.num.U8.saturating_add, UScalar.saturating_add, U8.max, U8.numBits]
    rfl

private theorem second_code (high low : U8) :
    dns_options.ReadEde.byte
      { initial with code := core.convert.num.FromU16U8.from high, «have» := 1#u8 } low =
      ok (.Ok (), { initial with code := (⟨high.bv ++ low.bv⟩ : U16), «have» := 2#u8 }) := by
  have assembled : ((⟨(core.convert.num.FromU16U8.from high).bv <<< 8⟩ : U16) |||
      core.convert.num.FromU16U8.from low) = (⟨high.bv ++ low.bv⟩ : U16) := by
    apply UScalar.eq_of_val_eq
    change (high.bv.setWidth 16 <<< 8 ||| low.bv.setWidth 16).toNat = (high.bv ++ low.bv).toNat
    congr 1
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    interval_cases i <;>
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_or] <;> simp
  simp [dns_options.ReadEde.byte, initial, shift_eight, lift]
  exact ⟨assembled, by
    simp [core.num.U8.saturating_add, UScalar.saturating_add, U8.max, U8.numBits]
    rfl⟩

/-- RFC 8914 section 2 and RFC 3629 section 4: for every finite EDE
input, the translated parser gives exactly the grammar's code and text
span, or exactly its error, including malformed text and partial fields. -/
theorem ede_refinement (bytes : List U8) (now : U64) :
    (do let s ← dns_options.Ede.parser
        let s1 ← runEde s bytes now
        finish s1) = ok (EdeSpec.message 65533 bytes) := by
  have hp : dns_options.Ede.parser = ok initial := rfl
  simp only [hp, bind_ok]
  rw [ede_run_feed]
  cases bytes with
  | nil => simp [feedEde, finish, initial, publication,
      dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end, EdeSpec.message,
      dns_options.Error.Insts.CoreConvertFromFlaw.from]
  | cons high rest =>
    simp only [feedEde, show initial.done = false from rfl,
      Bool.false_eq_true, ite_false, first_code, bind_ok]
    change (do let s1 ← feedEde rest { initial with code := core.convert.num.FromU16U8.from high, «have» := 1#u8 }; finish s1) = _
    cases rest with
    | nil => simp [feedEde, finish, initial, publication,
        dns_options.ReadEde.Insts.Fictionet_codecParseParseEdeError.end, EdeSpec.message,
        dns_options.Error.Insts.CoreConvertFromFlaw.from]
    | cons low text =>
      rw [feedEde, second_code]
      simp only [show initial.done = false from rfl, Bool.false_eq_true, ite_false, bind_ok]
      change (do let s1 ← feedEde text { initial with code := (⟨high.bv ++ low.bv⟩ : U16), «have» := 2#u8 }; finish s1) = _
      apply Eq.trans (text_refinement text _ (by simp [textState, initial]) rfl)
      simp only [EdeSpec.message, ranges, initial, UScalar.val, BitVec.toNat_append_eq_mul_add]
      change ok ((EdeSpec.text 65533 0 [] text).map
        (fun count => some (high.val * 256 + low.val, 2, count + 2))) = _
      cases hx : EdeSpec.text 65533 0 [] text <;> simp only [Except.map] <;> rfl

private def runChunks (s : dns_options.ReadEde) (now : U64) :
    List (List U8) → Result dns_options.ReadEde
  | [] => ok s
  | bytes :: rest => do
    let s1 ← runEde s bytes now
    runChunks s1 now rest

private theorem chunks_concat (chunks : List (List U8)) (s : dns_options.ReadEde) (now : U64) :
    runChunks s now chunks = runEde s chunks.flatten now := by
  induction chunks generalizing s with
  | nil => simp [runChunks, ede_run_feed, feedEde]
  | cons bytes rest ih =>
    simp only [runChunks, List.flatten_cons, ede_cut]
    simp_rw [ih]

/-- Every finite partition, including empty pieces, has exactly the
RFC grammar's values, span and errors. Only the final piece is followed
by the transport boundary. No equality of cut dependent body fragments
is required: EDE publishes one text span at that boundary. -/
theorem ede_refinement_chunks (chunks : List (List U8)) (now : U64) :
    (do let s ← dns_options.Ede.parser
        let s1 ← runChunks s now chunks
        finish s1) = ok (EdeSpec.message 65533 chunks.flatten) := by
  simp_rw [chunks_concat]
  exact ede_refinement chunks.flatten now

/-- Every grammar admissible encoding gives its original code and a
span covering precisely its text, through the real parser and every
partition of the encoding. The encoding here is the RFC description;
the generic emitter and its output copying are not translated. -/
theorem ede_round_trip (code : U16) (text : List U8) (count : Nat)
    (valid : EdeSpec.text 65533 0 [] text = .ok count)
    (chunks : List (List U8)) (partition : chunks.flatten = EdeSpec.encoding code text)
    (now : U64) :
    (do let s ← dns_options.Ede.parser
        let s1 ← runChunks s now chunks
        finish s1) = ok (.ok (some (code.val, 2, text.length + 2))) := by
  apply Eq.trans (ede_refinement_chunks chunks now)
  rw [partition, EdeSpec.round_trip code text 65533 count valid]

end Grammar

#print axioms options_byte_total
#print axioms options_type_value
#print axioms ede_byte_total
#print axioms ede_end_total
#print axioms ede_cut
#print axioms EdeSpec.text_count
#print axioms EdeSpec.round_trip
#print axioms ede_refinement
#print axioms ede_refinement_chunks
#print axioms ede_round_trip
#print axioms ede_step_total
#print axioms options_end_iff
#print axioms options_pad
#print axioms options_end_marker
#print axioms options_after_end
#print axioms options_code

end

end DnsDhcp
