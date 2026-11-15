import Tls

open Aeneas Aeneas.Std Result
open TlsGenerated

namespace TlsProofs

abbrev Output (V : Type) := core.result.Result (fictionet_codec.parse.Fed V) tls.Error

private def bytesSource : fictionet_core.Source (List U8) U8 where
  next
    | [] => ok (none, [])
    | b :: rest => ok (some b, rest)

private def chunks {S : Type} (feed : S → List U8 → Result S) :
    S → List (List U8) → Result S
  | s, [] => ok s
  | s, part :: rest => do
      let s1 ← feed s part
      chunks feed s1 rest

private theorem chunks_flatten {S : Type} (feed : S → List U8 → Result S)
    (empty : ∀ s, feed s [] = ok s)
    (append : ∀ s a b, feed s (a ++ b) = do
      let s1 ← feed s a
      feed s1 b)
    (s : S) (parts : List (List U8)) :
    chunks feed s parts = feed s parts.flatten := by
  induction parts generalizing s with
  | nil => simp [chunks, empty]
  | cons part rest ih =>
    simp only [chunks, List.flatten_cons, append]
    congr 1
    funext s1
    exact ih s1

namespace ChangeCipherSpec

open tls.change_cipher_spec
open Parser.Insts

private def accepts (b : U8) : Prop := b = 1#u8
private instance (b : U8) : Decidable (accepts b) := inferInstanceAs (Decidable (b = 1#u8))

private def output (b : U8) : Output tls.ChangeCipherSpec :=
  if accepts b then .Ok (.Last { value := b }) else .Err .Value

private def initial : Parser := { done := false, out := none }

/-- RFC 5246 section 7.1 and RFC 8446 section 5: the receiver's complete byte rule. The equation
also exposes the work bound: no input call when done, otherwise one call. -/
theorem step_spec {I : Type} (source : fictionet_core.Source I U8)
    (s : Parser) (now : fictionet_core.Time) (input : I) :
    Fictionet_coreSMU8.step source s now input =
      (if s.done then ok (none, s, input) else do
        let (byte, rest) ← source.next input
        match byte with
        | none => ok (none, s, rest)
        | some b => ok (some now, { done := true, out := some (output b) }, rest)) := by
  unfold Fictionet_coreSMU8.step
  split
  · rfl
  · congr 1
    funext pair
    rcases pair with ⟨ byte, rest ⟩
    cases byte with
    | none => rfl
    | some b =>
      by_cases h : accepts b <;> simp_all [output, accepts]

/-- A total byte source suffices for a total parser step, in every state. -/
theorem step_total {I : Type} (source : fictionet_core.Source I U8)
    (total : ∀ i, ∃ r, source.next i = ok r)
    (s : Parser) (now : fictionet_core.Time) (input : I) :
    ∃ r, Fictionet_coreSMU8.step source s now input = ok r := by
  rw [step_spec]
  split
  · exact ⟨ _, rfl ⟩
  · obtain ⟨ ⟨ byte, rest ⟩, h ⟩ := total input
    rw [h]
    simp only [bind_ok]
    cases byte <;> exact ⟨ _, rfl ⟩

private def feed (s : Parser) (bytes : List U8) : Result Parser := do
  let (_, s1, _) ← Fictionet_coreSMU8.step bytesSource s 0#u64 bytes
  ok s1

private theorem feed_spec (s : Parser) (bytes : List U8) :
    feed s bytes = ok (if s.done then s else
      match bytes with
      | [] => s
      | b :: _ => { done := true, out := some (output b) }) := by
  unfold feed
  rw [step_spec]
  cases h : s.done <;> cases bytes <;> simp_all [bytesSource]

private theorem feed_empty (s : Parser) : feed s [] = ok s := by
  rw [feed_spec]
  cases s.done <;> rfl

private theorem feed_append (s : Parser) (a b : List U8) :
    feed s (a ++ b) = (do let s1 ← feed s a; feed s1 b) := by
  cases h : s.done <;> cases a <;> simp [feed_spec, h]

/-- All cuts, including empty pieces, give the same complete parser state. -/
theorem cutting (s : Parser) (parts : List (List U8)) :
    chunks feed s parts = feed s parts.flatten :=
  chunks_flatten feed feed_empty feed_append s parts

/-- RFC 5246 section 7.1 and RFC 8446 section 5: every allowed byte is delivered unchanged. -/
theorem accepts_wire (b : U8) (valid : accepts b) (tail : List U8) :
    feed initial (b :: tail) =
      ok { done := true, out := some (.Ok (.Last { value := b })) } := by
  simp [feed_spec, initial, output, valid]

/-- RFC 5246 section 7.1 and RFC 8446 section 5: every forbidden byte produces a value error. -/
theorem rejects_wire (b : U8) (invalid : ¬ accepts b) (tail : List U8) :
    feed initial (b :: tail) =
      ok { done := true, out := some (.Err .Value) } := by
  simp [feed_spec, initial, output, invalid]

/-- Taking an output clears it exactly once and preserves completion. -/
theorem output_once (s : Parser) :
    Fictionet_coreSourceResultFedChangeCipherSpecError.next s =
      ok (s.out, { s with out := none }) := by
  rfl

/-- Reset restores a fresh machine after success, failure, or no input. -/
theorem reset (s : Parser) :
    Fictionet_codecParseParseChangeCipherSpecError.reset s = ok initial := by
  rfl

end ChangeCipherSpec

namespace KeyUpdate

open tls.key_update
open Parser.Insts

private def accepts (b : U8) : Prop := b ≤ 1#u8
private instance (b : U8) : Decidable (accepts b) := inferInstanceAs (Decidable (b ≤ 1#u8))

private def output (b : U8) : Output tls.KeyUpdate :=
  if accepts b then .Ok (.Last { request_update := b }) else .Err .Value

private def initial : Parser := { done := false, out := none }

/-- RFC 8446 section 4.6.3: the receiver's complete byte rule. The equation
also exposes the work bound: no input call when done, otherwise one call. -/
theorem step_spec {I : Type} (source : fictionet_core.Source I U8)
    (s : Parser) (now : fictionet_core.Time) (input : I) :
    Fictionet_coreSMU8.step source s now input =
      (if s.done then ok (none, s, input) else do
        let (byte, rest) ← source.next input
        match byte with
        | none => ok (none, s, rest)
        | some b => ok (some now, { done := true, out := some (output b) }, rest)) := by
  unfold Fictionet_coreSMU8.step
  split
  · rfl
  · congr 1
    funext pair
    rcases pair with ⟨ byte, rest ⟩
    cases byte with
    | none => rfl
    | some b =>
      by_cases h : accepts b <;> simp_all [output, accepts]
      split <;> simp_all

/-- A total byte source suffices for a total parser step, in every state. -/
theorem step_total {I : Type} (source : fictionet_core.Source I U8)
    (total : ∀ i, ∃ r, source.next i = ok r)
    (s : Parser) (now : fictionet_core.Time) (input : I) :
    ∃ r, Fictionet_coreSMU8.step source s now input = ok r := by
  rw [step_spec]
  split
  · exact ⟨ _, rfl ⟩
  · obtain ⟨ ⟨ byte, rest ⟩, h ⟩ := total input
    rw [h]
    simp only [bind_ok]
    cases byte <;> exact ⟨ _, rfl ⟩

private def feed (s : Parser) (bytes : List U8) : Result Parser := do
  let (_, s1, _) ← Fictionet_coreSMU8.step bytesSource s 0#u64 bytes
  ok s1

private theorem feed_spec (s : Parser) (bytes : List U8) :
    feed s bytes = ok (if s.done then s else
      match bytes with
      | [] => s
      | b :: _ => { done := true, out := some (output b) }) := by
  unfold feed
  rw [step_spec]
  cases h : s.done <;> cases bytes <;> simp_all [bytesSource]

private theorem feed_empty (s : Parser) : feed s [] = ok s := by
  rw [feed_spec]
  cases s.done <;> rfl

private theorem feed_append (s : Parser) (a b : List U8) :
    feed s (a ++ b) = (do let s1 ← feed s a; feed s1 b) := by
  cases h : s.done <;> cases a <;> simp [feed_spec, h]

/-- All cuts, including empty pieces, give the same complete parser state. -/
theorem cutting (s : Parser) (parts : List (List U8)) :
    chunks feed s parts = feed s parts.flatten :=
  chunks_flatten feed feed_empty feed_append s parts

/-- RFC 8446 section 4.6.3: every allowed byte is delivered unchanged. -/
theorem accepts_wire (b : U8) (valid : accepts b) (tail : List U8) :
    feed initial (b :: tail) =
      ok { done := true, out := some (.Ok (.Last { request_update := b })) } := by
  simp [feed_spec, initial, output, valid]

/-- RFC 8446 section 4.6.3: every forbidden byte produces a value error. -/
theorem rejects_wire (b : U8) (invalid : ¬ accepts b) (tail : List U8) :
    feed initial (b :: tail) =
      ok { done := true, out := some (.Err .Value) } := by
  simp [feed_spec, initial, output, invalid]

/-- Taking an output clears it exactly once and preserves completion. -/
theorem output_once (s : Parser) :
    Fictionet_coreSourceResultFedKeyUpdateError.next s =
      ok (s.out, { s with out := none }) := by
  rfl

/-- Reset restores a fresh machine after success, failure, or no input. -/
theorem reset (s : Parser) :
    Fictionet_codecParseParseKeyUpdateError.reset s = ok initial := by
  rfl

end KeyUpdate

namespace MaxFragmentLength

open tls.max_fragment_length
open Parser.Insts

private def accepts (b : U8) : Prop := 1#u8 ≤ b ∧ b ≤ 4#u8
private instance (b : U8) : Decidable (accepts b) := inferInstanceAs (Decidable (1#u8 ≤ b ∧ b ≤ 4#u8))

private def output (b : U8) : Output tls.MaxFragmentLength :=
  if accepts b then .Ok (.Last { code := b }) else .Err .Value

private def initial : Parser := { done := false, out := none }

/-- RFC 6066 section 4: the receiver's complete byte rule. The equation
also exposes the work bound: no input call when done, otherwise one call. -/
theorem step_spec {I : Type} (source : fictionet_core.Source I U8)
    (s : Parser) (now : fictionet_core.Time) (input : I) :
    Fictionet_coreSMU8.step source s now input =
      (if s.done then ok (none, s, input) else do
        let (byte, rest) ← source.next input
        match byte with
        | none => ok (none, s, rest)
        | some b => ok (some now, { done := true, out := some (output b) }, rest)) := by
  unfold Fictionet_coreSMU8.step
  split
  · rfl
  · congr 1
    funext pair
    rcases pair with ⟨ byte, rest ⟩
    cases byte with
    | none => rfl
    | some b =>
      by_cases lo : 1 ≤ b.val <;> by_cases hi : b.val ≤ 4 <;>
        simp_all [output, accepts]
      split <;> simp_all

/-- A total byte source suffices for a total parser step, in every state. -/
theorem step_total {I : Type} (source : fictionet_core.Source I U8)
    (total : ∀ i, ∃ r, source.next i = ok r)
    (s : Parser) (now : fictionet_core.Time) (input : I) :
    ∃ r, Fictionet_coreSMU8.step source s now input = ok r := by
  rw [step_spec]
  split
  · exact ⟨ _, rfl ⟩
  · obtain ⟨ ⟨ byte, rest ⟩, h ⟩ := total input
    rw [h]
    simp only [bind_ok]
    cases byte <;> exact ⟨ _, rfl ⟩

private def feed (s : Parser) (bytes : List U8) : Result Parser := do
  let (_, s1, _) ← Fictionet_coreSMU8.step bytesSource s 0#u64 bytes
  ok s1

private theorem feed_spec (s : Parser) (bytes : List U8) :
    feed s bytes = ok (if s.done then s else
      match bytes with
      | [] => s
      | b :: _ => { done := true, out := some (output b) }) := by
  unfold feed
  rw [step_spec]
  cases h : s.done <;> cases bytes <;> simp_all [bytesSource]

private theorem feed_empty (s : Parser) : feed s [] = ok s := by
  rw [feed_spec]
  cases s.done <;> rfl

private theorem feed_append (s : Parser) (a b : List U8) :
    feed s (a ++ b) = (do let s1 ← feed s a; feed s1 b) := by
  cases h : s.done <;> cases a <;> simp [feed_spec, h]

/-- All cuts, including empty pieces, give the same complete parser state. -/
theorem cutting (s : Parser) (parts : List (List U8)) :
    chunks feed s parts = feed s parts.flatten :=
  chunks_flatten feed feed_empty feed_append s parts

/-- RFC 6066 section 4: every allowed byte is delivered unchanged. -/
theorem accepts_wire (b : U8) (valid : accepts b) (tail : List U8) :
    feed initial (b :: tail) =
      ok { done := true, out := some (.Ok (.Last { code := b })) } := by
  simp [feed_spec, initial, output, valid]

/-- RFC 6066 section 4: every forbidden byte produces a value error. -/
theorem rejects_wire (b : U8) (invalid : ¬ accepts b) (tail : List U8) :
    feed initial (b :: tail) =
      ok { done := true, out := some (.Err .Value) } := by
  simp [feed_spec, initial, output, invalid]

/-- Taking an output clears it exactly once and preserves completion. -/
theorem output_once (s : Parser) :
    Fictionet_coreSourceResultFedMaxFragmentLengthError.next s =
      ok (s.out, { s with out := none }) := by
  rfl

/-- Reset restores a fresh machine after success, failure, or no input. -/
theorem reset (s : Parser) :
    Fictionet_codecParseParseMaxFragmentLengthError.reset s = ok initial := by
  rfl

end MaxFragmentLength

namespace HeartbeatMode

open tls.heartbeat_mode
open Parser.Insts

private def accepts (b : U8) : Prop := b = 1#u8 ∨ b = 2#u8
private instance (b : U8) : Decidable (accepts b) := inferInstanceAs (Decidable (b = 1#u8 ∨ b = 2#u8))

private def output (b : U8) : Output tls.HeartbeatMode :=
  if accepts b then .Ok (.Last { mode := b }) else .Err .Value

private def initial : Parser := { done := false, out := none }

/-- RFC 6520 section 2: the receiver's complete byte rule. The equation
also exposes the work bound: no input call when done, otherwise one call. -/
theorem step_spec {I : Type} (source : fictionet_core.Source I U8)
    (s : Parser) (now : fictionet_core.Time) (input : I) :
    Fictionet_coreSMU8.step source s now input =
      (if s.done then ok (none, s, input) else do
        let (byte, rest) ← source.next input
        match byte with
        | none => ok (none, s, rest)
        | some b => ok (some now, { done := true, out := some (output b) }, rest)) := by
  unfold Fictionet_coreSMU8.step
  split
  · rfl
  · congr 1
    funext pair
    rcases pair with ⟨ byte, rest ⟩
    cases byte with
    | none => rfl
    | some b =>
      by_cases first : b = 1#u8 <;> by_cases second : b = 2#u8 <;>
        simp [output, accepts, first, second]

/-- A total byte source suffices for a total parser step, in every state. -/
theorem step_total {I : Type} (source : fictionet_core.Source I U8)
    (total : ∀ i, ∃ r, source.next i = ok r)
    (s : Parser) (now : fictionet_core.Time) (input : I) :
    ∃ r, Fictionet_coreSMU8.step source s now input = ok r := by
  rw [step_spec]
  split
  · exact ⟨ _, rfl ⟩
  · obtain ⟨ ⟨ byte, rest ⟩, h ⟩ := total input
    rw [h]
    simp only [bind_ok]
    cases byte <;> exact ⟨ _, rfl ⟩

private def feed (s : Parser) (bytes : List U8) : Result Parser := do
  let (_, s1, _) ← Fictionet_coreSMU8.step bytesSource s 0#u64 bytes
  ok s1

private theorem feed_spec (s : Parser) (bytes : List U8) :
    feed s bytes = ok (if s.done then s else
      match bytes with
      | [] => s
      | b :: _ => { done := true, out := some (output b) }) := by
  unfold feed
  rw [step_spec]
  cases h : s.done <;> cases bytes <;> simp_all [bytesSource]

private theorem feed_empty (s : Parser) : feed s [] = ok s := by
  rw [feed_spec]
  cases s.done <;> rfl

private theorem feed_append (s : Parser) (a b : List U8) :
    feed s (a ++ b) = (do let s1 ← feed s a; feed s1 b) := by
  cases h : s.done <;> cases a <;> simp [feed_spec, h]

/-- All cuts, including empty pieces, give the same complete parser state. -/
theorem cutting (s : Parser) (parts : List (List U8)) :
    chunks feed s parts = feed s parts.flatten :=
  chunks_flatten feed feed_empty feed_append s parts

/-- RFC 6520 section 2: every allowed byte is delivered unchanged. -/
theorem accepts_wire (b : U8) (valid : accepts b) (tail : List U8) :
    feed initial (b :: tail) =
      ok { done := true, out := some (.Ok (.Last { mode := b })) } := by
  simp [feed_spec, initial, output, valid]

/-- RFC 6520 section 2: every forbidden byte produces a value error. -/
theorem rejects_wire (b : U8) (invalid : ¬ accepts b) (tail : List U8) :
    feed initial (b :: tail) =
      ok { done := true, out := some (.Err .Value) } := by
  simp [feed_spec, initial, output, invalid]

/-- Taking an output clears it exactly once and preserves completion. -/
theorem output_once (s : Parser) :
    Fictionet_coreSourceResultFedHeartbeatModeError.next s =
      ok (s.out, { s with out := none }) := by
  rfl

/-- Reset restores a fresh machine after success, failure, or no input. -/
theorem reset (s : Parser) :
    Fictionet_codecParseParseHeartbeatModeError.reset s = ok initial := by
  rfl

end HeartbeatMode

namespace PaddingByte

open tls.padding_byte
open Parser.Insts

private def accepts (b : U8) : Prop := b = 0#u8
private instance (b : U8) : Decidable (accepts b) := inferInstanceAs (Decidable (b = 0#u8))

private def output (b : U8) : Output tls.PaddingByte :=
  if accepts b then .Ok (.Last { zero := b }) else .Err .Value

private def initial : Parser := { done := false, out := none }

/-- RFC 7685 section 3: the receiver's complete byte rule. The equation
also exposes the work bound: no input call when done, otherwise one call. -/
theorem step_spec {I : Type} (source : fictionet_core.Source I U8)
    (s : Parser) (now : fictionet_core.Time) (input : I) :
    Fictionet_coreSMU8.step source s now input =
      (if s.done then ok (none, s, input) else do
        let (byte, rest) ← source.next input
        match byte with
        | none => ok (none, s, rest)
        | some b => ok (some now, { done := true, out := some (output b) }, rest)) := by
  unfold Fictionet_coreSMU8.step
  split
  · rfl
  · congr 1
    funext pair
    rcases pair with ⟨ byte, rest ⟩
    cases byte with
    | none => rfl
    | some b =>
      by_cases h : accepts b <;> simp_all [output, accepts]

/-- A total byte source suffices for a total parser step, in every state. -/
theorem step_total {I : Type} (source : fictionet_core.Source I U8)
    (total : ∀ i, ∃ r, source.next i = ok r)
    (s : Parser) (now : fictionet_core.Time) (input : I) :
    ∃ r, Fictionet_coreSMU8.step source s now input = ok r := by
  rw [step_spec]
  split
  · exact ⟨ _, rfl ⟩
  · obtain ⟨ ⟨ byte, rest ⟩, h ⟩ := total input
    rw [h]
    simp only [bind_ok]
    cases byte <;> exact ⟨ _, rfl ⟩

private def feed (s : Parser) (bytes : List U8) : Result Parser := do
  let (_, s1, _) ← Fictionet_coreSMU8.step bytesSource s 0#u64 bytes
  ok s1

private theorem feed_spec (s : Parser) (bytes : List U8) :
    feed s bytes = ok (if s.done then s else
      match bytes with
      | [] => s
      | b :: _ => { done := true, out := some (output b) }) := by
  unfold feed
  rw [step_spec]
  cases h : s.done <;> cases bytes <;> simp_all [bytesSource]

private theorem feed_empty (s : Parser) : feed s [] = ok s := by
  rw [feed_spec]
  cases s.done <;> rfl

private theorem feed_append (s : Parser) (a b : List U8) :
    feed s (a ++ b) = (do let s1 ← feed s a; feed s1 b) := by
  cases h : s.done <;> cases a <;> simp [feed_spec, h]

/-- All cuts, including empty pieces, give the same complete parser state. -/
theorem cutting (s : Parser) (parts : List (List U8)) :
    chunks feed s parts = feed s parts.flatten :=
  chunks_flatten feed feed_empty feed_append s parts

/-- RFC 7685 section 3: every allowed byte is delivered unchanged. -/
theorem accepts_wire (b : U8) (valid : accepts b) (tail : List U8) :
    feed initial (b :: tail) =
      ok { done := true, out := some (.Ok (.Last { zero := b })) } := by
  simp [feed_spec, initial, output, valid]

/-- RFC 7685 section 3: every forbidden byte produces a value error. -/
theorem rejects_wire (b : U8) (invalid : ¬ accepts b) (tail : List U8) :
    feed initial (b :: tail) =
      ok { done := true, out := some (.Err .Value) } := by
  simp [feed_spec, initial, output, invalid]

/-- Taking an output clears it exactly once and preserves completion. -/
theorem output_once (s : Parser) :
    Fictionet_coreSourceResultFedPaddingByteError.next s =
      ok (s.out, { s with out := none }) := by
  rfl

/-- Reset restores a fresh machine after success, failure, or no input. -/
theorem reset (s : Parser) :
    Fictionet_codecParseParsePaddingByteError.reset s = ok initial := by
  rfl

end PaddingByte

namespace Extensions

/-- RFC 8446 section 4.2 and RFC 5246 section 7.4.1.4: marking a type
is total for every bitmap and every sixteen bit extension identifier. -/
theorem mark_total (seen : Array U64 1024#usize) (kind : U16) :
    tls.mark_extension seen kind ⦃ r =>
      r.1 = .Ok () ∨ r.1 = .Err .DuplicateExtension ⦄ := by
  unfold tls.mark_extension
  step as ⟨ q, hq ⟩
  simp only [lift, bind_ok]
  step as ⟨ rem, hrem ⟩
  have hremBound : rem.val < 64 := by scalar_tac
  step as ⟨ bit, hbit, hbv ⟩
  simp only [Array.to_slice, bind_ok, core.slice.Slice.get,
    core.slice.index.Usize.get]
  split
  · simp_all
    scalar_tac
  · split
    · simp
    · have hindex : (core.convert.num.FromUsizeU16.from q).val < seen.length := by
        scalar_tac
      step
      simp

/-- Every extension type has an in-bounds bitmap word and a concrete bit. -/
theorem address_exists (kind : U16) :
    ∃ index : Usize, ∃ bit : U64,
      index.val = kind.val / 64 ∧ bit.bv = (1#u64).bv <<< (kind.val % 64) := by
  refine ⟨ UScalar.ofNat (kind.val / 64) (by scalar_tac),
    ⟨ (1#u64).bv <<< (kind.val % 64) ⟩, rfl, rfl ⟩

/-- RFC 8446 section 4.2 and RFC 5246 section 7.4.1.4: an already
marked type is rejected without changing history; a fresh type sets its
bit and preserves every other word. -/
theorem mark_rule (seen : Array U64 1024#usize) (kind : U16)
    (index : Usize) (bit : U64)
    (address : index.val = kind.val / 64)
    (mask : bit.bv = (1#u64).bv <<< (kind.val % 64)) :
    tls.mark_extension seen kind = ok (
      if seen[index]! &&& bit != 0#u64 then (.Err .DuplicateExtension, seen)
      else (.Ok (), seen.set index (seen[index]! ||| bit))) := by
  have spec : tls.mark_extension seen kind ⦃ r => r =
      (if seen[index]! &&& bit != 0#u64 then (.Err .DuplicateExtension, seen)
       else (.Ok (), seen.set index (seen[index]! ||| bit))) ⦄ := by
    unfold tls.mark_extension
    step as ⟨ q, hq ⟩
    have hi : core.convert.num.FromUsizeU16.from q = index := by scalar_tac
    simp only [lift, bind_ok, hi]
    step as ⟨ rem, hrem ⟩
    have hr : rem.val < 64 := by scalar_tac
    step as ⟨ placed, hplaced, hbv ⟩
    have hb : placed = bit := by
      apply U64.bv_eq_imp_eq
      simp only [core.convert.num.FromU32U16.from_val_eq, hrem] at hbv
      exact hbv.trans mask.symm
    have bound : index.val < seen.length := by scalar_tac
    simp only [hb, Array.to_slice, bind_ok, core.slice.Slice.get,
      core.slice.index.Usize.get]
    split
    · simp_all
    · rename_i word get
      have word_eq : word = seen[index]! := by
        simpa using (congrArg (fun o : Option U64 => o.getD default) get).symm
      rw [word_eq]
      split
      · simp
      · step
        simp_all
  cases h : tls.mark_extension seen kind <;> simp_all

private theorem bit_nonzero (kind : U16) (bit : U64)
    (mask : bit.bv = (1#u64).bv <<< (kind.val % 64)) : bit ≠ 0#u64 := by
  intro zero
  have nth := congrArg (fun b : BitVec 64 => b.getLsbD (kind.val % 64)) mask
  simp [zero, Nat.mod_lt _ (by decide : 0 < 64)] at nth

private theorem absorb (word bit : U64) : (word ||| bit) &&& bit = bit := by
  apply U64.bv_eq_imp_eq
  simp only [UScalar.bv_and, UScalar.bv_or]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases word.bv[i] <;> cases bit.bv[i] <;> rfl

/-- RFC 8446 section 4.2 and RFC 5246 section 7.4.1.4: after any
successful insertion, inserting the same type again is rejected, with
the entire bitmap unchanged. -/
theorem duplicate (seen newer : Array U64 1024#usize) (kind : U16)
    (first : tls.mark_extension seen kind = ok (.Ok (), newer)) :
    tls.mark_extension newer kind = ok (.Err .DuplicateExtension, newer) := by
  obtain ⟨ index, bit, address, mask ⟩ := address_exists kind
  have bound : index.val < seen.length := by scalar_tac
  rw [mark_rule seen kind index bit address mask] at first
  split at first
  · simp at first
  · simp only [ok.injEq, Prod.mk.injEq, true_and] at first
    subst newer
    rw [mark_rule _ kind index bit address mask]
    have same : (seen.set index (seen[index]! ||| bit))[index]! = seen[index]! ||| bit := by
      exact Array.getElem!_Usize_set_eq seen index index _ ⟨ rfl, bound ⟩
    rw [same]
    rw [absorb]
    simp [bit_nonzero kind bit mask]

end Extensions

end TlsProofs
