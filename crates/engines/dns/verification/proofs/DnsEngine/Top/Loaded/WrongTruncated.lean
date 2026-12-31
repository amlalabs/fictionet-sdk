import DnsEngine.Top.Loaded.Example
import DnsEngine.Top.Loaded.Truncated
import DnsEngine.Top.Loaded.TruncatedLength

/-! # What `TruncatesWhatItAnswers` and `TruncatesWithinTheQuery` refuse

Each server below answers every query with the same reply, `full`, and gives the message `short` when it is asked for the truncated reply. For
the right one `short` is `cutShort full` (`right_kept`). The wrong ones

* never set TC, though the reply had an address (`tc_clear_refuted`), or an extended error (`error_not_told_refuted`);
* set TC for a reply that was whole without its records (`tc_set_refuted`);
* send the whole reply (`whole_refuted`);
* leave out the OPT record (`opt_refuted`), or keep an option in it (`option_refuted`);
* send nothing (`silence_refuted`);
* never return, or stop with a panic (`endless_refuted`, `panic_refuted`).

Two of them send more octets than the query has: one sends the whole reply (`whole_longer_refuted`), and one adds an OPT record to the reply to a
query without one (`unasked_opt_longer_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongTruncated

open Example

/-- `answer` gives `full`, and `answer_truncated` ends as `ends`. -/
def ending (full : Dns.Message) (ends : Result (responder.Outcome × Unit × Slice U8)) : Calls Unit where
  New _ _ _ := True
  addZone _ _ := ok (.Ok 0#usize, ())
  addRecord _ _ _ := ok (.Ok (), ())
  block _ _ := ok (.Ok (), ())
  answer _ _ _ _ _ := ok (.Reply (octets (Dns.Encode.message full)).len, (), octets (Dns.Encode.message full))
  answerTruncated _ _ _ _ := ends
  serve _ _ out buffer _ := ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, (), out, buffer)

def server (full short : Dns.Message) : Calls Unit :=
  ending full (ok (.Reply (octets (Dns.Encode.message short)).len, (), octets (Dns.Encode.message short)))

/-- A buffer for every message. -/
theorem a_large_buffer : ∃ large : Slice U8, RustSlice large ∧ 65535 ≤ large.length := by
  refine ⟨.from (List.replicate 65535 0#u8) (by rw [List.length_replicate]; scalar_tac), ?_, ?_⟩ <;>
    simp only [RustSlice, Slice.length, Slice.from_val, List.length_replicate, le_refl]
  scalar_tac

theorem ending_kept {full : Dns.Message} {ends : Result (responder.Outcome × Unit × Slice U8)} (truncates : TruncatesWhatItAnswers (ending full ends))
    (fits : Dns.Encode.message full = (Dns.Encode.message full).take 512) (read : Dns.decode (Dns.Encode.message full) = .ok full) :
    ∃ short out', ends = ok (.Reply short, (), out') ∧ wireOf (out'.val.take short.val) = Dns.Encode.message (cutShort full) := by
  obtain ⟨large, isLarge, enough⟩ := a_large_buffer
  obtain ⟨_, _, _, _, _, _, answer, truncated, shortened⟩ :=
    truncates (.made (limits := room) (udp := 0) (s := ()) trivial) .Never (rustSlice_octets _) isLarge enough isLarge
  simp only [ending, ok.injEq, Prod.mk.injEq] at answer truncated
  obtain ⟨rfl, -, rfl⟩ := answer
  have same {other : Dns.Message} (isFull : Dns.decode (wireOf ((octets (Dns.Encode.message full)).val.take (octets (Dns.Encode.message full)).len.val)) = .ok other) :
      other = full := by
    rw [Slice.len_val, List.take_of_length_le (by simp), wireOf_octets, ← fits, read] at isFull
    exact (Except.ok.inj isFull).symm
  cases shortened with
  | reply isFull _ _ isShort => obtain rfl := same isFull; exact ⟨_, _, truncated, isShort⟩
  | noRoom _ _ few over => omega
  | withheld _ broken => exact (broken _ question_read).elim

theorem refuted {full short : Dns.Message} (fits : Dns.Encode.message full = (Dns.Encode.message full).take 512)
    (read : Dns.decode (Dns.Encode.message full) = .ok full) (wrong : (Dns.Encode.message short).take 512 ≠ Dns.Encode.message (cutShort full)) :
    ¬ TruncatesWhatItAnswers (server full short) := by
  intro truncates
  obtain ⟨_, _, call, isShort⟩ := ending_kept truncates fits read
  simp only [ok.injEq, Prod.mk.injEq, responder.Outcome.Reply.injEq] at call
  obtain ⟨rfl, -, rfl⟩ := call
  rw [Slice.len_val, List.take_of_length_le (by simp), wireOf_octets] at isShort
  exact wrong isShort

/-- An address for `a.`, with an OPT record. -/
def address : Dns.Message :=
  { replyTo question (addressRecord (host 60#u32 1#u8)).toList with
    additional := [.opt { udpPayloadSize := 1232, extendedRcode := 0, version := 0, dnssecOk := false, z := 0, options := [] }] }

/-- A reply that refuses the query, with an OPT record and this RCODE. -/
def refused (options : List Dns.EdnsOption) : Dns.Message :=
  { address with
    header := { address.header with aa := false, rcode := Dns.bits 4 Dns.Rcode.refused }
    answer := []
    additional := [.opt { udpPayloadSize := 1232, extendedRcode := 0, version := 0, dnssecOk := false, z := 0, options }] }

/-- The extended error "Blocked" (RFC 8914, section 4.16). -/
def blocked : Dns.Message := refused [{ code := 15, data := [0, 15] }]

/-- `full` cut short, but the TC bit is `tc`. -/
def withTc (tc : Bool) (full : Dns.Message) : Dns.Message :=
  { cutShort full with header := { (cutShort full).header with tc } }

/-- Without a fault there is nothing to refuse. -/
theorem right_kept : TruncatesWhatItAnswers (server address (cutShort address)) := by
  intro _ _ _ _ _ _ _ _ _ _
  refine ⟨_, _, _, _, _, _, rfl, rfl, .reply (full := address) ?_ ?_ ?_ ?_⟩
  · rw [Slice.len_val, List.take_of_length_le (by simp), wireOf_octets]; decide +kernel
  · rw [Slice.len_val, octets_length]; decide +kernel
  · rw [Slice.len_val, octets_length]; exact Nat.min_le_left _ _
  · rw [Slice.len_val, List.take_of_length_le (by simp), wireOf_octets]; decide +kernel

theorem tc_clear_refuted : ¬ TruncatesWhatItAnswers (server address (withTc false address)) :=
  refuted (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem error_not_told_refuted : ¬ TruncatesWhatItAnswers (server blocked (withTc false blocked)) :=
  refuted (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tc_set_refuted : ¬ TruncatesWhatItAnswers (server (refused []) (withTc true (refused []))) :=
  refuted (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem whole_refuted : ¬ TruncatesWhatItAnswers (server address address) :=
  refuted (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem opt_refuted : ¬ TruncatesWhatItAnswers (server address { cutShort address with additional := [] }) :=
  refuted (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem option_refuted : ¬ TruncatesWhatItAnswers (server blocked { cutShort blocked with additional := blocked.additional }) :=
  refuted (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ending_refuted {ends : Result (responder.Outcome × Unit × Slice U8)} (never : ∀ length out', ends ≠ ok (.Reply length, (), out')) :
    ¬ TruncatesWhatItAnswers (ending address ends) := by
  intro truncates
  obtain ⟨_, _, call, -⟩ := ending_kept truncates (by decide +kernel) (by decide +kernel)
  exact never _ _ call

theorem silence_refuted : ¬ TruncatesWhatItAnswers (ending address (ok (.Dropped, (), octets []))) :=
  ending_refuted (by simp)

theorem endless_refuted : ¬ TruncatesWhatItAnswers (ending address div) :=
  ending_refuted (by simp)

theorem panic_refuted : ¬ TruncatesWhatItAnswers (ending address (fail .panic)) :=
  ending_refuted (by simp)

/-! ## A reply that is longer than the query -/

theorem longer_refuted {full short : Dns.Message} (longer : (Dns.Encode.message question).length < min 512 (Dns.Encode.message short).length) :
    ¬ TruncatesWithinTheQuery (server full short) := fun within => by
  have := within (.made (limits := room) (udp := 0) (s := ()) trivial) (ask := .Never) (rustSlice_octets (Dns.Encode.message question))
    (rustSlice_octets []) rfl
  rw [Slice.len_val, octets_length, octets_length] at this
  omega

theorem whole_longer_refuted : ¬ TruncatesWithinTheQuery (server address address) := longer_refuted (by decide +kernel)

theorem unasked_opt_longer_refuted : ¬ TruncatesWithinTheQuery (server address (cutShort address)) := longer_refuted (by decide +kernel)

end DnsLoaded.WrongTruncated
