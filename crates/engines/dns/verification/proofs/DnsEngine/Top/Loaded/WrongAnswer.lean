import DnsEngine.Top.Loaded.Example

/-! # What `AnswersWhatWasLoaded` refuses

The program of `Example.lean` loads the address 192.0.2.1 for the name `a.` and asks for it. Each server below keeps one record, which
`kept` makes of the one that it was given, and `told` is what it answers from it. The right one keeps the record and tells of it
(`truth_told`). The wrong ones

* tell another address (`other_address_refuted`);
* keep another address or another TTL than the program loaded, say that all went well, and then tell truly what they keep
  (`other_address_kept_refuted`, `other_ttl_kept_refuted`): a statement that takes the data from the server cannot see this;
* tell nothing (`silence_refuted`);
* say that the server failed, or that there is no such name (`failure_refuted`, `no_name_refuted`);
* never return, or stop with a panic (`endless_refuted`, `panic_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongAnswer

open Example

def server (kept : records.Record → records.Record) (told : records.Record → Option Dns.Message) : Calls (Option records.Record) where
  New _ _ s := s = none
  addZone s _ := ok (.Ok 0#usize, s)
  addRecord _ _ record := ok (.Ok (), some (kept record))
  block s _ := ok (.Ok (), s)
  answer s _ _ out _ := ok (match s.bind told with
    | some reply => (.Reply (octets (Dns.Encode.message reply)).len, s, octets (Dns.Encode.message reply))
    | none => (.Dropped, s, out))
  answerTruncated s _ out _ := ok (.Dropped, s, out)
  serve s _ out buffer _ := ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, s, out, buffer)

/-- The reply that has the record for its answer. -/
def truth (record : records.Record) : Option Dns.Message := some (replyTo question (addressRecord record).toList)

theorem refuted {kept : records.Record → records.Record} {told : records.Record → Option Dns.Message}
    (wrong : (told (kept (host 60#u32 1#u8))).map (fun reply => (Dns.Encode.message reply).take 512) ≠ some right) :
    ¬ AnswersWhatWasLoaded (server kept told) := by
  intro meets
  have loaded : Loaded (server kept told) 1 zone 0#usize [host 60#u32 1#u8] (some (kept (host 60#u32 1#u8))) :=
    .record (.zone (limits := room) (udp := 0) rfl rfl origin_ok rfl) origin_ok rfl
  obtain ⟨_, isOut, room⟩ := a_buffer
  obtain ⟨_, _, _, call, isRight⟩ := right_asked meets loaded isOut room
  cases said : told (kept (host 60#u32 1#u8)) with
  | none => simp [server, said] at call
  | some reply =>
    simp only [server, Option.bind_some, said, ok.injEq, Prod.mk.injEq, responder.Outcome.Reply.injEq] at call
    obtain ⟨rfl, _, rfl⟩ := call
    rw [Slice.len_val, List.take_of_length_le (by simp), wireOf_octets] at isRight
    exact wrong (by rw [said, Option.map_some, isRight])

/-- Without a fault there is nothing to refuse. -/
theorem truth_told : (truth (host 60#u32 1#u8)).map (fun reply => (Dns.Encode.message reply).take 512) = some right := by decide +kernel

theorem other_address_refuted : ¬ AnswersWhatWasLoaded (server id fun _ => truth (host 60#u32 2#u8)) :=
  refuted (by decide +kernel)

theorem other_address_kept_refuted : ¬ AnswersWhatWasLoaded (server (fun _ => host 60#u32 2#u8) truth) :=
  refuted (by decide +kernel)

theorem other_ttl_kept_refuted : ¬ AnswersWhatWasLoaded (server (fun record => { record with ttl_s := 61#u32 }) truth) :=
  refuted (by decide +kernel)

theorem silence_refuted : ¬ AnswersWhatWasLoaded (server id fun _ => none) :=
  refuted (by decide +kernel)

/-- A reply without an answer that has this RCODE. -/
def withRcode (rcode : Nat) : Dns.Message :=
  { replyTo question [] with header := { (replyTo question []).header with rcode := Dns.bits 4 rcode } }

theorem failure_refuted : ¬ AnswersWhatWasLoaded (server id fun _ => some (withRcode Dns.Rcode.servFail)) :=
  refuted (by decide +kernel)

theorem no_name_refuted : ¬ AnswersWhatWasLoaded (server id fun _ => some (withRcode Dns.Rcode.nxDomain)) :=
  refuted (by decide +kernel)

/-- The right server, but every call for an answer ends as `ends`. -/
def ending (ends : Result (responder.Outcome × Option records.Record × Slice U8)) : Calls (Option records.Record) :=
  { server id truth with answer := fun _ _ _ _ _ => ends }

theorem ending_refuted {ends : Result (responder.Outcome × Option records.Record × Slice U8)} (never : ∀ r, ends ≠ ok r) :
    ¬ AnswersWhatWasLoaded (ending ends) := by
  intro meets
  have loaded : Loaded (ending ends) 1 zone 0#usize [host 60#u32 1#u8] (some (host 60#u32 1#u8)) :=
    .record (.zone (limits := room) (udp := 0) rfl rfl origin_ok rfl) origin_ok rfl
  obtain ⟨_, isOut, room⟩ := a_buffer
  obtain ⟨_, _, _, call, _⟩ := right_asked meets loaded isOut room
  exact never _ call

theorem endless_refuted : ¬ AnswersWhatWasLoaded (ending div) :=
  ending_refuted (by simp)

theorem panic_refuted : ¬ AnswersWhatWasLoaded (ending (fail .panic)) :=
  ending_refuted (by simp)

end DnsLoaded.WrongAnswer
