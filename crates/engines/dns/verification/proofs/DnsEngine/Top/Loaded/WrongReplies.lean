import DnsEngine.Top.Loaded.Example
import DnsEngine.Top.Loaded.Replies

/-! # What `RepliesToEveryQuery` refuses

Each server below ends every call in the same way, whatever the message is and however long the buffer. The wrong ones

* are silent (`silent_refuted`);
* reply to a reply (`echo_refuted`);
* say that 100 octets are enough, and then that they are not (`never_enough_refuted`);
* report a missing name to a program that did not ask to hear of one (`unasked_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongReplies

open Example

def server (outcome : responder.Outcome) : Calls Unit where
  New _ _ _ := True
  addZone _ _ := ok (.Ok 0#usize, ())
  addRecord _ _ _ := ok (.Ok (), ())
  block _ _ := ok (.Ok (), ())
  answer _ _ _ out _ := ok (outcome, (), out)
  answerTruncated _ _ out _ := ok (.Dropped, (), out)
  serve _ _ out buffer _ := ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, (), out, buffer)

/-- How the server ends a call with the message `bytes` and the buffer `out`. -/
theorem ends {outcome : responder.Outcome} (replies : RepliesToEveryQuery (server outcome)) (bytes : Dns.Bytes) {out : Slice U8}
    (isOut : RustSlice out) :
    Replied (bytes.take 512) out .Never (fun _ ending => ending = outcome) outcome := by
  have replied := replies (.made (limits := room) (udp := 0) (s := ()) trivial) (on := .Udp) (ask := .Never) (rustSlice_octets bytes) isOut rfl
  rw [wireOf_octets] at replied
  simpa [server, eq_comm] using replied

theorem question_isQuery : IsQuery ((Dns.Encode.message question).take 512) := by
  constructor <;> decide +kernel

theorem silent_refuted : ¬ RepliesToEveryQuery (server .Dropped) := by
  intro replies
  cases ends replies (Dns.Encode.message question) (rustSlice_octets []) with
  | dropped none => exact none question_isQuery

theorem echo_refuted : ¬ RepliesToEveryQuery (server (.Reply 0#usize)) := by
  intro replies
  cases ends replies right (rustSlice_octets []) with
  | reply isQuery => exact absurd isQuery.2 (by decide +kernel)

theorem never_enough_refuted : ¬ RepliesToEveryQuery (server (.NoRoom 100#usize)) := by
  intro replies
  obtain ⟨buffer, isBuffer, length⟩ := a_buffer
  cases ends replies (Dns.Encode.message question) (rustSlice_octets []) with
  | noRoom _ _ _ enough =>
    obtain ⟨_, again⟩ := enough buffer isBuffer (by rw [length]; decide)
    cases again

theorem unasked_refuted : ¬ RepliesToEveryQuery (server (.Missing origin)) := by
  intro replies
  cases ends replies (Dns.Encode.message question) (rustSlice_octets []) with
  | missing _ asked => cases asked

end DnsLoaded.WrongReplies
