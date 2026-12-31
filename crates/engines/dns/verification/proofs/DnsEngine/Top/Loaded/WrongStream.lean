import DnsEngine.Top.Loaded.Stream
import DnsEngine.Top.Loaded.Example

/-! # What `KeepsEveryQuery` refuses

The address of `a.` is loaded, one whole query for it is in the stream, and `out` and `buffer` have 512 octets each. Each server below does
with it what `served` says and writes nothing but what `written` has.

* It takes the query and says nothing: the query is lost (`lost_refuted`).
* It takes the query and answers one with another ID (`other_id_refuted`).
* It takes a part of the query (`part_taken_refuted`).
* It leaves the query and says that it waits for more octets (`waits_refuted`), or for more room where there is enough of it, in `out` or
  in `buffer` (`out_full_refuted`, `buffer_full_refuted`): the program would call it for ever.
* It never returns, or stops with a panic (`endless_refuted`, `panic_refuted`).
* It leaves the query and says that `a.` is missing (`missing_refuted`), or a name that was not asked for (`not_asked_refuted`).

A server that has the zone `b.a.` too, and says that `b.a.` is missing because the zone `a.` does not have it, is refused as well
(`other_zone_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongStream

open Example

def server (consumed : Usize) (stop : responder.stream.Stop) (written : Dns.Bytes) : Calls Unit where
  New _ _ _ := True
  addZone _ _ := ok (.Ok 0#usize, ())
  addRecord _ _ _ := ok (.Ok (), ())
  block _ _ := ok (.Ok (), ())
  answer _ _ _ out _ := ok (.Dropped, (), out)
  answerTruncated _ _ out _ := ok (.Dropped, (), out)
  serve _ _ _ buffer _ := ok ({ consumed, written := (octets written).len, stop }, (), octets written, buffer)

def query : Dns.Bytes := Dns.Encode.message question

def stream : Slice U8 := octets (Dns.tcpFrame query)

/-- `a.` and its address are loaded. -/
def loads : Loads := ⟨[(0#usize, zone)], [(zone, host 60#u32 1#u8)], []⟩

theorem given {consumed : Usize} {stop : responder.stream.Stop} {written : Dns.Bytes} : Given (server consumed stop written) room 0 loads () :=
  .record (.zone (.made (s := ()) trivial) origin_ok (s' := ()) rfl) (List.mem_singleton_self _) origin_ok rfl

theorem said_of {consumed : Usize} {stop : responder.stream.Stop} {written : Dns.Bytes} {ask : responder.Ask} {loads : Loads}
    (keeps : KeepsEveryQuery (server consumed stop written)) (given : Given (server consumed stop written) room 0 loads ()) :
    let taken := Dns.deframe (wireOf (stream.val.take consumed.val))
    taken.2 = [] ∧
    (∃ replies, List.Forall₂ Settled taken.1 replies ∧ written.take 512 = ((replies.filterMap id).map Dns.tcpFrame).flatten) ∧
    Left loads (wireOf (stream.val.drop consumed.val)) (512 - (octets written).length) 512 ask stop := by
  obtain ⟨room, isRoom, long⟩ := a_buffer
  obtain ⟨_, _, _, _, call, said⟩ := keeps given (rustSlice_octets (Dns.tcpFrame query)) isRoom isRoom (ask := ask)
  simp only [server, ok.injEq, Prod.mk.injEq] at call
  obtain ⟨rfl, _, rfl, _⟩ := call
  have wrote : wireOf ((octets written).val.take (octets written).len.val) = written.take 512 := by
    rw [Slice.len_val, List.take_of_length_le le_rfl, wireOf_octets]
  rw [long, wrote] at said
  exact said

/-- The query and its two octets of length. -/
theorem taken_whole : Dns.deframe (wireOf (stream.val.take 21)) = ([query], []) := by decide +kernel

theorem left_whole : (Dns.deframe (wireOf (stream.val.drop 0))).1 = [query] := by decide +kernel

theorem query_asks : IsQuery query := by unfold IsQuery; decide +kernel

theorem query_read : Dns.decodeLenient query = .ok question := by decide +kernel

/-- If the query is taken, a reply to it is written. -/
theorem answered {written : Dns.Bytes} (keeps : KeepsEveryQuery (server 21#usize .Incomplete written)) :
    ∃ reply, Answers query reply ∧ written.take 512 = Dns.tcpFrame reply := by
  obtain ⟨_, ⟨replies, settled, wrote⟩, _⟩ := said_of (ask := .Never) keeps given
  rw [show (21#usize : Usize).val = 21 from rfl, taken_whole] at settled
  obtain ⟨reply, _, here, no_more, rfl⟩ := List.forall₂_cons_left_iff.mp settled
  cases no_more
  cases reply with
  | none => exact absurd query_asks here
  | some reply => exact ⟨reply, here.2, by simpa using wrote⟩

theorem lost_refuted : ¬ KeepsEveryQuery (server 21#usize .Incomplete []) := by
  intro keeps
  obtain ⟨_, _, wrote⟩ := answered keeps
  simp [Dns.tcpFrame, Dns.beBytes] at wrote

/-- A reply with the ID 8. -/
def other : Dns.Bytes := Dns.Encode.message { question with header := { question.header with id := 8, qr := true } }

theorem other_id_refuted : ¬ KeepsEveryQuery (server 21#usize .Incomplete (Dns.tcpFrame other)) := by
  intro keeps
  obtain ⟨reply, answers, wrote⟩ := answered keeps
  have same : ((Dns.tcpFrame other).take 512).drop 2 = reply := by rw [wrote]; simp [Dns.tcpFrame, Dns.beBytes]
  exact absurd (same ▸ answers.id) (by decide +kernel)

theorem part_taken_refuted : ¬ KeepsEveryQuery (server 1#usize .Incomplete []) :=
  fun keeps => absurd (said_of (ask := .Never) keeps given).1 (by decide +kernel)

theorem waits_refuted : ¬ KeepsEveryQuery (server 0#usize .Incomplete []) :=
  fun keeps => absurd (left_whole.symm.trans (said_of (ask := .Never) keeps given).2.2) (by simp)

theorem out_full_refuted : ¬ KeepsEveryQuery (server 0#usize (.OutFull 100#usize) []) :=
  fun keeps => absurd (said_of (ask := .Never) keeps given).2.2.2.1 (by simp [octets_length])

theorem buffer_full_refuted : ¬ KeepsEveryQuery (server 0#usize (.BufferFull 100#usize) []) :=
  fun keeps => absurd (said_of (ask := .Never) keeps given).2.2.2.1 (by simp)

/-- A name that is reported missing is missing for the question. -/
theorem missing_of {missing : names.Name} {loads : Loads} (keeps : KeepsEveryQuery (server 0#usize (.Missing missing) []))
    (given : Given (server 0#usize (.Missing missing) []) room 0 loads ()) :
    ∃ asked ∈ question.question, IsMissing loads asked (nameOf missing) := by
  obtain ⟨_, _, _, message, first, q, read, missing⟩ := said_of (ask := .Missing) keeps given
  rw [show (0#usize : Usize).val = 0 from rfl, left_whole] at first
  obtain rfl : query = message := by simpa using first
  obtain rfl : question = q := by simpa [query_read] using read
  exact missing

theorem missing_refuted : ¬ KeepsEveryQuery (server 0#usize (.Missing origin) []) := by
  intro keeps
  obtain ⟨question, isAsked, missing⟩ := missing_of keeps given
  obtain rfl := List.mem_singleton.mp isAsked
  exact missing.noZone _ (List.mem_singleton_self _) rfl (List.suffix_refl _)

/-- A server whose `serve` ends as `ends`. -/
def ending (ends : Result (responder.stream.Served × Unit × Slice U8 × Slice U8)) : Calls Unit :=
  { server 21#usize .Incomplete [] with serve := fun _ _ _ _ _ => ends }

theorem ending_refuted {ends : Result (responder.stream.Served × Unit × Slice U8 × Slice U8)} (never : ∀ r, ends ≠ ok r) :
    ¬ KeepsEveryQuery (ending ends) := by
  intro keeps
  obtain ⟨_, isRoom, _⟩ := a_buffer
  obtain ⟨_, _, _, _, call, _⟩ := keeps (.made (limits := room) (udp := 0) (s := ()) trivial) (rustSlice_octets (Dns.tcpFrame query)) isRoom isRoom
    (ask := .Never)
  exact never _ call

theorem endless_refuted : ¬ KeepsEveryQuery (ending div) :=
  ending_refuted (by simp)

theorem panic_refuted : ¬ KeepsEveryQuery (ending (fail .panic)) :=
  ending_refuted (by simp)

/-- `b.a.` -/
def below : names.Name where
  len := 5#u8
  wire := Array.make 255#usize ([1#u8, 98#u8, 1#u8, 97#u8] ++ List.replicate 251 0#u8) (by decide +kernel)

theorem not_asked_refuted : ¬ KeepsEveryQuery (server 0#usize (.Missing below) []) := by
  intro keeps
  obtain ⟨question, isAsked, missing⟩ := missing_of keeps given
  obtain rfl := List.mem_singleton.mp isAsked
  rcases missing.asked with same | ⟨record, isHost, -, target, leads, _⟩
  · exact absurd same (by decide +kernel)
  · obtain rfl := List.mem_singleton.mp isHost
    cases leads

theorem below_ok : NameOk below :=
  ⟨[[98], [97]], by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength], by decide +kernel⟩

theorem other_zone_refuted : ¬ KeepsEveryQuery (server 0#usize (.Missing below) []) := by
  intro keeps
  obtain ⟨question, isAsked, missing⟩ := missing_of keeps (.zone (zone := { zone with origin := below }) given below_ok rfl)
  obtain rfl := List.mem_singleton.mp isAsked
  exact missing.noZone _ (List.mem_append_right _ (List.mem_singleton_self _)) rfl (List.suffix_refl _)

end DnsLoaded.WrongStream
