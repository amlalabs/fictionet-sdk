import DnsEngine.Top.Loaded.Counts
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
* It leaves the query and says that `a.` is missing (`missing_refuted`), or a name that was not asked for (`not_asked_refuted`), even
  if an alias leads there that the query does not come to (`misled_refuted`).

One that takes the query and counts one octet more than it has is refused by `CountsWhatIsThere` (`more_taken_refuted`).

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
    Left loads 0 (wireOf (stream.val.drop consumed.val)) (512 - (octets written).length) 512 ask stop := by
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

theorem more_taken_refuted : ¬ CountsWhatIsThere (server 22#usize .Incomplete []) := by
  intro counts
  obtain ⟨_, isRoom, _⟩ := a_buffer
  exact absurd (counts given (ask := .Never) (rustSlice_octets (Dns.tcpFrame query)) isRoom isRoom rfl).1 (by rw [octets_length]; decide +kernel)

/-- A server that has the message `asked` in its stream, and reports a missing name, has a reason. -/
theorem missing_of {asked : Dns.Message} {missing : names.Name} {loads : Loads} (keeps : KeepsEveryQuery (server 0#usize (.Missing missing) []))
    (given : Given (server 0#usize (.Missing missing) []) room 0 loads ())
    (inStream : (Dns.deframe (wireOf ((octets (Dns.tcpFrame (Dns.Encode.message asked))).val.drop 0))).1 = [Dns.Encode.message asked])
    (isRead : Dns.decodeLenient (Dns.Encode.message asked) = .ok asked) :
    ∃ data, Serves loads data ∧ ∃ qn ∈ asked.question, IsMissing loads (authority data 0) asked qn (nameOf missing) := by
  obtain ⟨_, isRoom, _⟩ := a_buffer
  obtain ⟨_, _, _, _, call, -, -, left⟩ := keeps given (rustSlice_octets _) isRoom isRoom (ask := .Missing)
  simp only [server, ok.injEq, Prod.mk.injEq] at call
  obtain ⟨rfl, -⟩ := call
  obtain ⟨-, message, first, q, data, read, serves, missing⟩ := left
  rw [show (0#usize : Usize).val = 0 from rfl, inStream] at first
  obtain rfl : Dns.Encode.message asked = message := by simpa using first
  obtain rfl : asked = q := by simpa [isRead] using read
  exact ⟨data, serves, missing⟩

theorem missing_refuted : ¬ KeepsEveryQuery (server 0#usize (.Missing origin) []) := by
  intro keeps
  obtain ⟨_, -, _, isAsked, missing⟩ := missing_of keeps given left_whole query_read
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

/-- `c.a.` -/
def beside : names.Name where
  len := 5#u8
  wire := Array.make 255#usize ([1#u8, 99#u8, 1#u8, 97#u8] ++ List.replicate 251 0#u8) (by decide +kernel)

/-- If no alias but `c.a.` was loaded, the query for `a.` leads to `a.` alone. -/
theorem stays_refuted {loads : Loads} (given : Given (server 0#usize (.Missing below) []) room 0 loads ())
    (others : ∀ r, loads.Gives r → r.type.val = 5 ∨ r.type.val = 39 → r.type.val = 5 ∧ r.name = [[99], [97]]) :
    ¬ KeepsEveryQuery (server 0#usize (.Missing below) []) := by
  intro keeps
  obtain ⟨_, serves, _, isAsked, missing⟩ := missing_of keeps given left_whole query_read
  obtain rfl := List.mem_singleton.mp isAsked
  obtain ⟨_, way, same⟩ := missing.asked
  rcases way.cases_head with rfl | ⟨_, ⟨⟨z, speaks, ⟨x, said, type, -⟩, -⟩, -, -⟩, -⟩
  · exact absurd same (by decide +kernel)
  have aliased {r : Dns.RR} (mem : r ∈ z.2.2) := others r (serves.given z speaks.isZone r mem).1
  cases said with
  | own mem owner => exact absurd ((aliased mem (.inl type)).2 ▸ owner) (by decide)
  | wildcard mem covers atStar _ copy =>
    obtain ⟨-, -, _, -, -, -, -, rfl, -⟩ := covers
    have «name» := (aliased mem (.inl (copy ▸ type :))).2
    exact absurd (congrArg List.head? («name» ▸ atStar)) (by simp [Dns.Name.canon, Dns.wildcardLabel]; decide)
  | dname _ isDname => exact absurd (type.symm.trans isDname) (by decide)
  | synthesized mem made => exact absurd (made.1.symm.trans (aliased mem (.inr made.1)).1) (by decide)

theorem not_asked_refuted : ¬ KeepsEveryQuery (server 0#usize (.Missing below) []) :=
  stays_refuted given fun r gives type => by
    cases gives with
    | soa _ is | nameServer _ is => exact absurd (is.type ▸ type) (by decide)
    | record mem is =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact absurd (is.type ▸ type) (by decide)

theorem beside_ok : NameOk beside :=
  ⟨[[99], [97]], by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength], by decide +kernel⟩

/-- `c.a.` is an alias for `b.a.`, but the query asks for `a.` -/
theorem misled_refuted : ¬ KeepsEveryQuery (server 0#usize (.Missing below) []) :=
  stays_refuted (loads := ⟨[(0#usize, zone)], [(zone, ⟨beside, 60#u32, .Cname below⟩)], []⟩)
    (.record (.zone (.made (s := ()) trivial) origin_ok (s' := ()) rfl) (List.mem_singleton_self _) beside_ok rfl) fun r gives type => by
    cases gives with
    | soa _ is | nameServer _ is => exact absurd (is.type ▸ type) (by decide)
    | record mem is =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact ⟨by rw [is.type]; rfl, is.owner.trans (by decide +kernel)⟩

theorem below_ok : NameOk below :=
  ⟨[[98], [97]], by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength], by decide +kernel⟩

theorem other_zone_refuted : ¬ KeepsEveryQuery (server 0#usize (.Missing below) []) := by
  intro keeps
  obtain ⟨_, -, _, isAsked, missing⟩ :=
    missing_of keeps (.zone (zone := { zone with origin := below }) given below_ok rfl) left_whole query_read
  obtain rfl := List.mem_singleton.mp isAsked
  exact missing.noZone _ (List.mem_append_right _ (List.mem_singleton_self _)) rfl (List.suffix_refl _)

end DnsLoaded.WrongStream
