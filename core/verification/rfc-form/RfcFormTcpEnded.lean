import RfcFormTcp
import TcpProtoSpec.Wire
import TcpProtoSpec.Progress

/-! # After its connection ends, a part read with `TcpProtoSpec.form` is stuck

`TcpProtoSpec.form` reads one connection's endpoint log. `rfc/tcp` lets no
protocol event follow the end of a connection: every event of a correct log
comes after a log that has not `ended` (`EventOk`). A connection ends when it
is deleted (`Event.closed`, RFC 9293 §3.10.5 ABORT, §3.10.8 TIME-WAIT
timeout, LAST-ACK), when the peer resets it, when SYN-RECEIVED returns to
LISTEN (§3.10.7.4), and when a SYN reopens it from TIME-WAIT (§3.6, MAY-2);
in the last two `rfc/tcp` says "this connection's log ends", and
`ReopenOk` states the reopened incarnation over a second log.

Core's form makes a part answer every input it takes with RFC events that
take exactly that input (`Spec.AllowedBy.below`), and makes it take any input
whenever it has room, which it has whenever it holds no output
(`Spec.RequiredBy.roomBelow`, `takesBelow`). A segment whose octets decode can
only be answered by its `received` entry: `rfc/tcp`'s drop and reset of a
segment are for octets with a decoding error (`Received`, `HasError`).

So `ended_holds`: in every state of an engine spec that refines
`TcpProtoSpec.form`, once its RFC log has ended, an output is held. Its
outputs are those its events made (`Spec.RequiredBy.holdsUp`, `holdsDown`), so
a neighbor that pulls every output it is offered leaves it in a state the
theorem rules out. A TCP whose connection ends, by any of the ways above,
and whose outputs are taken, cannot refine `TcpProtoSpec.form` as it is read
here, whatever its RFC log: the reading must let a new log start where one
ends, as `rfc/tcp` states the two incarnations of `ReopenOk`. -/

open Machines

namespace TcpProtoSpec

variable {Message : Type}

/-- A log that has ended stays ended. -/
theorem ended_append_of_ended {l : List Event} (m : List Event) (h : ended l = true) :
    ended (l ++ m) = true := by
  unfold ended at h ⊢
  rw [withPrefix, Progress.withPrefixAux_append_list, List.any_append, ← withPrefix, h]
  rfl

/-- Octets that decode have no decoding error, so a receiver may neither
drop nor reset them for one (`Received`). -/
theorem not_hasError_of_decode {net : Network} {bs : Bytes} {seg : Segment}
    (dec : decode net bs = .ok seg) (e : DecodeError) : ¬ HasError net bs e := by
  obtain ⟨h1, h2, h3, h4, h5, os, hos, -⟩ := (Wire.decode_ok_iff net bs seg).1 dec
  intro he
  cases e with
  | tooShort => exact absurd he (by simp only [HasError]; omega)
  | tooLong => exact absurd he (by simp only [HasError]; omega)
  | dataOffsetTooSmall => exact absurd he.2 (by omega)
  | dataOffsetBeyondSegment => exact absurd he.2 (by omega)
  | badChecksum => rw [he.2] at h5; cases h5
  | _ =>
    obtain ⟨-, -, -, -, -, herr⟩ := he
    rw [hos] at herr
    cases herr

theorem entries_append (l m : List (Ev Message)) : entries (l ++ m) = entries l ++ entries m := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> simp [entries, ih]

theorem proj_append' (l m : List (Entry Message)) : proj (l ++ m) = proj l ++ proj m := by
  simp [proj, List.filterMap_append]

/-- A `received` entry among the events puts its protocol event in the
protocol log of the events. -/
theorem received_mem_proj {es : List (Ev Message)} {x : Rx} {m : RecvMore}
    (h : Ev.entry (.received x m) ∈ es) : Event.received x ∈ proj (entries es) := by
  induction es with
  | nil => cases h
  | cons e es ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [entries, proj, Entry.event?]
    · have := ih h
      cases e with
      | entry e' =>
        simp only [entries, proj, List.filterMap_cons] at this ⊢
        split <;> simp [this]
      | dropped => simpa [entries] using this
      | reset => simpa [entries, proj, Entry.event?] using this

/-- No protocol event comes after a log that has ended: a correct log that
extends an ended one adds none. -/
theorem no_event_after_ended {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {l m : List Event}
    (valid : ValidTrace cfgOf secret net tolPpm a (l ++ m)) (over : ended l = true) : m = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ok⟩ := valid
  cases hm : m.reverse with
  | nil => simpa using hm
  | cons e r =>
    exfalso
    have split : m = r.reverse ++ [e] := by
      rw [← List.reverse_reverse m, hm]; simp
    rw [split, ← List.append_assoc, Progress.withPrefix_append] at ok
    have := (ok (l ++ r.reverse, e) (List.mem_append_right _ (List.mem_singleton_self _))).2.1
    rw [ended_append_of_ended _ over] at this
    cases this

section Ends

variable {A : Type} {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
  {net : Network} {tolPpm : Nat} {cfg : EndpointConfig}
  {Sp : Spec A (FromIp Message) ToUser UserCall ToIp} {log : A → List (Ev Message)}

/-- **A part read with `TcpProtoSpec.form` holds an output in every state
past the end of its connection.** Given octets that decode over the
network the form is read for, every state of an engine spec that keeps its
laws and refines the form, whose RFC log has ended, holds an output up or
down. -/
theorem ended_holds (h : Sp.RefinesRfc (form Message cfgOf secret net tolPpm cfg) log)
    (L : Sp.Laws) {bs : Bytes} {seg : Segment} (dec : decode net bs = .ok seg)
    (facts : StackBoundary.Arrival Unit) (ip : RecvMore) {a : A} (inv : Sp.Inv a)
    (over : ended (proj (entries (log a))) = true) : Sp.up.holds a ∨ Sp.down.holds a := by
  refine Classical.byContradiction fun none => ?_
  have room : Sp.roomBelow a :=
    Classical.byContradiction fun no => none (h.requiredBy.roomBelow inv no)
  let s : SegmentIn := ⟨bs, facts, ip⟩
  obtain ⟨xs, did, a', step⟩ := h.requiredBy.takesBelow inv room 0#u64 (.segment s)
  obtain ⟨es, grown, took, -, -⟩ := h.allowedBy.below inv step
  have allowed := h.allowedBy.allowed (L.inv_takeBelow inv step)
  rw [grown] at allowed
  obtain ⟨ok, ag, trace⟩ := allowed
  -- The event that took the segment.
  have mem : FromIp.segment s ∈ es.flatMap (form Message cfgOf secret net tolPpm cfg).below := by
    rw [took]; exact List.mem_cons_self
  obtain ⟨e, he, hs⟩ := List.mem_flatMap.mp mem
  have eOk := ok e (List.mem_append_right _ he)
  have valid := trace.2.2.2.1
  rw [entries_append, proj_append'] at valid
  rcases e with e' | ⟨t, s', err⟩ | ⟨t, s', err⟩
  · cases e' with
    | received x m =>
      have this := received_mem_proj he
      rw [no_event_after_ended valid over] at this
      cases this
    | wire w => cases w <;> simp [form, Ev.below] at hs
    | _ => simp [form, Ev.below] at hs
  · simp only [form, Ev.below, List.mem_singleton, FromIp.segment.injEq] at hs
    subst hs
    exact not_hasError_of_decode dec err eOk
  · simp only [form, Ev.below, List.mem_singleton, FromIp.segment.injEq] at hs
    subst hs
    exact not_hasError_of_decode dec err eOk.2

/-- The same, read through the outputs: past the end of its connection,
what it has given on one side is short of what its events made. -/
theorem ended_owes (h : Sp.RefinesRfc (form Message cfgOf secret net tolPpm cfg) log)
    (L : Sp.Laws) {bs : Bytes} {seg : Segment} (dec : decode net bs = .ok seg)
    (facts : StackBoundary.Arrival Unit) (ip : RecvMore) {a : A} (inv : Sp.Inv a)
    (over : ended (proj (entries (log a))) = true) :
    (Sp.trace a).up ≠ (form Message cfgOf secret net tolPpm cfg).madeUp (log a) ∨
      (Sp.trace a).down ≠ (form Message cfgOf secret net tolPpm cfg).madeDown (log a) := by
  rcases ended_holds h L dec facts ip inv over with hu | hd
  · exact Or.inl ((h.requiredBy.holdsUp inv).1 hu)
  · exact Or.inr ((h.requiredBy.holdsDown inv).1 hd)

end Ends

#print axioms ended_holds
#print axioms ended_owes

end TcpProtoSpec
