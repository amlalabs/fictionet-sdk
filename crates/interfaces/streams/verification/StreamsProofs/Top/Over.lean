module
public import StreamsProofs.Over.Up
public import StreamsProofs.Over.Down
import all FictionetInterfaceStreams.Groups.over_Over_up
@[expose] public section

/-! # One call of the adapter `Over` is a run of the provider and of the user

`crates/interfaces/streams/src/over.rs`, `Over`, sits between one stream of the
streams interface (any provider of `InPlace` and `Calls`) and any user of
the byte-stream interface. The user calls `Over::up` for its next event and
`Over::down` with a closure that gives its next command.

`up_run` says what one `up` that returned `ok` did, for any provider:
* below, a run of the provider (`Streams.Reached`): from any reached state
  with log `log`, the state it returns is reached with `log ++ Δ`, every
  entry of `Δ` at the adapter's own slot;
* the octets of the `Data` event handed up, if any, are exactly what `Δ`
  RECEIVEd; `Ended` is handed up exactly when `Δ` logs the end; `Δ` SENDs
  nothing and makes no CLOSE or ABORT, and the send side is left as it was.

`down_run` says what one `down` that returned `ok` did, for any provider
and any command closure:
* below, as above;
* above, a run of the closure through exactly the commands it gave, in
  order; every CLOSE and ABORT `Δ` logs is the one the adapter made for a
  held control (`FinishWrite`, `Close` or `Abort`), in order: the one held
  when the call began, then those the closure gave; the control still held
  after the call comes after them; `Δ` RECEIVEs nothing; and the send side
  keeps `SendInv` across calls: what was SENT is, write by write, a prefix of
  each `Write` given, and while no write was dropped it is all that was
  written except the part of the held write not yet sent.

Calls in sequence compose: `Reached` and the logs append, so the events
handed up over many `up` calls are each handed once, in order, and the
commands over many `down` calls are each passed down once, in order.

A SEND or a control the provider answers `Waits` stays held, to be tried
again at the next call. Only a SEND answered `Refused` or `Gone` makes the
adapter drop the held write: `down_run` says when that happened
(`Refused`). `down_keeps_held` says nothing held is lost to a `Waits`.

One law is taken, a named hypothesis: `MakeLaw` (a buffer the world makes
reads as the octets it was made from). `StreamsProofs.Top.OverExample`
shows the hypotheses can all hold. -/

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Result
open fictionet_interface_streams
open fictionet_interface_byte_stream (Event Command Control ReceiveEnd Failure)
open Machines.Streams

namespace Streams.Over

variable {S B P M N T I C Q : Type}
  {asRef : core.convert.AsRef B (Slice U8)} {cl : core.clone.Clone B}
  {cm : core.ops.function.FnMut Q Unit (Option (Command B))}
  {ip : InPlace P S N} {cs : Calls P S Unit T I C} {en : over.Ending N} {mk : over.Make M B}

/-- **One `up`.** For any provider of the stream (`ip`, `cs`), an `up` that
returned `ok`, from a state the provider reached with `log`, is a run of the
provider to the state it returns, with `log ++ Δ` (`Δ` at the adapter's
slot), in which the octets of the `Data` event handed up are exactly what
`Δ` RECEIVEd, `Ended` is handed up exactly when `Δ` logs the end, and `Δ`
SENDs nothing and makes no CLOSE or ABORT; the held write and control are
left as they were. -/
theorem up_run (makeLaw : MakeLaw asRef mk)
    {side : S → Side} {p₀ p : P} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    {o : over.Over S B} {m : M} {now : fictionet_core.Time}
    {ev : Option (Event B)} {o' : over.Over S B} {p' : P} {m' : M}
    (h : over.Over.up asRef cl ip cs en mk o p m now = ok (ev, o', p', m')) :
    o'.slot = o.slot ∧ o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control ∧ ∃ Δ,
      Reached ip cs side (Ends en) p₀ p' (log ++ Δ) ∧ (∀ x ∈ Δ, x.1 = side o.slot) ∧
      DataOf asRef (ev.toList.map .fed) (received (atEnd (side o.slot) Δ)) ∧
      ((∃ e, ev = some (.Ended e)) ↔ (side o.slot, Op.ended) ∈ Δ) ∧
      (atEnd (side o.slot) Δ).filter isControl = [] ∧ sent (atEnd (side o.slot) Δ) = [] := by
  unfold over.Over.up at h
  obtain ⟨⟨ev₁, p₁, m₁⟩, hpiece, h⟩ := bind_ok_inv h
  obtain ⟨ops₁, hr₁, hd₁, hdata₁, hro₁⟩ := piece_ok makeLaw hr hpiece
  have hc₁ : ops₁.filter isControl = [] := by
    rw [List.filter_eq_nil_iff]
    intro op hop
    obtain ⟨os, rfl⟩ := hro₁ op hop
    simp [isControl]
  have hs₁ : sent ops₁ = [] := by
    simp only [sent, List.flatMap_eq_nil_iff]
    intro op hop
    obtain ⟨os, rfl⟩ := hro₁ op hop
    rfl
  have hn₁ : Op.ended ∉ ops₁ := fun hm => by
    obtain ⟨os, h'⟩ := hro₁ _ hm
    cases h'
  cases ev₁ with
  | some e₁ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
    refine ⟨rfl, rfl, rfl, rfl, tagged (side o.slot) ops₁, hr₁, tagged_side, ?_, ?_, ?_, ?_⟩
    · simpa [atEnd_tagged] using hd₁
    · constructor
      · rintro ⟨e, he⟩
        obtain ⟨sp, hsp⟩ := hdata₁ e₁ rfl
        rw [hsp] at he
        cases he
      · intro hm
        exact absurd (mem_tagged.mp hm) hn₁
    · simpa [atEnd_tagged] using hc₁
    · simpa [atEnd_tagged] using hs₁
  | none =>
    have hrv₁ : received ops₁ = [] := by
      have h0 : DataOf asRef [] (received ops₁) := by simpa using hd₁
      exact h0.unique .nil
    obtain ⟨⟨ev₂, o₁⟩, hend, h⟩ := bind_ok_inv h
    obtain ⟨hsl₁, hout₁, hdone₁, hctl₁, ops₂, hr₂, hend₂⟩ := end_ok hr₁ hend
    have hr₂' : Reached ip cs side (Ends en) p₀ p₁ (log ++ tagged (side o.slot) (ops₁ ++ ops₂)) := by
      simpa [tagged_append] using hr₂
    cases ev₂ with
    | some e₂ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
      rcases hend₂ with ⟨-, he⟩ | ⟨rfl, e, he⟩
      · cases he
      · cases he
        refine ⟨hsl₁, hout₁, hdone₁, hctl₁, tagged (side o.slot) (ops₁ ++ [.ended]), hr₂', tagged_side,
          ?_, ?_, ?_, ?_⟩
        · simpa [atEnd_tagged, hrv₁] using (DataOf.none (asRef := asRef)
            (acts := [Act.fed (Event.Ended e)]) (by simp))
        · exact ⟨fun _ => mem_tagged.mpr (by simp), fun _ => ⟨e, rfl⟩⟩
        · simp [atEnd_tagged, List.filter_append, hc₁, isControl]
        · simp [atEnd_tagged, hs₁]
    | none =>
      obtain ⟨⟨ev₃, o₂⟩, hrep, h⟩ := bind_ok_inv h
      obtain ⟨hsl₂, hout₂, hdone₂, hctl₂, hrep₃⟩ := report_ok hrep
      obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
      rcases hend₂ with ⟨rfl, -⟩ | ⟨-, e, he⟩
      · refine ⟨hsl₂.trans hsl₁, hout₂.trans hout₁, hdone₂.trans hdone₁, hctl₂.trans hctl₁,
          tagged (side o.slot) ops₁, by simpa using hr₂', tagged_side, ?_, ?_, ?_, ?_⟩
        · have hnd : ∀ a ∈ ev₃.toList.map Act.fed, ∀ sp, a ≠ Act.fed (Event.Data sp) := by
            intro a ha sp he
            simp only [List.mem_map, Option.mem_toList] at ha
            obtain ⟨e', he', rfl⟩ := ha
            rcases hrep₃ e' he' with h' | h' | ⟨f, h'⟩ <;> subst h' <;> simp at he
          simpa [atEnd_tagged, hrv₁] using (DataOf.none (asRef := asRef) hnd)
        · constructor
          · rintro ⟨e, he⟩
            rcases hrep₃ _ he with h' | h' | ⟨f, h'⟩ <;> cases h'
          · intro hm
            exact absurd (mem_tagged.mp hm) hn₁
        · simpa [atEnd_tagged] using hc₁
        · simpa [atEnd_tagged] using hs₁
      · cases he

/-- **One `down`.** For any provider of the stream (`ip`, `cs`) and any
command closure (`cm`), a `down` that returned `ok`, from a state the
provider reached with `log`:
1. below, is a run of the provider to the state it returns, reached with
   `log ++ Δ`, every entry of `Δ` at the adapter's own slot; `Δ` RECEIVEs
   nothing and logs no end;
2. above, is a run of the closure through exactly the commands it gave, in
   order (`acts`), where
   * every CLOSE and ABORT `Δ` logs is the one the adapter made for a held
     control, in order: the control held when the call began, then the
     `FinishWrite`, `Close` or `Abort` the closure gave; the control held
     after the call comes after every one `Δ` logs;
   * every `Write` given reads (`Octets::bytes`): the loop reads a held
     write's octets before it SENDs any;
   * the send side keeps `SendInv`: with `ws'` the octets of the writes
     given in this call, what was SENT after it is, write by write, a prefix
     of each write; a write is dropped (`d'`) only when the provider answered
     a SEND of this call `Refused` or `Gone` (`Refused`), never on `Waits`,
     of at most the free room it showed; the call then stops, and if no
     write was dropped before, what was SENT is a prefix of all that was
     written. -/
theorem down_run {side : S → Side} {p₀ p : P} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    {o : over.Over S B} {c : Q} {now : fictionet_core.Time}
    {o' : over.Over S B} {p' : P} {c' : Q}
    (h : over.Over.down asRef cl ip cs cm o p now c = ok (o', p', c')) :
    o'.slot = o.slot ∧ ∃ Δ acts,
      Reached ip cs side (Ends en) p₀ p' (log ++ Δ) ∧ (∀ x ∈ Δ, x.1 = side o.slot) ∧
      Gives cm c acts c' ∧ (∀ a ∈ acts, (∃ cmd, a = .gave cmd) ∨ a = .idle) ∧
      received (atEnd (side o.slot) Δ) = [] ∧ (side o.slot, Op.ended) ∉ Δ ∧
      List.Sublist ((atEnd (side o.slot) Δ).filter isControl ++ heldOp o'.control)
        (heldOp o.control ++ acts.flatMap control) ∧
      (∃ ws', WritesOf asRef acts ws') ∧
      ∀ ws d, SendInv asRef o (sent (atEnd (side o.slot) log)) ws d →
        ∀ ws', WritesOf asRef acts ws' →
        ∃ d', SendInv asRef o' (sent (atEnd (side o.slot) (log ++ Δ))) (ws ++ ws') (d || d') ∧
          (d' = true → Refused ip cs side en p₀ o.slot log (atEnd (side o.slot) Δ) ∧
            (d = false →
              List.IsPrefix (sent (atEnd (side o.slot) (log ++ Δ))) (ws ++ ws').flatten)) := by
  unfold over.Over.down at h
  obtain ⟨hs, ops, acts, hr', hg, ha, hops, hc, hw, hsend⟩ :=
    (down_loop_ok (asRef := asRef) (cm := cm) (en := en) (side := side) (p₀ := p₀) now
      o p c true _ h).2.2 log hr
  refine ⟨hs, tagged (side o.slot) ops, acts, hr', tagged_side, hg, ha, ?_, ?_, ?_, hw, ?_⟩
  · simp only [atEnd_tagged, received, List.flatMap_eq_nil_iff]
    intro op hop
    rcases hops op hop with ⟨t, rfl⟩ | rfl | rfl <;> rfl
  · intro hm
    rcases hops _ (mem_tagged.mp hm) with ⟨t, h'⟩ | h' | h' <;> cases h'
  · simpa [atEnd_tagged] using hc
  · intro ws d hinv ws' hw'
    simp only [atEnd_append, atEnd_tagged, sent_append]
    exact hsend _ ws d hinv ws' hw'

/-- **Nothing held is lost to a `Waits`.** For any provider and any command
closure, a `down` that returned `ok`, from a state the provider reached with
`log`, is a run of the provider to the state it returns, with `log ++ Δ`
(`Δ` at the adapter's slot), in which:
* a held write with octets left to send (`Held`) is kept as it was (`out`,
  `done` and `control` unchanged) unless the provider answered a SEND of the
  call with something other than `Waits` (`Answered`);
* a held control, with no write held, is kept as it was unless the provider
  answered its CLOSE or ABORT (`controlCall`) with something other than
  `Waits`.
So when the provider answers `Waits`, what was held stays held, to be tried
again at the next call. -/
theorem down_keeps_held {side : S → Side} {p₀ p : P} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    {o : over.Over S B} {c : Q} {now : fictionet_core.Time}
    {o' : over.Over S B} {p' : P} {c' : Q}
    (h : over.Over.down asRef cl ip cs cm o p now c = ok (o', p', c')) :
    ∃ Δ, Reached ip cs side (Ends en) p₀ p' (log ++ tagged (side o.slot) Δ) ∧
      (∀ rest, Held asRef o rest → rest ≠ [] →
        (o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control) ∨
        Answered ip cs side en p₀ o.slot log Δ IsSend) ∧
      (∀ ctl, o.out = none → o.control = some ctl →
        (o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control) ∨
        Answered ip cs side en p₀ o.slot log Δ (· = controlCall ctl)) := by
  unfold over.Over.down at h
  exact down_keeps (asRef := asRef) (cm := cm) (en := en) (side := side) (p₀ := p₀) now h hr

end Streams.Over

#print axioms Streams.Over.up_run
#print axioms Streams.Over.down_run
#print axioms Streams.Over.down_keeps_held
