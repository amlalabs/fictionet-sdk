import LinkNdRun

/-! # A whole ND message through `ndp::Message`, as a caller drives it

`received` is what a caller of `ndp::Message` does with one ICMPv6
message: `Message::receiving`, then each octet in order through
`Bytewise::byte`, taking the waiting event with `Source::next` whenever
`Bytewise::full` says the parser is full, and at the end `Parse::end` and
one more `next` for the `End` event. It answers the events in order, or
the first refusal.

This file proves how the octets move that state: `fold_feed` (octets that
leave the parser not full move it as the byte path `LinkNdRun.feed` does),
`step_more` and `step_refuse` (an octet that leaves an event or a refusal
waiting), and `close_*` (what the end gives). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning

namespace LinkNdDrive

section

variable {R : Type} (inst : ndp.ReceiverView R)

/-- One octet, as a caller feeds it: through `byte`, then, if the parser is
full, `next` takes what waits. A refusal ends the run with it. -/
def step (acc : Result (Except ndp.Error (List ndp.Event × ndp.Message R))) (b : U8) :
    Result (Except ndp.Error (List ndp.Event × ndp.Message R)) :=
  Std.bind acc fun a => match a with
  | .error e => ok (.error e)
  | .ok p =>
    Std.bind (ndp.Message.Insts.Fictionet_codecParseBytewise.byte inst p.2 b) fun t =>
    Std.bind (ndp.Message.Insts.Fictionet_codecParseBytewise.full inst t) fun f =>
    if f then
      Std.bind (ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next inst t) fun q =>
      match q.1 with
      | some (.Ok (.More ev)) => ok (.ok (p.1 ++ [ev], q.2))
      | some (.Ok (.Last ev)) => ok (.ok (p.1 ++ [ev], q.2))
      | some (.Err e) => ok (.error e)
      | none => ok (.ok (p.1, q.2))
    else ok (.ok (p.1, t))

/-- The end of the input: `end`, then `next` for the last event. -/
def close (a : Except ndp.Error (List ndp.Event × ndp.Message R)) :
    Result (Except ndp.Error (List ndp.Event)) :=
  match a with
  | .error e => ok (.error e)
  | .ok p =>
    Std.bind (ndp.Message.Insts.Fictionet_codecParseParseEventError.end inst p.2) fun q =>
    match q.1 with
    | .Err e => ok (.error e)
    | .Ok _ =>
      Std.bind (ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next inst q.2) fun q2 =>
      match q2.1 with
      | some (.Ok (.Last ev)) => ok (.ok (p.1 ++ [ev]))
      | some (.Ok (.More ev)) => ok (.ok (p.1 ++ [ev]))
      | some (.Err e) => ok (.error e)
      | none => ok (.ok p.1)

/-- One whole message, received with the envelope `env` by the receiver
`rcv`: its events in order, or the first refusal. -/
def received (env : ndp.Envelope) (rcv : R) (icmp : List U8) :
    Result (Except ndp.Error (List ndp.Event)) :=
  Std.bind (ndp.Message.receiving inst env rcv) fun r0 =>
  match r0 with
  | .Err e => ok (.error e)
  | .Ok s0 => Std.bind (icmp.foldl (step inst) (ok (.ok ([], s0)))) (close inst)

/-! ## Refusals -/

theorem step_error (e : ndp.Error) (b : U8) :
    step inst (ok (.error e)) b = ok (.error e) := by
  simp [step]

theorem fold_error (e : ndp.Error) (l : List U8) :
    l.foldl (step inst) (ok (.error e)) = ok (.error e) := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [List.foldl, step_error] using ih

/-- An octet that leaves a refusal waiting ends the run with it. -/
theorem step_refuse (evs : List ndp.Event) (s t : ndp.Message R) (b : U8) (e : ndp.Error)
    (hb : LinkNdRun.mbyte inst s b = ok t) (hout : t.out = some (.Err e)) :
    step inst (ok (.ok (evs, s))) b = ok (.error e) := by
  simp only [LinkNdRun.mbyte] at hb
  simp [step, hb, LinkNdRun.full_spec, hout,
    ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next, core.option.Option.take]

/-- An octet that leaves an event waiting: the caller takes it. -/
theorem step_more (evs : List ndp.Event) (s t : ndp.Message R) (b : U8) (ev : ndp.Event)
    (hb : LinkNdRun.mbyte inst s b = ok t) (hout : t.out = some (.Ok (.More ev))) :
    step inst (ok (.ok (evs, s))) b = ok (.ok (evs ++ [ev], { t with out := none })) := by
  simp only [LinkNdRun.mbyte] at hb
  simp [step, hb, LinkNdRun.full_spec, hout,
    ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next, core.option.Option.take]

/-- An octet that leaves the parser not full: nothing to take. -/
theorem step_quiet (evs : List ndp.Event) (s t : ndp.Message R) (b : U8)
    (hb : LinkNdRun.mbyte inst s b = ok t) (hd : t.done = false) (hout : t.out = none) :
    step inst (ok (.ok (evs, s))) b = ok (.ok (evs, t)) := by
  simp only [LinkNdRun.mbyte] at hb
  simp [step, hb, LinkNdRun.full_spec, hd, hout]

/-- Octets that leave the parser not full move it as the byte path does:
the parser was never full on the way, since a full parser takes no more
octets. -/
theorem fold_feed (l : List U8) : ∀ (evs : List ndp.Event) (s s' : ndp.Message R),
    LinkNdRun.feed inst s l = ok s' → s'.done = false → s'.out = none →
    l.foldl (step inst) (ok (.ok (evs, s))) = ok (.ok (evs, s')) := by
  induction l with
  | nil =>
    intro evs s s' h _ _
    simp only [LinkNdRun.feed, ok.injEq] at h
    subst h
    rfl
  | cons b l ih =>
    intro evs s s' h hd hout
    rw [LinkNdRun.feed_cons] at h
    cases hb : LinkNdRun.mbyte inst s b with
    | ret t =>
      rw [hb, bind_ok] at h
      by_cases hf : LinkNdRun.Full t
      · rw [LinkNdRun.feed_full inst t l hf, ok.injEq] at h
        subst h
        rcases hf with hf | hf
        · rw [hf] at hd; cases hd
        · rw [hout] at hf; cases hf
      · have htd : t.done = false := by
          cases h1 : t.done
          · rfl
          · exact absurd (Or.inl h1) hf
        have hto : t.out = none := by
          cases h1 : t.out
          · rfl
          · exact absurd (Or.inr (by simp [h1])) hf
        simp only [List.foldl, step_quiet inst evs s t b hb htd hto]
        exact ih evs t s' h hd hout
    | vis e k => rw [hb] at h; simp at h
    | div => rw [hb] at h; simp at h

/-- The fold over two pieces is the fold over the second from where the
first leaves it. -/
theorem fold_append (a c : List U8)
    (acc : Result (Except ndp.Error (List ndp.Event × ndp.Message R))) :
    (a ++ c).foldl (step inst) acc = c.foldl (step inst) (a.foldl (step inst) acc) :=
  List.foldl_append

/-! ## The end of the input -/

/-- A message that is not done at its end is refused with `Cut` when its
fixed header or an option is unfinished. -/
theorem close_cut (evs : List ndp.Event) (s : ndp.Message R) (hd : s.done = false)
    (h : s.header_done = false ∨ s.option_have ≠ 0#usize) :
    close inst (.ok (evs, s)) = ok (.error .Cut) := by
  unfold close
  unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.end
  rcases h with h | h
  · simp [hd, h]
  · cases hh : s.header_done <;> simp [hd, hh, h]

/-- A message between options at its end: the checksum decides. A value
other than zero refuses it; zero gives the `End` event. -/
theorem close_sum (evs : List ndp.Event) (s : ndp.Message R) (hd : s.done = false)
    (hh : s.header_done = true) (hhave : s.option_have = 0#usize) (hs : s.sending = false)
    (hout : s.out = none) (value : U16)
    (hv : ndp.checksum_value s.sum s.total = ok (.Ok value)) :
    close inst (.ok (evs, s)) =
      ok (if value = 0#u16 then .ok (evs ++ [.End]) else .error .Checksum) := by
  unfold close
  unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.end
  by_cases hz : value = 0#u16
  · simp [hd, hh, hhave, hs, hv, hz, ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
      core.option.Option.take, hout, core.result.Result.Insts.CoreOpsTry.branch]
  · have hz' : ¬ value.val = 0 := fun h => hz (UScalar.eq_of_val_eq (by simpa using h))
    simp [hd, hh, hhave, hs, hv, hz', core.result.Result.Insts.CoreOpsTry.branch]

end

end LinkNdDrive
