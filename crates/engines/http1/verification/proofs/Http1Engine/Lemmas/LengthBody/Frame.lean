module
public import Http1Engine.Effect.Core.Result
@[expose] public section

/-! # What a call of the engine keeps, and what it queues

`Calm s s' es`: a call from `s` to `s'` kept the reading state (the
carry, the held segment, the decoder, the reading flags, the stream's end,
the side and the configuration), moved `read` only to `Discard` or
`Ended` (or from `Paused` to `Head`), never brought the connection back,
and queued exactly `es` for the application. `Benign e`: `e` is none of the
events the length-body reading reads (a head, content, the end of a
message, an `Incomplete` error). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

/-! ## The reading state -/

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- How a call may move `read`. -/
inductive ReadStep (a b : Read) : Prop where
  | same (h : b = a)
  | discard (h : b = Read.Discard)
  | ended (h : b = Read.Ended)
  | resume (ha : a = Read.Paused) (hb : b = Read.Head)

theorem ReadStep.refl (a : Read) : ReadStep a a := .same rfl

theorem ReadStep.trans {a b c : Read} (h1 : ReadStep a b) (h2 : ReadStep b c) : ReadStep a c := by
  cases h2 with
  | same hb => subst hb; exact h1
  | discard hc => exact .discard hc
  | ended hc => exact .ended hc
  | resume hb hc =>
    cases h1 with
    | same ha => exact .resume (ha ▸ hb) hc
    | discard h => rw [hb] at h; cases h
    | ended h => rw [hb] at h; cases h
    | resume _ h => rw [hb] at h; cases h

/-- A call kept the reading state and queued `es`. -/
structure Calm (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (es : List (Event B)) :
    Prop where
  config : s'.config = s.config
  server : s'.server = s.server
  carry : s'.carry = s.carry
  segment : s'.segment = s.segment
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  below : s'.below = s.below
  read : ReadStep s.read s'.read
  live : s'.connection.live = true → s.connection.live = true
  user : Pushed s.user s'.user es

theorem Calm.refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Calm s s [] where
  config := rfl
  server := rfl
  carry := rfl
  segment := rfl
  decoder := rfl
  reading := rfl
  below := rfl
  read := ReadStep.refl _
  live := id
  user := Pushed.refl _

theorem Calm.trans {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE} {es1 es2 : List (Event B)}
    (h1 : Calm s s1 es1) (h2 : Calm s1 s2 es2) : Calm s s2 (es1 ++ es2) where
  config := h2.config.trans h1.config
  server := h2.server.trans h1.server
  carry := h2.carry.trans h1.carry
  segment := h2.segment.trans h1.segment
  decoder := h2.decoder.trans h1.decoder
  reading := h2.reading.trans h1.reading
  below := h2.below.trans h1.below
  read := h1.read.trans h2.read
  live := fun h => h1.live (h2.live h)
  user := h1.user.trans h2.user

/-- A state built from `s` by changing only fields outside the reading state and pushing `es`. -/
theorem Calm.of_user {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (hc : s'.config = s.config) (hs : s'.server = s.server) (hca : s'.carry = s.carry)
    (hse : s'.segment = s.segment) (hd : s'.decoder = s.decoder) (hr : s'.reading = s.reading)
    (hb : s'.below = s.below) (hrd : s'.read = s.read)
    (hl : s'.connection.live = s.connection.live) (hu : Pushed s.user s'.user es) :
    Calm s s' es where
  config := hc
  server := hs
  carry := hca
  segment := hse
  decoder := hd
  reading := hr
  below := hb
  read := .same hrd
  live := fun h => hl ▸ h
  user := hu

/-- A state built from `s` by changing only fields outside the reading state. -/
theorem Calm.same {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (hc : s'.config = s.config) (hs : s'.server = s.server) (hca : s'.carry = s.carry)
    (hse : s'.segment = s.segment) (hd : s'.decoder = s.decoder) (hr : s'.reading = s.reading)
    (hb : s'.below = s.below) (hrd : s'.read = s.read)
    (hl : s'.connection.live = s.connection.live) (hu : s'.user = s.user) : Calm s s' [] :=
  Calm.of_user hc hs hca hse hd hr hb hrd hl (hu ▸ Pushed.refl _)

/-- A call kept the reading state and queued only benign events. -/
def Quiet (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  ∃ es, Calm s s' es ∧ ∀ e ∈ es, Benign e

theorem Quiet.refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Quiet s s :=
  ⟨[], Calm.refl s, by simp⟩

theorem Quiet.trans {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : Quiet s s1) (h2 : Quiet s1 s2) : Quiet s s2 := by
  obtain ⟨e1, c1, b1⟩ := h1
  obtain ⟨e2, c2, b2⟩ := h2
  exact ⟨e1 ++ e2, c1.trans c2, by
    intro e he; rcases List.mem_append.mp he with h | h
    · exact b1 e h
    · exact b2 e h⟩

theorem Quiet.of_calm {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (h : Calm s s' []) :
    Quiet s s' := ⟨[], h, by simp⟩

/-- Continue a quiet run: a quiet prefix, then a call quiet from where it starts. -/
theorem Ok.quiet {α : Type _} {s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {x : Result α} {st : α → Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : Quiet s s1) (h : Ok x (fun a => Quiet s1 (st a))) : Ok x (fun a => Quiet s (st a)) :=
  h.mono fun _ h2 => h1.trans h2

/-- A record update outside the reading state is quiet. -/
macro "quiet_rfl" : tactic =>
  `(tactic| exact Quiet.of_calm (Calm.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))

end Http1EngineLengthBody
