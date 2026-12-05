module
public import Http1Engine.Lemmas.LengthBody.Octets
@[expose] public section

/-! # Reading a body of a declared length

The states and steps the length-body reading looks at.

`Good s`: what holds in every state the engine reaches: the carried content
lies in the held segment, and nothing is carried between messages.

`Reads m n e s`: the engine is reading the body of message `m`, declared
`n` octets long, and has queued `e` octets of it so far. While the
connection is HTTP: the decoder is in the body (`Length l`, or `Finish` once
all of it came), and the octets queued, the octets carried and the octets
the decoder still takes add up to `n`.

The events of message `m` the reading reads: its head (`HeadOf`), its
content (`ContentOf`), its end (`EndOf`), and its `Incomplete` error
(`IncompleteOf`). `Other m e`: none of these. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- What holds in every state the engine reaches. -/
structure Good (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  carry_held : s.carry ≠ none → s.segment ≠ none
  carry_body : s.read = Read.Head ∨ s.read = Read.Paused → s.carry = none

/-- Message `m` is the one being read. -/
def ReadingM (m : U64) (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  ∃ rd, s.read = Read.Body rd ∧ rd.number = m

/-- The octets carried. -/
def carryLen (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Nat :=
  match s.carry with
  | none => 0
  | some sp => sp.«end».val - sp.start.val

/-- The octets queued, carried and still to come add up to the declared length. -/
def Acct (n e : Nat) (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  ∃ left, ((∃ l : U64, s.decoder.state = .Length l ∧ left = l.val) ∨
      (s.decoder.state = .Finish ∧ left = 0)) ∧
    e + carryLen s + left = n ∧
    ∀ sp, s.carry = some sp → ∃ held, s.segment = some held ∧
      sp.start.val ≤ sp.«end».val ∧ sp.«end».val ≤ olen held.bytes

/-- The engine reads the body of message `m`, `n` octets long, `e` of them queued. -/
structure Reads (m : U64) (n e : Nat) (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  body : ∃ rd, s.read = Read.Body rd ∧ rd.number = m ∧ rd.to_close = false ∧ rd.discard = false
  started : s.reading.started = true
  acct : s.connection.live = true → Acct n e s

/-- The head of message `m`. -/
def HeadOf (m : U64) (e : Event B) : Prop :=
  match e with
  | Event.RequestHead k => k = m
  | Event.ResponseHead k _ _ => k = m
  | _ => False

/-- Content of message `m`. -/
def ContentOf (m : U64) (e : Event B) : Prop := ∃ o, e = Event.Content m o

/-- The end of message `m`. -/
def EndOf (m : U64) (e : Event B) : Prop := ∃ t, e = Event.EndMessage m t

/-- Message `m` reported incomplete. -/
def IncompleteOf (m : U64) (e : Event B) : Prop := e = Event.Error m Error.Incomplete

/-- None of the events of message `m` the reading reads. -/
def Other (m : U64) (e : Event B) : Prop :=
  ¬ HeadOf m e ∧ ¬ ContentOf m e ∧ ¬ EndOf m e ∧ ¬ IncompleteOf m e

/-- The octets of the content of message `m` in `es`. -/
def contentLen (m : U64) (es : List (Event B)) : Nat :=
  (es.map fun e => match e with
    | Event.Content k o => if k = m then olen o else 0
    | _ => 0).sum

/-- The step acted on the end of the stream (`settled` turned on). -/
def Flip (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  s.reading.settled = false ∧ s'.reading.settled = true

variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- The idle-timeout rule is the engine's own work in `s`. -/
def Tmo (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  s.connection.live = true ∧ s.below ≠ Below.Failed ∧
    rules.Http1.own_work aR aM cB hH kK cC s = ok (some rules.Own.Timeout)

/-- How a step that stops reading message `m` may end it: what it queued about
`m`, given whether it acted on the end of the stream (`flip`) or timed out
(`tmo`). -/
def Stops (m : U64) (n e : Nat) (flip tmo : Prop) (es : List (Event B)) : Prop :=
  (¬ flip ∧ ¬ tmo ∧ ∀ ev ∈ es, Other m ev) ∨
  (∃ a b, es = a ++ Event.Error m Error.Incomplete :: b ∧ ∀ ev ∈ a ++ b, Other m ev) ∨
  (e = n ∧ ¬ tmo ∧ ∃ a t b, es = a ++ Event.EndMessage m t :: b ∧ (∀ ev ∈ a, Other m ev) ∧
    ∀ ev ∈ b, Other m ev ∨ IncompleteOf m ev ∨ EndOf m ev)

/-- A step from a state reading message `m` to `s'`, queuing `es`: it keeps
reading, having queued only content of `m` and acted on no end and no
timeout, or it stops as `Stops` allows. -/
def ReadStepOut (m : U64) (n e : Nat) (flip tmo : Prop)
    (s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (es : List (Event B)) : Prop :=
  (Reads m n (e + contentLen m es) s' ∧ (∀ ev ∈ es, ¬ HeadOf m ev ∧ ¬ EndOf m ev ∧
      ¬ IncompleteOf m ev) ∧ ¬ flip ∧ ¬ tmo) ∨
  (¬ ReadingM m s' ∧ Stops m n e flip tmo es)

/-- A step that queued the head of message `m`, declaring `n` octets: the
events it queued after that head, and where reading `m` stands. -/
def Opens (m : U64) (n : Nat) (s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es : List (Event B)) : Prop :=
  ∃ a h b, es = a ++ h :: b ∧ HeadOf m h ∧ (∀ ev ∈ a, ¬ HeadOf m ev) ∧
    ((0 < n ∧ Reads m n 0 s' ∧ ∀ ev ∈ b, Other m ev) ∨
     (¬ ReadingM m s' ∧ Stops m n 0 False False b))

end Http1EngineLengthBody
