import FictionetEngineHttp1

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EnginePorts

/-- An upper refusal preserves the engine and returns the original command. -/
def UpperRefusal {S B H : Type} (before after : S) (command : Command B H)
    (read : Result (core.result.Result Unit (CommandRefused B H) × S)) : Prop :=
  after = before ∧ (read = ok (.Err (.Busy command), before) ∨
    ∃ needed, read = ok (.Err (.Room command needed), before))

/-- An upper intake may advance the engine or return the original command. -/
def UpperIntake {S B H : Type} (before after : S) (command : Command B H)
    (read : Result (core.result.Result Unit (CommandRefused B H) × S)) : Prop :=
  read = ok (.Ok (), after) ∨ UpperRefusal before after command read

/-- The buffer of an outgoing head or final chunk, and the same command with a replacement. -/
def commandBuffer {B H : Type} (command : Command B H) : Option (B × (B → Command B H)) :=
  match command with
  | .Request head context method target version room kind wait =>
    some (room, fun b => .Request head context method target version b kind wait)
  | .Response head context version status reason room kind drain =>
    some (room, fun b => .Response head context version status reason b kind drain)
  | .FinishWith trailers room => some (room, fun b => .FinishWith trailers b)
  | _ => none

private def spanBytes (octets : Slice U8) (span : fictionet_codec.parse.Span) (n : Nat) : Prop :=
  ∃ view, fields.part octets span.start span.end = ok view ∧ n = view.length

/-- Each field uses its name, a colon and space, its value, and CRLF.
The section ends with an additional CRLF. -/
def FieldSectionBytes {H : Type} (headApi : fields.Head H) (head : H) (n : Nat) : Prop :=
  ∃ (bytes : Slice U8) (count : Usize) (lengths : List Nat),
    headApi.octets head = ok bytes ∧ headApi.fields head = ok count ∧
    lengths.length = count.val ∧
    (∀ (i : Usize), i.val < count.val → ∃ field nameLength valueLength,
      headApi.field head i = ok (some field) ∧ spanBytes bytes field.name nameLength ∧
      spanBytes bytes field.value valueLength ∧ lengths[i.val]? = some (nameLength + 2 + valueLength + 2)) ∧
    n = lengths.sum + 2

/-- The extra field written for an ordinary final response that closes the connection. -/
def AddsClose {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (headApi : fields.Head H) (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (status : U16) (version : fictionet_proto_http1.http1.start.Version)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (drain : Bool) : Prop :=
  ∃ exchange facts, connection.Rules.oldest s.rules = ok (some exchange) ∧
    fields.facts_of headApi head = ok facts ∧ 200 ≤ status.val ∧
    (exchange.asked ≠ .Connect ∨ 299 < status.val) ∧ facts.connection.close = false ∧
    rules.closes_response exchange facts kind version drain = ok true

/-- Count the serialized request or status line, fields, and final empty line.
For trailers the prefix is the zero chunk and CRLF. An added Connection: close
line contributes nineteen octets to a final response. -/
def CommandRoomBytes {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (headApi : fields.Head H) (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (command : Command B H) (n : Nat) : Prop :=
  match command with
  | .Request head _ method target _ _ _ _ =>
    ∃ octets m t f, headApi.octets head = ok octets ∧ spanBytes octets method m ∧
      spanBytes octets target t ∧ FieldSectionBytes headApi head f ∧
      n = m + 1 + t + 1 + 8 + 2 + f
  | .Response head _ version status reason _ kind drain =>
    ∃ octets r f extra, headApi.octets head = ok octets ∧ spanBytes octets reason r ∧
      FieldSectionBytes headApi head f ∧
      ((AddsClose headApi s head status version kind drain ∧ extra = 19) ∨
        (¬ AddsClose headApi s head status version kind drain ∧ extra = 0)) ∧
      n = 8 + 1 + 3 + 1 + r + 2 + f + extra
  | .FinishWith trailers _ =>
    ∃ f, FieldSectionBytes headApi trailers f ∧ n = 1 + 2 + f
  | _ => False

end Http1EnginePorts
