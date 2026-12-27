module
public import Http1Engine.Effect.Core.Queue
@[expose] public section

/-! # Pure shared types and helpers for `Effect/Http1/*`

No translated functions are unfolded in this file. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Pushed Benign)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- Fields kept by pure queue/bookkeeping helpers (`send`, `cancel_requests`,
`active`, `emit`, `abandon_response`, `unpark`). -/
structure SameCore (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  server : s'.server = s.server
  config : s'.config = s.config
  rules : s'.rules = s.rules
  read : s'.read = s.read
  write : s'.write = s.write
  connection : s'.connection = s.connection
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  carry : s'.carry = s.carry
  below : s'.below = s.below
  exchanges : s'.exchanges = s.exchanges
  oldest : s'.oldest = s.oldest
  handoff : s'.pending_handoff = s.pending_handoff

theorem SameCore.refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : SameCore s s :=
  { server := rfl, config := rfl, rules := rfl, read := rfl, write := rfl, connection := rfl
    decoder := rfl, reading := rfl, segment := rfl, carry := rfl, below := rfl
    exchanges := rfl, oldest := rfl, handoff := rfl }

theorem SameCore.of_rfl {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : s'.server = s.server := by rfl) (h2 : s'.config = s.config := by rfl)
    (h3 : s'.rules = s.rules := by rfl) (h4 : s'.read = s.read := by rfl)
    (h5 : s'.write = s.write := by rfl) (h6 : s'.connection = s.connection := by rfl)
    (h7 : s'.decoder = s.decoder := by rfl) (h8 : s'.reading = s.reading := by rfl)
    (h9 : s'.segment = s.segment := by rfl) (h10 : s'.carry = s.carry := by rfl)
    (h11 : s'.below = s.below := by rfl) (h12 : s'.exchanges = s.exchanges := by rfl)
    (h13 : s'.oldest = s.oldest := by rfl) (h14 : s'.pending_handoff = s.pending_handoff := by rfl) :
    SameCore s s' :=
  { server := h1, config := h2, rules := h3, read := h4, write := h5, connection := h6,
    decoder := h7, reading := h8, segment := h9, carry := h10, below := h11,
    exchanges := h12, oldest := h13, handoff := h14 }

theorem SameCore.trans {s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : SameCore s1 s2) (h2 : SameCore s2 s3) : SameCore s1 s3 where
  server := h2.server.trans h1.server
  config := h2.config.trans h1.config
  rules := h2.rules.trans h1.rules
  read := h2.read.trans h1.read
  write := h2.write.trans h1.write
  connection := h2.connection.trans h1.connection
  decoder := h2.decoder.trans h1.decoder
  reading := h2.reading.trans h1.reading
  segment := h2.segment.trans h1.segment
  carry := h2.carry.trans h1.carry
  below := h2.below.trans h1.below
  exchanges := h2.exchanges.trans h1.exchanges
  oldest := h2.oldest.trans h1.oldest
  handoff := h2.handoff.trans h1.handoff

/-- An engine event that is neither a head, content, end-of-message, `Incomplete` error,
nor `Event.Interim`. -/
def QuietEvt {B : Type} (e : Event B) : Prop :=
  Benign e ∧
  match e with
  | Event.Interim _ _ _ => False
  | _ => True

/-- Pure length of an optional span. -/
def spanLen : Option fictionet_codec.parse.Span → Nat
  | none => 0
  | some sp => sp.«end».val - sp.start.val

/-- An engine event is neither `Event.ResponseHead` nor `Event.Interim`. -/
def NoRespEvt {B : Type} (e : Event B) : Prop :=
  match e with
  | Event.ResponseHead _ _ _ => False
  | Event.Interim _ _ _ => False
  | _ => True

theorem noRespEvt_of_quiet {B : Type} {e : Event B} (h : QuietEvt e) : NoRespEvt e := by
  cases e <;> first | exact trivial | (simp [QuietEvt, Benign] at h)

/-- Shared postcondition for client transitions that emit events and then call `close`. -/
structure ClientPreClosePost
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  mid : Http1 B H K C HEAD LINES PENDING USER WIRE
  core : SameCore s mid
  close : rules.Http1.close aR aM cB hH kK cC mid = ok s'
  user_push : ∃ es, Pushed s.user mid.user es ∧ ∀ e ∈ es, NoRespEvt e
  user_non_head : ∃ es, Pushed s.user mid.user es ∧
    ∀ e ∈ es, Benign e ∨ ∃ n, e = Event.Error n fictionet_engine_http1.Error.Incomplete

/-- User-event push summary for a client response head (`ResponseHead` or `Interim`). -/
structure ClientHeadPush (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (respSt interimSt : Option U16) where
  es : List (Event B)
  pushed : Pushed s.user s'.user es
  on_resp : ∀ num st eff, Event.ResponseHead num st eff ∈ es → respSt = some st
  on_interim : ∀ num st eff, Event.Interim num st eff ∈ es → interimSt = some st

end Http1EngineRuns
