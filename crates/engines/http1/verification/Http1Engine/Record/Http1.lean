module
public import FictionetEngineHttp1
@[expose] public section

/-! # Field-indexed parts of `Http1`

Each field of `Http1` is named by `Http1Part`. `Http1SameExcept S s s'` says `s`
and `s'` agree on every field not in `S`, so step and frame proofs state which
fields change and inherit equality on the rest without listing all 31 fields. -/

open Aeneas.Std fictionet_engine_http1

namespace Http1Engine.Record

inductive Http1Part where
  | config
  | clock
  | server
  | decoder
  | encoder
  | read
  | write
  | rules
  | exchanges
  | oldest
  | handed
  | pending_handoff
  | now
  | last_activity
  | wire
  | front
  | wire_octets
  | user
  | user_octets
  | parked
  | abandoned
  | segment
  | carry
  | head_at
  | field_rows
  | visible_fields
  | below
  | overrun
  | connection
  | reading
  | history
  deriving DecidableEq

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- `s` and `s'` agree on the field named by `p`. -/
def Http1Part.Same (p : Http1Part)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  match p with
  | .config => s'.config = s.config
  | .clock => s'.clock = s.clock
  | .server => s'.server = s.server
  | .decoder => s'.decoder = s.decoder
  | .encoder => s'.encoder = s.encoder
  | .read => s'.read = s.read
  | .write => s'.write = s.write
  | .rules => s'.rules = s.rules
  | .exchanges => s'.exchanges = s.exchanges
  | .oldest => s'.oldest = s.oldest
  | .handed => s'.handed = s.handed
  | .pending_handoff => s'.pending_handoff = s.pending_handoff
  | .now => s'.now = s.now
  | .last_activity => s'.last_activity = s.last_activity
  | .wire => s'.wire = s.wire
  | .front => s'.front = s.front
  | .wire_octets => s'.wire_octets = s.wire_octets
  | .user => s'.user = s.user
  | .user_octets => s'.user_octets = s.user_octets
  | .parked => s'.parked = s.parked
  | .abandoned => s'.abandoned = s.abandoned
  | .segment => s'.segment = s.segment
  | .carry => s'.carry = s.carry
  | .head_at => s'.head_at = s.head_at
  | .field_rows => s'.field_rows = s.field_rows
  | .visible_fields => s'.visible_fields = s.visible_fields
  | .below => s'.below = s.below
  | .overrun => s'.overrun = s.overrun
  | .connection => s'.connection = s.connection
  | .reading => s'.reading = s.reading
  | .history => s'.history = s.history

/-- `s` and `s'` agree on every field outside `changed`. -/
def Http1SameExcept (changed : List Http1Part)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  ∀ p : Http1Part, p ∉ changed → p.Same s s'

theorem Http1Part.Same.refl (p : Http1Part)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : p.Same s s := by
  cases p <;> rfl

theorem Http1Part.Same.symm {p : Http1Part}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (h : p.Same s s') : p.Same s' s := by
  cases p <;> exact Eq.symm h

theorem Http1Part.Same.trans {p : Http1Part}
    {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : p.Same s s1) (h2 : p.Same s1 s2) : p.Same s s2 := by
  cases p <;> exact Eq.trans h2 h1

theorem Http1SameExcept.refl (changed : List Http1Part)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Http1SameExcept changed s s :=
  fun p _ => Http1Part.Same.refl p s

theorem Http1SameExcept.symm {changed : List Http1Part}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1SameExcept changed s s') : Http1SameExcept changed s' s :=
  fun p hp => (h p hp).symm

theorem Http1SameExcept.trans {S1 S2 : List Http1Part}
    {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : Http1SameExcept S1 s s1) (h2 : Http1SameExcept S2 s1 s2) :
    Http1SameExcept (S1 ++ S2) s s2 := fun p hp => by
  have hp1 : p ∉ S1 := fun hm => hp (List.mem_append_left S2 hm)
  have hp2 : p ∉ S2 := fun hm => hp (List.mem_append_right S1 hm)
  exact (h1 p hp1).trans (h2 p hp2)

theorem Http1SameExcept.mono {S1 S2 : List Http1Part}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (hsub : ∀ p ∈ S1, p ∈ S2) (h : Http1SameExcept S1 s s') :
    Http1SameExcept S2 s s' :=
  fun p hp => h p (fun hm => hp (hsub p hm))

end Http1Engine.Record
