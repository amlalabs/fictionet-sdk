import Http1Engine.TimeoutSpec

/-! # Return of the public HTTP/1 calls

A run starts at a successful public constructor. Every subsequent call
that can change the engine is a take on either port (including a refusal),
a give on either port, a step with either answer, or rest. Read-only
calls may be inserted anywhere and leave that same engine in place. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- A protocol refusal and a constructor returning none are both normal returns. -/
def Returns {α : Type} (call : Result α) : Prop := ∃ value, call = ok value

/-- The caller supplies storage, cloning, head access, the clock and HTTP knowledge.
Only termination of these operations is required. -/
structure Supplied : Prop where
  read : ∀ b, Returns (aR.as_ref b)
  write : ∀ b, Returns (aM.as_mut b)
  clone : ∀ b, Returns (cB.clone b)
  head : ∀ h, Returns (hH.octets h) ∧ Returns (hH.fields h) ∧ ∀ i, Returns (hH.field h i)
  date : ∀ c t, Returns (cC.date c t)
  knowledge : ∀ k,
    (∀ nm, Returns (kK.list_based k nm) ∧ Returns (kK.connection_specific k nm) ∧
      Returns (kK.end_to_end k nm) ∧ Returns (kK.trailer_allowed k nm)) ∧
    (∀ nm value, Returns (kK.sensitive_field k nm value)) ∧
    (∀ proto, Returns (kK.other_default_port k proto) ∧ Returns (kK.honors_request k proto)) ∧
    (∀ below above, Returns (kK.layer_below k below above)) ∧
    (∀ actual offered, Returns (kK.prefers k actual offered))

/-- Each public method, with arbitrary arguments at this state. -/
structure AtState (s : Engine) : Prop where
  live : Returns (Http1.live aR aM cB hH kK cC s)
  overrun : Returns (Http1.impl.overrun aR aM cB hH kK cC s)
  request : Returns (Http1.request aR aM cB hH kK cC s)
  response : Returns (Http1.response aR aM cB hH kK cC s)
  fields : Returns (Http1.fields aR aM cB hH kK cC s)
  field : ∀ i, Returns (Http1.field aR aM cB hH kK cC s i)
  octets : Returns (Http1.octets aR aM cB hH kK cC s)
  admits : Returns (Http1.admits aR aM cB hH kK cC s)
  holds_up : Returns (rules.Http1.holds_up aR aM cB hH kK cC s)
  holds_down : Returns (rules.Http1.holds_down aR aM cB hH kK cC s)
  room_below : Returns (rules.Http1.room_below aR aM cB hH kK cC s)
  room_above : Returns (rules.Http1.room_above aR aM cB hH kK cC s)
  wake : Returns (rules.Http1.wake aR aM cB hH kK cC s)
  rest : Returns (Http1.rest aR aM cB hH kK cC s)
  give_above : Returns (Http1.give_above aR aM cB hH kK cC s)
  give_below : Returns (Http1.give_below aR aM cB hH kK cC s)
  take_above : ∀ t cmd, Returns (Http1.take_above aR aM cB hH kK cC s t cmd)
  take_below : ∀ t ev, Returns (Http1.take_below aR aM cB hH kK cC s t ev)
  step : ∀ t, Returns (Http1.step aR aM cB hH kK cC s t)

/-- Construction returns for all inputs. From every successful construction
and every prefix of public calls, each next call returns. -/
def PublicReturns (HEAD LINES PENDING USER WIRE : Usize) : Prop :=
  (∀ opened cfg server knowledge clock,
    Returns (Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened cfg server knowledge clock)) ∧
  (Supplied aR aM cB hH kK cC →
    ∀ (cfg : Config) (opened : Time) turns (s : Http1 B H K C HEAD LINES PENDING USER WIRE),
      Http1Timeout.Run (Http1Timeout.native aR aM cB hH kK cC) cfg opened turns s →
      AtState aR aM cB hH kK cC s)

end Http1EngineReturns
