import SshEngine.Run.Order
import SshEngine.Effect.Open

/-! # State needed to check the initial exchange

Before identification neither service queue can have an entry. Between
identification and the first KEXINIT we keep the lists even for ordinary
exchanges, since the caller may see the sent offer before the peer's.
Once a strict KEXINIT has been committed there can be at most one pair
of reply and NEWKEYS, in order. A full ring may keep just a prefix. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}

structure View (B N M : Type) where
  closed : Bool
  identified : Bool
  emptyBefore : Prop
  plain : Prop
  firstSession : Prop
  offer : Option (types.KexInit B)
  exchange : Option (engine.Exchange B N M)
  mode : engine.Strict
  queue : ring.Ring (types.Msg B N)

def view (s : engine.Server B W A N M) : View B N M where
  closed := s.closed
  identified := s.identification_sent
  emptyBefore := s.identification_sent = false → s.inbox.len.val = 0 ∧ s.arrivals.len.val = 0
  plain := s.send_material = none
  firstSession := s.session_id = none
  offer := s.first_offer
  exchange := s.exchange
  mode := s.strict
  queue := s.transport_ready

def Other : types.Msg B N → Prop
  | .Ignore _ | .Debug .. | .Unimplemented _ => True
  | _ => False

inductive Reply (key : B) (f : N) (sig : B) : List (types.Msg B N) → Prop where
  | dropped : Reply key f sig []
  | one : Reply key f sig [.KexdhReply key f sig]
  | both : Reply key f sig [.KexdhReply key f sig, .Newkeys]

variable (read : B → Slice U8) (peer own : types.KexInit B)

/-- While the first offer is unsent it can still be lost to a full
transport ring. When strict mode is possible nothing else may queue. -/
structure Waiting (begun : Bool) (sent queue : List (types.Msg B N)) : Prop where
  absent : firstOffer sent = none
  eligible : ∀ item ∈ queue, Other item ∨
    (begun = true ∧ ∃ msg, item = .Kexinit msg ∧ algorithms read msg = algorithms read own)
  quiet : Strict read peer own → sent = [] ∧
    (queue = [] ∨ (begun = true ∧ ∃ msg, queue = [.Kexinit msg]))

/-- The exchange's sending flags and the committed and outstanding lists. -/
inductive Flight (x : engine.Exchange B N M) : List (types.Msg B N) → List (types.Msg B N) → Prop where
  | waiting {sent queue} (unsent : x.own_sent = false) (noKeys : x.material = none)
      (order : Waiting read peer own true sent queue) : Flight x sent queue
  | sent {msg} (strict : Strict read peer own) (sent : x.own_sent = true)
      (noKeys : x.material = none) : Flight x [.Kexinit msg] []
  | answered {msg material queue key f sig} (strict : Strict read peer own)
      (sent : x.own_sent = true) (keys : x.material = some material)
      (order : Reply key f sig queue) : Flight x [.Kexinit msg] queue
  | replied {msg material key f sig queue} (strict : Strict read peer own)
      (sent : x.own_sent = true) (keys : x.material = some material)
      (order : queue = [] ∨ queue = [.Newkeys]) :
      Flight x [.Kexinit msg, .KexdhReply key f sig] queue

structure Talking (v : View B N M) (first : Option (types.KexInit B))
    (sent queue : List (types.Msg B N)) (x : engine.Exchange B N M) : Prop where
  live : v.closed = false
  identified : v.identified = true
  plain : v.plain
  current : v.exchange = some x
  same : algorithms read x.own = algorithms read own
  client : x.peer = first
  pending : first = none → v.firstSession ∧ x.skip_next = false
  strict : first ≠ none → Strict read peer own → v.mode = .On
  keys : x.sent_newkeys = false
  flight : Flight read peer own x sent queue

inductive Stage (v : View B N M) :
    Option (types.KexInit B) → Option (types.KexInit B) → List (types.Msg B N) → Prop where
  | cold (live : v.closed = false) (id : v.identified = false) (empty : v.emptyBefore)
      (plain : v.plain) (fresh : v.firstSession) (idle : v.exchange = none)
      (queue : ∃ n, Holds v.queue n []) : Stage v none none []
  | lists {offer sent n queue} (live : v.closed = false) (id : v.identified = true)
      (plain : v.plain) (fresh : v.firstSession) (idle : v.exchange = none)
      (fixed : v.offer = some offer) (holds : Holds v.queue n queue)
      (order : Waiting read peer offer false sent queue) : Stage v (some offer) none sent
  | talking {offer first sent n queue x} (holds : Holds v.queue n queue)
      (state : Talking read peer offer v first sent queue x) : Stage v (some offer) first sent
  | stopped {chosen first sent} (closed : v.closed = true)
      (safe : Correct read peer chosen sent) : Stage v chosen first sent
  | free {offer first sent} (safe : Free read peer offer sent) : Stage v (some offer) first sent

def Seen (chosen first : Option (types.KexInit B)) (s : engine.Server B W A N M)
    (outs : List (types.Msg B N)) : Prop :=
  ∃ sent, Output s outs sent ∧ Stage read peer (view s) chosen first sent

end SshEngine.StrictRun
