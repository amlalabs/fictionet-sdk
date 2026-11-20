module

public import AAuth.Identifiers

@[expose] public section

/-! draft-hardt-oauth-aauth-protocol-11 §§11.8.2 to 11.8.4: what an agent does
with each answer while it polls a pending URL. -/

namespace AAuth.Deferred

open Identifiers

/-- §11.8.2 `status`: "pending" while the request is waiting, "interacting"
    when the user has arrived at the interaction endpoint. -/
inductive Status where
  | pending | interacting
  deriving DecidableEq, Repr

/-- "Agents MUST treat unrecognized status values as 'pending' and continue
    polling." -/
def readStatus (status : Text) : Status :=
  if status = ['i', 'n', 't', 'e', 'r', 'a', 'c', 't', 'i', 'n', 'g'] then .interacting
  else .pending

/-- The answers to a poll that §11.8.4 lists, with the `Retry-After` seconds
    where the response carried the header. -/
inductive Answer where
  | ok
  | accepted (status : Text) (retryAfter : Option Nat)
  | denied
  | expired
  | gone
  | slowDown (retryAfter : Option Nat)
  | serverError
  | unreachable
  | unavailable (retryAfter : Option Nat)
  deriving DecidableEq, Repr

/-- What the agent does next. -/
inductive Next where
  /-- 200: "done — process response body". -/
  | finish
  /-- Poll the same URL again with GET, no sooner than this time. -/
  | poll (notBefore : Nat) (status : Status)
  /-- 403: "denied or abandoned — surface to user". -/
  | surface
  /-- 408: "expired — MAY initiate a fresh request". -/
  | mayStartFresh
  /-- 410: "gone — MUST NOT retry". -/
  | stop
  /-- 500: "server error — start over". -/
  | startOver
  /-- 502: "as_unreachable — fresh resource token, retry after backoff". -/
  | freshResourceToken
  deriving DecidableEq, Repr

/-- §11.8.3: "If a Retry-After header is not present, the default polling
    interval is 5 seconds." -/
def defaultInterval : Nat := 5

/-- The seconds the agent has added to its polling interval: "If the server
    responds with 429 Too Many Requests, the agent MUST increase its polling
    interval by 5 seconds (linear backoff ...)". -/
structure Polling where
  added : Nat := 0
  deriving DecidableEq, Repr

def wait (polling : Polling) (retryAfter : Option Nat) : Nat :=
  retryAfter.getD defaultInterval + polling.added

/-- §11.8.4, the branch after `GET Location`. "A non-202 response terminates
    polling", except that 429 and 503 direct the agent to back off and poll
    again. -/
def onAnswer (now : Nat) (polling : Polling) : Answer → Polling × Next
  | .ok => (polling, .finish)
  | .accepted status retryAfter =>
    (polling, .poll (now + wait polling retryAfter) (readStatus status))
  | .denied => (polling, .surface)
  | .expired => (polling, .mayStartFresh)
  | .gone => (polling, .stop)
  | .slowDown retryAfter =>
    let slower : Polling := ⟨polling.added + 5⟩
    (slower, .poll (now + wait slower retryAfter) .pending)
  | .serverError => (polling, .startOver)
  | .unreachable => (polling, .freshResourceToken)
  | .unavailable retryAfter => (polling, .poll (now + wait polling retryAfter) .pending)

/-- "The agent MUST respect Retry-After values": the next poll is never
    earlier than the header says. -/
theorem retry_after_respected (now seconds : Nat) (polling : Polling) (status : Text)
    (notBefore : Nat) (next : Status)
    (polled : (onAnswer now polling (.accepted status (some seconds))).2 = .poll notBefore next) :
    now + seconds ≤ notBefore := by
  simp only [onAnswer, wait, Option.getD_some, Next.poll.injEq] at polled
  omega

/-- After a 429 the interval is five seconds longer for this poll and every
    later one. -/
theorem slow_down_adds_five (now : Nat) (polling : Polling) (retryAfter : Option Nat) :
    (onAnswer now polling (.slowDown retryAfter)).1.added = polling.added + 5 ∧
    (onAnswer now polling (.slowDown retryAfter)).2 =
      .poll (now + retryAfter.getD defaultInterval + polling.added + 5) .pending := by
  simp [onAnswer, wait, Nat.add_assoc]

/-- 410: "MUST NOT retry". -/
theorem gone_never_polls (now : Nat) (polling : Polling) (notBefore : Nat) (status : Status) :
    (onAnswer now polling .gone).2 ≠ .poll notBefore status := by
  simp [onAnswer]

example : readStatus "interacting".toList = .interacting := by decide
example : readStatus "queued".toList = .pending := by decide

end AAuth.Deferred
