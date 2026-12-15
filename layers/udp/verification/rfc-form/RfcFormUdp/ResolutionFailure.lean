import RfcFormUdp

/-! # Address Unreachable for a deferred UDP send

A joined resolution callback names the resolution that failed. Record a
report for each datagram waiting on that resolution (RFC 4861 §7.2.2).
The report can be queued later if a SEND result already occupies the slot.
A refill consumes one recorded datagram, and the existing SEND-error step
hands the result up. -/

set_option autoImplicit false

open Aeneas.Std

namespace Udp.Host

/-- What the joined history records about a pending send. -/
inductive SendResolution where
  | ready
  | waiting (resolution : Nat)
  | failed (resolution : Nat)

/-- The resolution belongs to this send occurrence. Equal send requests
may occupy different positions and have different resolution histories. -/
structure PendingSend where
  request : SendRequest
  reportedSource : Option Address
  resolution : SendResolution
  /-- The bootstrap permission it was made under has ended (`Taken.ended`). -/
  ended : Bool := false

def PendingSend.requestAndSource (packet : PendingSend) : SendRequest × Option Address :=
  (packet.request, packet.reportedSource)

/-- The send taken this occurrence stands for. -/
def PendingSend.taken (packet : PendingSend) : Taken :=
  ⟨packet.request, packet.reportedSource, packet.ended⟩

/-- An occurrence after the event `e` with result `r` on the host `st`: ended
when it was, or when `e` ends it (`EndsSend`, as `Taken.after`). -/
def PendingSend.after {Message : Type} (st : State) (e : Event Message) (r : Result Message)
    (packet : PendingSend) : PendingSend :=
  { packet with ended := packet.ended || EndsSend st e r packet.request }

theorem PendingSend.taken_after {Message : Type} (st : State) (e : Event Message)
    (r : Result Message) (packet : PendingSend) :
    (packet.after st e r).taken = packet.taken.after st e r := rfl

def SendResolution.recordFailure (notice : Nat) : SendResolution → SendResolution
  | .waiting resolution => if resolution = notice then .failed resolution else .waiting resolution
  | other => other

/-- Any failed packet either retained its earlier failure or was waiting
on this specific notice. -/
theorem SendResolution.recordFailure_eq_failed {state : SendResolution} {notice resolution : Nat} :
    state.recordFailure notice = .failed resolution ↔
      state = .failed resolution ∨ (state = .waiting resolution ∧ resolution = notice) := by
  cases state with
  | ready | failed _ => simp [recordFailure]
  | waiting waiting =>
    by_cases matched : waiting = notice
    · subst waiting
      simp [recordFailure, eq_comm]
    · constructor
      · simp [recordFailure, matched]
      · rintro (impossible | ⟨equal, same⟩)
        · cases impossible
        · cases equal
          exact False.elim (matched same)

/-- Every packet attached to this resolution now owes a report. Packets
already marked retain the resolution for which their report is owed. -/
def recordResolutionFailure (notice : Nat) (pending : List PendingSend) : List PendingSend :=
  pending.map fun packet =>
    { packet with resolution := packet.resolution.recordFailure notice }

theorem recordResolutionFailure_keeps_sends (notice : Nat) (pending : List PendingSend) :
    (recordResolutionFailure notice pending).map PendingSend.requestAndSource =
      pending.map PendingSend.requestAndSource := by
  simp [recordResolutionFailure, List.map_map, Function.comp_def, PendingSend.requestAndSource]

/-- The occurrence chosen for a deferred send remains in the queue.
Only its resolution changes. -/
inductive WaitOnResolution (token : Nat) :
    List PendingSend → List PendingSend → Prop where
  | wait (before after : List PendingSend) (packet : PendingSend)
      (ipv6 : packet.request.destination.isV4 = false) :
      WaitOnResolution token (before ++ packet :: after)
        (before ++ { packet with resolution := .waiting token } :: after)

def SendResolution.isFailed : SendResolution → Bool
  | .failed _ => true
  | _ => false

def SendResolution.waitsOn (token : Nat) : SendResolution → Bool
  | .waiting other => other == token
  | _ => false

/-- The abstract sends still eligible to reach IP. Failed heads may stay
in their physical rows while they owe a report. -/
def sendsStillPending (pending : List PendingSend) : List PendingSend :=
  pending.filter fun packet => !packet.resolution.isFailed

/-- The reports still owed outside the single translated SEND-result slot. -/
def reportsStillOwed (pending : List PendingSend) : List PendingSend :=
  pending.filter fun packet => packet.resolution.isFailed

/-- A notice accounts for every matching packet once. Earlier failures
stay owed, and all the newly owed reports leave the pending-send view. -/
theorem recordResolutionFailure_counts (token : Nat) (pending : List PendingSend) :
    let next := recordResolutionFailure token pending
    (reportsStillOwed next).length =
      (reportsStillOwed pending).length +
        (pending.filter fun packet => packet.resolution.waitsOn token).length ∧
    (sendsStillPending next).length +
        (pending.filter fun packet => packet.resolution.waitsOn token).length =
      (sendsStillPending pending).length := by
  induction pending with
  | nil => exact ⟨rfl, rfl⟩
  | cons packet rest ih =>
    rcases packet with ⟨req, source, state, ended⟩
    cases state with
    | ready | failed _ =>
      simp [recordResolutionFailure, reportsStillOwed, sendsStillPending, SendResolution.recordFailure,
        SendResolution.isFailed, SendResolution.waitsOn] at ih ⊢
      omega
    | waiting other =>
      by_cases same : other = token <;>
        simp [recordResolutionFailure, reportsStillOwed, sendsStillPending, SendResolution.recordFailure,
          SendResolution.isFailed, SendResolution.waitsOn, same] at ih ⊢ <;> omega

/-- A refill takes one pending packet whose recorded resolution failed.
It queues the result without producing an IP send or an upcall. The
host count accounts for the SEND result owed to the application. -/
inductive QueueResolutionError :
    Run → List PendingSend → Run → List PendingSend → Prop where
  | queue (run : Run) (packet : PendingSend) (before after : List PendingSend) (resolution : Nat)
      (failure : packet.resolution = .failed resolution)
      (room : run.errors = [])
      (pending : run.sending = (before ++ packet :: after).map PendingSend.taken) :
      QueueResolutionError run (before ++ packet :: after)
        { run with host := { run.host with sent := run.host.sent + 1 }
                   sending := (before ++ after).map PendingSend.taken
                   errors := [.addressUnreachable6] }
        (before ++ after)

/-- A refill leaves a SEND result owed to the application. -/
theorem QueueResolutionError.errors_le_sent {run next : Run} {pending remaining : List PendingSend}
    (step : QueueResolutionError run pending next remaining) :
    next.errors.length ≤ next.host.sent := by
  cases step
  simp

/-- A refill consumes one packet and its failure, including when
several packets share a resolution. -/
theorem QueueResolutionError.consumes_one {run next : Run} {pending remaining : List PendingSend}
    (step : QueueResolutionError run pending next remaining) :
    next.sending.length + 1 = run.sending.length ∧ remaining.length + 1 = pending.length := by
  cases step with
  | queue _ _ _ _ _ _ pendingSends =>
    simp only [pendingSends, List.length_map, List.length_append, List.length_cons]
    omega

/-- The two resolution inputs UDP records from the layer below. -/
inductive ResolutionInput where
  | waiting (token : Nat)
  | failed (token : Nat)

/-- Waiting attaches the token to the selected occurrence. Failure moves
every matching occurrence from pending sends to reports owed. The physical
report slot can be filled by a separate `QueueResolutionError` step. -/
inductive ResolutionStep : List PendingSend → ResolutionInput → List PendingSend → Prop where
  | waiting {pending next : List PendingSend} {token : Nat}
      (recorded : WaitOnResolution token pending next) :
      ResolutionStep pending (.waiting token) next
  | failed (pending : List PendingSend) (token : Nat) :
      ResolutionStep pending (.failed token) (recordResolutionFailure token pending)

theorem ResolutionStep.keeps_requests {pending next : List PendingSend} {notice : ResolutionInput}
    (step : ResolutionStep pending notice next) :
    next.map PendingSend.requestAndSource = pending.map PendingSend.requestAndSource := by
  cases step with
  | waiting recorded =>
    cases recorded
    simp [PendingSend.requestAndSource]
  | failed token =>
    exact recordResolutionFailure_keeps_sends token pending

/-- Each occurrence recorded waiting on a failed token owes one result.
The result is still owed when a different SEND result occupies the slot. -/
theorem ResolutionStep.failed_accounts_for_waiters {pending next : List PendingSend} {token : Nat}
    (step : ResolutionStep pending (.failed token) next) :
    (reportsStillOwed next).length =
      (reportsStillOwed pending).length + (pending.filter fun packet => packet.resolution.waitsOn token).length ∧
    (sendsStillPending next).length + (pending.filter fun packet => packet.resolution.waitsOn token).length =
      (sendsStillPending pending).length := by
  cases step
  exact recordResolutionFailure_counts token pending

end Udp.Host
