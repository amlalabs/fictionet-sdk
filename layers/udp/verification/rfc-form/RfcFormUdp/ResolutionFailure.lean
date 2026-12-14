import RfcFormUdp

/-! # Address Unreachable for a deferred UDP send

A joined resolution callback names the resolution that failed. Record a
report for each datagram waiting on that resolution (RFC 4861 §7.2.2).
The report can be queued later if a SEND result already occupies the slot.
A refill consumes one recorded datagram, and the existing SEND-error step
hands the result up. -/

set_option autoImplicit false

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

def PendingSend.requestAndSource (packet : PendingSend) : SendRequest × Option Address :=
  (packet.request, packet.reportedSource)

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

/-- A refill takes one pending packet whose recorded resolution failed.
It queues the result without producing an IP send or an upcall. The
host count accounts for the SEND result owed to the application. -/
inductive QueueResolutionError :
    Run → List PendingSend → Run → List PendingSend → Prop where
  | queue (run : Run) (packet : PendingSend) (before after : List PendingSend) (resolution : Nat)
      (failure : packet.resolution = .failed resolution)
      (room : run.errors = [])
      (pending : run.sending = (before ++ packet :: after).map PendingSend.requestAndSource) :
      QueueResolutionError run (before ++ packet :: after)
        { run with host := { run.host with sent := run.host.sent + 1 }
                   sending := (before ++ after).map PendingSend.requestAndSource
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

end Udp.Host
