import RfcFormUdp.ResolutionFailure

/-! # UDP's RFC reading with recorded resolution events

Ordinary UDP events use the existing host rule. A deferred output can
record a resolution wait. A failure makes all of that resolution's
packets owe reports, and refilling the result slot takes one such debt. -/

set_option autoImplicit false

namespace Udp.Host

inductive ResolutionEvent (Message : Type) where
  | ordinary (event : Ev Message)
  | notice (input : ResolutionInput)
  | refill

/-- Keeps the per-occurrence annotations when an ordinary UDP event
takes, sends, or refuses a queued datagram. -/
def pendingSendsStep {Message : Type} (host : State) (event : Ev Message)
    (before after : List PendingSend) : Prop :=
  match event with
  | .step e r => after = before.map (PendingSend.after host e r)
  | .take _ req source slot => after = before ++ [⟨req, source, slot, .ready, false⟩]
  | .send _ req source _ | .failSend _ req source _ =>
      ∃ earlier packet later, before = earlier ++ packet :: later ∧
        packet.requestAndSource = (req, source) ∧ packet.ended = false ∧
        packet.resolution.isFailed = false ∧ after = earlier ++ later
  | .failEnded _ req source _ =>
      ∃ earlier packet later, before = earlier ++ packet :: later ∧
        packet.requestAndSource = (req, source) ∧ packet.ended = true ∧
        packet.resolution.isFailed = false ∧ after = earlier ++ later
  | _ => after = before

structure RunWithResolution where
  udp : Run
  pending : List PendingSend := []

def RunWithResolution.agrees (state : RunWithResolution) : Prop :=
  state.pending.map PendingSend.taken = state.udp.sending

def ResolutionEvent.step {Message : Type} (facts : Facts) (before : RunWithResolution)
    (event : ResolutionEvent Message) (after : RunWithResolution) : Prop :=
  before.agrees ∧ after.agrees ∧
    match event with
    | .ordinary e =>
        e.Factual facts before.udp ∧ RunStep before.udp e after.udp ∧
        pendingSendsStep before.udp.host e before.pending after.pending
    | .notice input =>
        after.udp = before.udp ∧ ResolutionStep before.pending input after.pending
    | .refill =>
        QueueResolutionError before.udp before.pending after.udp after.pending

def ResolutionEvent.below {Message : Type} :
    ResolutionEvent Message → List (Sum (FromIp Message) ResolutionInput)
  | .ordinary e => e.below.map Sum.inl
  | .notice input => [.inr input]
  | .refill => []

def ResolutionEvent.above {Message : Type} : ResolutionEvent Message → List Call
  | .ordinary e => e.above
  | _ => []

def ResolutionEvent.up {Message : Type} : ResolutionEvent Message → List (Up Message)
  | .ordinary e => e.up
  | _ => []

def ResolutionEvent.down {Message : Type} : ResolutionEvent Message → List ToIp
  | .ordinary e => e.down
  | _ => []

/-- The existing host rules with the resolution inputs retained in the
RFC trace. A recorded failure alone produces no application result. -/
def formWithResolution (Message : Type) (facts : Facts) :
    Machines.Rfc (ResolutionEvent Message) (Sum (FromIp Message) ResolutionInput)
      (Up Message) Call ToIp :=
  Machines.Rfc.ofSteps
    (fun q : RunWithResolution => facts.Coherent ∧
      q = { udp := { host := { ports := [] }, sockets := facts.sockets } })
    (ResolutionEvent.step facts)
    (fun q => q.pending = [] ∧ q.udp.errors = [])
    ResolutionEvent.below ResolutionEvent.above ResolutionEvent.up ResolutionEvent.down (fun _ => none)

/-- Neither recording a notice nor moving one debt into the report slot
emits an application result. The existing delivery event emits it. -/
theorem resolution_report_delivery {Message : Type} {reason : StackBoundary.SendRefusal} :
    (ResolutionEvent.refill : ResolutionEvent Message).up = [] ∧
    (ResolutionEvent.ordinary (.deliverError reason) : ResolutionEvent Message).up =
      [.result (.sendError (.passedUp reason))] :=
  ⟨rfl, rfl⟩

end Udp.Host
