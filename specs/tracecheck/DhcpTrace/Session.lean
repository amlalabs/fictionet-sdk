module

public import DhcpTrace.Decide
import all DhcpTrace.Decide

/-! A whole captured DHCP session on one link, every datagram checked.

`LeaseCapture` fixes one exchange of seven datagrams. Real clients and
servers also retransmit, rebind, decline and inform, so a session here is
the list of captured datagrams in order, each with the role it plays. A
role names the earlier datagrams its rules refer to by position: a
selecting REQUEST names the OFFER it accepts and the DISCOVER that OFFER
answered (RFC 2131 §3.1 step 3, §4.3.2), a reply names the request it
answers (Table 3), and a renewing, rebinding, declining or releasing
client names the DHCPACK that gave it its address (§4.3.2, §4.4.4 to
§4.4.6). Each datagram then meets the same `FromClient` or `FromServer`
relation the fixed captures use, every datagram meets `WireConforms`, and
the client's messages together meet `ClientSessionMust`. -/

@[expose] public section

namespace DhcpTrace
open Dhcp

inductive Role where
  | discover
  /-- The OFFER accepted and the DISCOVER it answered. -/
  | selecting (offer discover : Nat)
  /-- The address the client remembers from an earlier lease. -/
  | initReboot (known : IPv4)
  /-- The DHCPACK of the lease being extended or given up. -/
  | renewing (ack : Nat)
  | rebinding (ack : Nat)
  | decline (ack : Nat)
  | release (ack : Nat)
  | inform (addr : IPv4)
  /-- The request answered. -/
  | offer (req : Nat)
  | ackRequest (req : Nat)
  | ackInform (req : Nat)
  | nak (req : Nat)
  deriving DecidableEq, Repr

def Role.fromClient : Role → Bool
  | .offer _ | .ackRequest _ | .ackInform _ | .nak _ => false
  | _ => true

structure Step where
  role : Role
  datagram : Datagram

def msgAt (steps : List Step) (i : Nat) : Option Message :=
  steps[i]?.bind fun s => match decode s.datagram.wire with
    | .ok rd => some rd.msg
    | .error _ => none

def withStep (steps : List Step) (i : Nat) (P : Step → Prop) : Prop :=
  match steps[i]? with
  | some s => P s
  | none => False

def withMsgAt (steps : List Step) (i : Nat) (P : Message → Prop) : Prop :=
  match msgAt steps i with
  | some m => P m
  | none => False

def RoleOk (link : Link) (steps : List Step) (d : Datagram) : Role → Prop
  | .discover => FromClient link (.discover d.destination.dstIp) d
  | .selecting o q =>
    withStep steps q fun disc => withMsgAt steps q fun dm => withMsgAt steps o fun off =>
      FromClient link (.requestSelecting off dm.secs disc.datagram.destination.dstIp false) d
  | .initReboot a => FromClient link (.requestInitReboot a) d
  | .renewing k => withMsgAt steps k fun ack =>
      FromClient link (.requestRenewing ack.yiaddr link.serverIp) d
  | .rebinding k => withMsgAt steps k fun ack => FromClient link (.requestRebinding ack.yiaddr) d
  | .decline k => withMsgAt steps k fun ack =>
      FromClient link (.decline ack.yiaddr link.serverIp) d
  | .release k => withMsgAt steps k fun ack =>
      FromClient link (.release ack.yiaddr link.serverIp) d
  | .inform a => FromClient link (.inform a) d
  | .offer r => withMsgAt steps r fun req => FromServer link (.offer req) d
  | .ackRequest r => withMsgAt steps r fun req => FromServer link (.ackRequest req) d
  | .ackInform r => withMsgAt steps r fun req => FromServer link (.ackInform req) d
  | .nak r => withMsgAt steps r fun req => FromServer link (.nak req) d

def clientDatagrams (steps : List Step) : List Datagram :=
  (steps.filter (·.role.fromClient)).map (·.datagram)

def SessionConforms (link : Link) (steps : List Step) : Prop :=
  (∀ s ∈ steps, WireConforms s.datagram) ∧
  ClientSessionMust (clientMessages (clientDatagrams steps)) ∧
  ∀ i (h : i < steps.length), RoleOk link steps steps[i].datagram steps[i].role

@[no_expose] instance (steps : List Step) (i : Nat) (P : Step → Prop) [DecidablePred P] :
    Decidable (withStep steps i P) := by
  unfold withStep
  split <;> infer_instance

@[no_expose] instance (steps : List Step) (i : Nat) (P : Message → Prop) [DecidablePred P] :
    Decidable (withMsgAt steps i P) := by
  unfold withMsgAt
  split <;> infer_instance

@[no_expose] instance (link : Link) (steps : List Step) (d : Datagram) (r : Role) :
    Decidable (RoleOk link steps d r) := by
  cases r <;> dsimp only [RoleOk] <;> infer_instance

@[no_expose] instance (link : Link) (steps : List Step) : Decidable (SessionConforms link steps) := by
  unfold SessionConforms
  infer_instance

def checkSession (link : Link) (steps : List Step) : Bool := decide (SessionConforms link steps)

theorem checkSession_sound {link : Link} {steps : List Step}
    (h : checkSession link steps = true) : SessionConforms link steps := of_decide_eq_true h

theorem checkSession_complete {link : Link} {steps : List Step}
    (h : SessionConforms link steps) : checkSession link steps = true := decide_eq_true h

end DhcpTrace
