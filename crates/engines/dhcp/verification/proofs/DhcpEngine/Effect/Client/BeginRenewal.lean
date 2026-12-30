import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_begin_renewal
import DhcpEngine.Effect.Result

/-! # `Client::begin_renewal`, the one place proofs read it

Form: one equation lemma (`begin_renewal_eq`), since the call always answers.

`begin_renewal` starts a RENEWING (or, `rebinding`, REBINDING) exchange:
a new 'xid' from the client in the new phase, the start kept only when a
RENEWING client starts rebinding (`renewStart`), then the lease's DHCPREQUEST
queued (`renewKind`) and the retransmission moment set toward T2 or the
expiry (`renewTarget`). `begin_renewal_eq` is the only proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The phase an exchange of renewal starts in. -/
def renewPhase (rb : Bool) : Phase := if rb then .Rebinding else .Renewing

/-- When the exchange counts from: kept by a RENEWING client starting to
rebind, else now. -/
def renewStart (c : Client B M O Q V W S) (rb : Bool) : U64 :=
  match c.phase with
  | .Renewing => if rb then c.started_at else c.now
  | _ => c.now

/-- The message the exchange sends for the lease. -/
def renewKind (c : Client B M O Q V W S) (rb : Bool) : Kind :=
  match c.lease with
  | none => if rb then .Rebind DhcpAddress.unspecified
    else .Renew DhcpAddress.unspecified DhcpAddress.unspecified
  | some l => if rb then .Rebind l.configuration.address
    else .Renew l.configuration.address l.server

/-- The moment the retransmissions aim at: the expiry when rebinding, T2
when renewing. -/
def renewTarget (c : Client B M O Q V W S) (rb : Bool) : Option U64 :=
  match c.lease with
  | none => none
  | some l => if rb then l.expires else l.t2

/-- The effect lemma of `Client::begin_renewal`: `new_transaction` from the
client in the new phase, then `emit` of the lease's message, then
`schedule_renewal` toward its target. -/
theorem begin_renewal_eq (c : Client B M O Q V W S) (entropy : E) (rb : Bool) :
    Client.begin_renewal asRef cl inst EInst c entropy rb = (do
      let c1 ← Client.new_transaction asRef cl inst EInst
        { c with phase := renewPhase rb, started_at := renewStart c rb } entropy
      let c2 ← Client.emit asRef cl inst c1 (renewKind c rb)
      Client.schedule_renewal asRef cl inst EInst c2 entropy (renewTarget c rb)) := by
  unfold Client.begin_renewal renewKind renewTarget
  cases hl : c.lease <;> cases hp : c.phase <;> cases rb <;>
    simp [renewPhase, renewStart, hp]

end DhcpEffect
