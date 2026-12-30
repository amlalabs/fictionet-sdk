import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_start_inform
import DhcpEngine.Effect.Result

/-! # `Client::start_inform`, the one place proofs read it

Form: Run + iff (`StartInformRun`, `start_inform_effect`).

`start_inform` starts an INFORM exchange for `address` (RFC 2131 §3.4): a
new transaction from the client in INFORMING, counted from now, with the
known server not yet tried; then the DHCPINFORM queued (`Client.emit`) and
the first retransmission timed (`Client.schedule_retry`).

`start_inform_effect` states a run as `StartInformRun`. It is the only
proof that unfolds `Client.start_inform`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A run of `Client::start_inform`: the three calls it makes and what
they answered. -/
inductive StartInformRun (c : Client B M O Q V W S) (entropy : E)
  (address : core.net.ip_addr.Ipv4Addr) :
    Client B M O Q V W S → Prop
  | run {c₁ c₂ c₃ : Client B M O Q V W S}
      (transaction : Client.new_transaction asRef cl inst EInst
        { c with phase := Phase.Informing, last_xid := none, started_at := c.now,
                 known_tried := false, inform_address := some address } entropy = ok c₁)
      (emit : Client.emit asRef cl inst c₁ (Kind.Inform address) = ok c₂)
      (retry : Client.schedule_retry asRef cl inst EInst c₂ entropy = ok c₃) :
      StartInformRun c entropy address c₃

/-- The effect lemma of `Client::start_inform`. -/
theorem start_inform_effect (c : Client B M O Q V W S) (entropy : E)
    (address : core.net.ip_addr.Ipv4Addr)
    (c' : Client B M O Q V W S) :
    Client.start_inform asRef cl inst EInst c entropy address = ok c' ↔
      StartInformRun asRef cl inst EInst c entropy address c' := by
  constructor
  · intro h
    unfold Client.start_inform at h
    obtain ⟨c₁, h1, h⟩ := bind_eq_ok.mp h
    obtain ⟨c₂, h2, h⟩ := bind_eq_ok.mp h
    exact .run h1 h2 h
  · intro run
    cases run with
    | run h1 h2 h3 =>
      unfold Client.start_inform
      rw [h1, bind_ok, h2, bind_ok, h3]

end DhcpEffect
