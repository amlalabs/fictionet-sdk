import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_reboot_address
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_start

/-! # `Client::start`, the one place proofs read it

Form: Run + iff (`StartRun`, `start_effect`).

`start` begins an exchange from INIT or INIT-REBOOT (RFC 2131 §4.4.1,
§4.4.2): counted from now, the offer table emptied
(`Client.clear_offers`), a new transaction with no 'xid' kept
(`Client.new_transaction`); then a DHCPREQUEST for the remembered address
in REBOOTING (`Client.reboot_address`), or a DHCPDISCOVER in SELECTING to
the known server or broadcast (`Client.known_or_broadcast`); and the first
retransmission timed (`Client.schedule_retry`).

`start_effect` states a run as `StartRun`. It is the only proof that
unfolds `Client.start`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A run of `Client::start`: one constructor per message it sends. -/
inductive StartRun (c : Client B M O Q V W S) (entropy : E) :
    Client B M O Q V W S → Prop
  | discover {c₁ c₂ c₃ c₄ : Client B M O Q V W S} {dest : core.net.ip_addr.Ipv4Addr}
      (clear : Client.clear_offers asRef cl inst { c with started_at := c.now } = ok c₁)
      (transaction : Client.new_transaction asRef cl inst EInst
        { c₁ with choose_at := none, last_xid := none } entropy = ok c₂)
      (reboot : Client.reboot_address asRef cl inst c₂ = ok none)
      (destination : Client.known_or_broadcast asRef cl inst
        { c₂ with phase := Phase.Selecting, discover_secs := 0#u16, remembered := none } =
        ok dest)
      (emit : Client.emit asRef cl inst
        { c₂ with phase := Phase.Selecting, discover_secs := 0#u16,
                  discover_destination := dest, remembered := none } Kind.Discover = ok c₃)
      (retry : Client.schedule_retry asRef cl inst EInst c₃ entropy = ok c₄) :
      StartRun c entropy c₄
  | reboot {c₁ c₂ c₃ c₄ : Client B M O Q V W S} {address : core.net.ip_addr.Ipv4Addr}
      (clear : Client.clear_offers asRef cl inst { c with started_at := c.now } = ok c₁)
      (transaction : Client.new_transaction asRef cl inst EInst
        { c₁ with choose_at := none, last_xid := none } entropy = ok c₂)
      (reboot : Client.reboot_address asRef cl inst c₂ = ok (some address))
      (emit : Client.emit asRef cl inst { c₂ with phase := Phase.Rebooting }
        (Kind.Reboot address) = ok c₃)
      (retry : Client.schedule_retry asRef cl inst EInst c₃ entropy = ok c₄) :
      StartRun c entropy c₄

/-- The effect lemma of `Client::start`. -/
theorem start_effect (c : Client B M O Q V W S) (entropy : E)
    (c' : Client B M O Q V W S) :
    Client.start asRef cl inst EInst c entropy = ok c' ↔
      StartRun asRef cl inst EInst c entropy c' := by
  unfold Client.start
  constructor
  · intro h
    obtain ⟨c₁, h1, h⟩ := bind_eq_ok.mp h
    obtain ⟨c₂, h2, h⟩ := bind_eq_ok.mp h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    cases o with
    | none =>
      obtain ⟨c₃, h3, h⟩ := bind_eq_ok.mp h
      obtain ⟨i, hi, h3⟩ := bind_eq_ok.mp h3
      exact .discover h1 h2 ho hi h3 h
    | some a =>
      obtain ⟨c₃, h3, h⟩ := bind_eq_ok.mp h
      exact .reboot h1 h2 ho h3 h
  · intro run
    cases run with
    | discover h1 h2 ho hi h3 h =>
      exact bind_eq_ok.mpr ⟨_, h1, bind_eq_ok.mpr ⟨_, h2, bind_eq_ok.mpr ⟨_, ho,
        bind_eq_ok.mpr ⟨_, bind_eq_ok.mpr ⟨_, hi, h3⟩, h⟩⟩⟩⟩
    | reboot h1 h2 ho h3 h =>
      exact bind_eq_ok.mpr ⟨_, h1, bind_eq_ok.mpr ⟨_, h2, bind_eq_ok.mpr ⟨_, ho,
        bind_eq_ok.mpr ⟨_, h3, h⟩⟩⟩⟩

end DhcpEffect
