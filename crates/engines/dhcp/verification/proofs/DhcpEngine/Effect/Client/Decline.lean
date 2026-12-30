import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_decline
import DhcpEngine.Effect.Result

/-! # `Client::decline`, the one place proofs read it

Form: Run + iff (`DeclineRun`, `decline_effect`).

`decline` refuses the candidate lease (RFC 2131 §4.4.1, a failed address
check): an 'xid' picked (`Client.select_xid`), the DHCPDECLINE of the
candidate's address to its server queued with it
(`Client.emit_selected`), then a restart after ten seconds
(`Client.restart`).

`decline_effect` states a run as `DeclineRun`. It is the only proof that
unfolds `Client.decline`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The address a DHCPDECLINE names: the candidate's (`0.0.0.0` with none). -/
def declineAddress (c : Client B M O Q V W S) : core.net.ip_addr.Ipv4Addr :=
  match c.candidate with
  | none => DhcpAddress.unspecified
  | some l => l.configuration.address

/-- The server a DHCPDECLINE goes to: the candidate's (`0.0.0.0` with none). -/
def declineServer (c : Client B M O Q V W S) : core.net.ip_addr.Ipv4Addr :=
  match c.candidate with
  | none => DhcpAddress.unspecified
  | some l => l.server

/-- A run of `Client::decline`: the three calls it makes and what they
answered. -/
inductive DeclineRun (c : Client B M O Q V W S) (entropy : E) :
    Client B M O Q V W S → Prop
  | run {xid : U32} {c₁ c₂ c₃ : Client B M O Q V W S}
      (select : Client.select_xid asRef cl inst EInst c entropy = ok (xid, c₁))
      (emit : Client.emit_selected asRef cl inst c₁
        (Kind.Decline (declineAddress c) (declineServer c)) xid = ok c₂)
      (restart : Client.restart asRef cl inst EInst c₂ entropy 10000#u64 = ok c₃) :
      DeclineRun c entropy c₃

/-- The effect lemma of `Client::decline`. -/
theorem decline_effect (c : Client B M O Q V W S) (entropy : E)
    (c' : Client B M O Q V W S) :
    Client.decline asRef cl inst EInst c entropy = ok c' ↔
      DeclineRun asRef cl inst EInst c entropy c' := by
  constructor
  · intro h
    unfold Client.decline at h
    simp only [DhcpAddress.unspecified_eq, bind_ok] at h
    obtain ⟨p, hp, h⟩ := bind_eq_ok.mp h
    have hp' : p = (c.candidate, declineAddress c, declineServer c) := by
      unfold declineAddress declineServer
      cases hc : c.candidate <;> simp only [hc] at hp <;> exact (ok_inj hp).symm
    subst hp'
    obtain ⟨q, hs, h⟩ := bind_eq_ok.mp h
    obtain ⟨xid, c₁⟩ := q
    obtain ⟨c₂, he, h⟩ := bind_eq_ok.mp h
    exact .run hs he h
  · intro run
    cases run with
    | run hs he hr =>
      unfold Client.decline
      simp only [DhcpAddress.unspecified_eq, bind_ok]
      refine bind_eq_ok.mpr ⟨(c.candidate, declineAddress c, declineServer c), ?_,
        bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, he, hr⟩⟩⟩
      unfold declineAddress declineServer
      cases hc : c.candidate <;> rfl

end DhcpEffect
