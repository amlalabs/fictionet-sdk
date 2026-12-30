import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_resend
import DhcpEngine.Effect.Result

/-! # `Client::resend`, the one place proofs read it

Form: Run + iff (`ResendRun`, `resend_effect`), seven outcomes.

`resend` names what a retransmission sends in each phase: a DHCPDISCOVER
in SELECTING, the chosen offer's DHCPREQUEST in REQUESTING, the remembered
address's in REBOOTING, the inform address's DHCPINFORM in INFORMING (each
on the backoff), and in RENEWING and REBINDING the lease's renewal or
rebinding, waiting for T2 or the expiry. In every other phase, or with
nothing to resend, it names nothing (`ResendQuiet`). `resend_effect` is the
only proof that unfolds `Client.resend`; the phase-by-phase lemmas
(`resend_selecting` .. `resend_rebinding`) build its runs. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- The client states in which `resend` names nothing. -/
inductive ResendQuiet (c : Client B M O Q V W S) : Prop
  | init (phase : c.phase = .Init)
  | initReboot (phase : c.phase = .InitReboot)
  | bound (phase : c.phase = .Bound)
  | informed (phase : c.phase = .Informed)
  | stopped (phase : c.phase = .Stopped)
  | unchosen (phase : c.phase = .Requesting) (chosen : c.chosen = none)
  | renewingNoLease (phase : c.phase = .Renewing) (lease : c.lease = none)
  | rebindingNoLease (phase : c.phase = .Rebinding) (lease : c.lease = none)
  | forgotten (phase : c.phase = .Rebooting) (remembered : c.remembered = none)
  | noAddress (phase : c.phase = .Informing) (inform : c.inform_address = none)

/-- A run of `Client::resend`, one constructor per outcome. -/
inductive ResendRun (c : Client B M O Q V W S) : Resend → Prop
  | selecting (phase : c.phase = .Selecting) : ResendRun c (.Backoff .Discover)
  | requesting {o : Offer B} (phase : c.phase = .Requesting) (chosen : c.chosen = some o) :
      ResendRun c (.Backoff (.Select o.message.reading.header.xid o.server
        (DhcpAddress.addr o.message.reading.header.yiaddr)))
  | rebooting {l : Lease B} (phase : c.phase = .Rebooting) (remembered : c.remembered = some l) :
      ResendRun c (.Backoff (.Reboot l.configuration.address))
  | informing {a : core.net.ip_addr.Ipv4Addr} (phase : c.phase = .Informing)
      (inform : c.inform_address = some a) :
      ResendRun c (.Backoff (.Inform a))
  | renewing {l : Lease B} (phase : c.phase = .Renewing) (lease : c.lease = some l) :
      ResendRun c (.Renewal (.Renew l.configuration.address l.server) l.t2)
  | rebinding {l : Lease B} (phase : c.phase = .Rebinding) (lease : c.lease = some l) :
      ResendRun c (.Renewal (.Rebind l.configuration.address) l.expires)
  | nothing (quiet : ResendQuiet c) : ResendRun c .Nothing

/-- The effect lemma of `Client::resend`. -/
theorem resend_effect (c : Client B M O Q V W S) (r : Resend) :
    Client.resend asRef cl inst c = ok r ↔ ResendRun c r := by
  unfold Client.resend
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  constructor
  · intro h
    cases hp : c.phase <;> rw [hp] at h <;> simp only at h
    case Init => cases ok_inj h; exact .nothing (.init hp)
    case InitReboot => cases ok_inj h; exact .nothing (.initReboot hp)
    case Selecting => cases ok_inj h; exact .selecting hp
    case Requesting =>
      cases ho : c.chosen <;> rw [ho] at h <;> simp only at h
      case none => cases ok_inj h; exact .nothing (.unchosen hp ho)
      case some o => cases ok_inj h; exact .requesting hp ho
    case Bound => cases ok_inj h; exact .nothing (.bound hp)
    case Renewing =>
      cases hl : c.lease <;> rw [hl] at h <;> simp only at h
      case none => cases ok_inj h; exact .nothing (.renewingNoLease hp hl)
      case some l => cases ok_inj h; exact .renewing hp hl
    case Rebinding =>
      cases hl : c.lease <;> rw [hl] at h <;> simp only at h
      case none => cases ok_inj h; exact .nothing (.rebindingNoLease hp hl)
      case some l => cases ok_inj h; exact .rebinding hp hl
    case Rebooting =>
      cases hr : c.remembered <;> rw [hr] at h <;> simp only at h
      case none => cases ok_inj h; exact .nothing (.forgotten hp hr)
      case some l => cases ok_inj h; exact .rebooting hp hr
    case Informing =>
      cases ha : c.inform_address <;> rw [ha] at h <;> simp only at h
      case none => cases ok_inj h; exact .nothing (.noAddress hp ha)
      case some a => cases ok_inj h; exact .informing hp ha
    case Informed => cases ok_inj h; exact .nothing (.informed hp)
    case Stopped => cases ok_inj h; exact .nothing (.stopped hp)
  · intro run
    cases run with
    | selecting hp => simp only [hp]
    | requesting hp ho => simp only [hp, ho]
    | rebooting hp hr => simp only [hp, hr]
    | informing hp ha => simp only [hp, ha]
    | renewing hp hl => simp only [hp, hl]
    | rebinding hp hl => simp only [hp, hl]
    | nothing quiet =>
      cases quiet with
      | init hp => simp only [hp]
      | initReboot hp => simp only [hp]
      | bound hp => simp only [hp]
      | informed hp => simp only [hp]
      | stopped hp => simp only [hp]
      | unchosen hp ho => simp only [hp, ho]
      | renewingNoLease hp hl => simp only [hp, hl]
      | rebindingNoLease hp hl => simp only [hp, hl]
      | forgotten hp hr => simp only [hp, hr]
      | noAddress hp ha => simp only [hp, ha]

end DhcpEffect

namespace DhcpClientStageRenew

section Resend

variable {B M O Q V W S : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

theorem resend_selecting (c : Client B M O Q V W S) (hp : c.phase = .Selecting) :
    Client.resend asRef cl inst c = ok (.Backoff .Discover) :=
  (DhcpEffect.resend_effect asRef cl inst c _).mpr (.selecting hp)

theorem resend_requesting (c : Client B M O Q V W S) (o : Offer B)
    (hp : c.phase = .Requesting) (ho : c.chosen = some o) :
    Client.resend asRef cl inst c = ok (.Backoff (.Select o.message.reading.header.xid o.server
      (DhcpAddress.addr o.message.reading.header.yiaddr))) :=
  (DhcpEffect.resend_effect asRef cl inst c _).mpr (.requesting hp ho)

theorem resend_rebooting (c : Client B M O Q V W S) (l : Lease B)
    (hp : c.phase = .Rebooting) (hr : c.remembered = some l) :
    Client.resend asRef cl inst c = ok (.Backoff (.Reboot l.configuration.address)) :=
  (DhcpEffect.resend_effect asRef cl inst c _).mpr (.rebooting hp hr)

theorem resend_informing (c : Client B M O Q V W S) (a : core.net.ip_addr.Ipv4Addr)
    (hp : c.phase = .Informing) (ha : c.inform_address = some a) :
    Client.resend asRef cl inst c = ok (.Backoff (.Inform a)) :=
  (DhcpEffect.resend_effect asRef cl inst c _).mpr (.informing hp ha)

theorem resend_renewing (c : Client B M O Q V W S) (l : Lease B)
    (hp : c.phase = .Renewing) (hl : c.lease = some l) :
    Client.resend asRef cl inst c = ok (.Renewal (.Renew l.configuration.address l.server) l.t2) :=
  (DhcpEffect.resend_effect asRef cl inst c _).mpr (.renewing hp hl)

theorem resend_rebinding (c : Client B M O Q V W S) (l : Lease B)
    (hp : c.phase = .Rebinding) (hl : c.lease = some l) :
    Client.resend asRef cl inst c = ok (.Renewal (.Rebind l.configuration.address) l.expires) :=
  (DhcpEffect.resend_effect asRef cl inst c _).mpr (.rebinding hp hl)

end Resend

end DhcpClientStageRenew
