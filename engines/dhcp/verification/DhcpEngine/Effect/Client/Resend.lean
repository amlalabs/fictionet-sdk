import FictionetEngineDhcp.Groups.Client_resend

/-! # `Client::resend`, the one place proofs read it

Form: not yet the method's form: one equation per phase (`resend_selecting` .. `resend_rebinding`), no Run + iff.

`resend` names what a retransmission sends in each phase: a DHCPDISCOVER
in SELECTING, the chosen offer's DHCPREQUEST in REQUESTING, the remembered
address's in REBOOTING, the inform address's DHCPINFORM in INFORMING (each
on the backoff), and in RENEWING and REBINDING the lease's renewal or
rebinding, waiting for T2 or the expiry. The lemmas below give it phase by
phase; they are the only proofs that unfold `Client.resend`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientStageRenew

section Moved_4295

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

theorem resend_selecting (c : Client B M V D W S OFFERS OUT) (hp : c.phase = .Selecting) :
    Client.resend asRef cl inst c = ok (.Backoff .Discover) := by
  unfold Client.resend
  rw [hp]

end Moved_4295

end DhcpClientStageRenew

namespace DhcpClientStageRenew

section Moved_5240

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

theorem resend_requesting (c : Client B M V D W S OFFERS OUT) (o : Offer B)
    (hp : c.phase = .Requesting) (ho : c.chosen = some o) :
    Client.resend asRef cl inst c = ok (.Backoff (.Select o.message.reading.header.xid o.server
      o.message.reading.header.yiaddr)) := by
  unfold Client.resend
  rw [hp, ho]

end Moved_5240

end DhcpClientStageRenew

namespace DhcpClientStageRenew

section Moved_5794

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

theorem resend_rebooting (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hp : c.phase = .Rebooting) (hr : c.remembered = some l) :
    Client.resend asRef cl inst c = ok (.Backoff (.Reboot l.configuration.address)) := by
  unfold Client.resend
  rw [hp, hr]

end Moved_5794

end DhcpClientStageRenew

namespace DhcpClientStageRenew

section Moved_9229

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

theorem resend_informing (c : Client B M V D W S OFFERS OUT) (a : U32)
    (hp : c.phase = .Informing) (ha : c.inform_address = some a) :
    Client.resend asRef cl inst c = ok (.Backoff (.Inform a)) := by
  unfold Client.resend
  rw [hp, ha]

end Moved_9229

end DhcpClientStageRenew

namespace DhcpClientStageRenew

section Moved_5941

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

theorem resend_renewing (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hp : c.phase = .Renewing) (hl : c.lease = some l) :
    Client.resend asRef cl inst c = ok (.Renewal (.Renew l.configuration.address l.server) l.t2) := by
  unfold Client.resend
  rw [hp, hl]

theorem resend_rebinding (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hp : c.phase = .Rebinding) (hl : c.lease = some l) :
    Client.resend asRef cl inst c = ok (.Renewal (.Rebind l.configuration.address) l.expires) := by
  unfold Client.resend
  rw [hp, hl]

end Moved_5941

end DhcpClientStageRenew
