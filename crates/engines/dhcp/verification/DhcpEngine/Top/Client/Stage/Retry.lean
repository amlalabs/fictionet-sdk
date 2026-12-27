import DhcpEngine.Step.Client.Stage.Retry.Select
import DhcpEngine.Step.Client.Stage.Retry.Request
import DhcpEngine.Step.Client.Stage.Retry.Reboot
import DhcpEngine.Step.Client.Stage.Retry.Wait
import DhcpEngine.Step.Client.Stage.Retry.Inform
import DhcpEngine.Step.Client.Stage.Retry.Rebind

/-! # Every retransmission meets its round's contract

A due `Timer.Retry` runs `Client.retry` (`retry_start`), which retransmits
the outstanding message of the phase: the DHCPDISCOVER in SELECTING, the
DHCPREQUEST in REQUESTING, REBOOTING, RENEWING and REBINDING, the
DHCPINFORM in INFORMING (RFC 2131 §4.1, §4.4.5). Each phase's step is
proved in its own module; `retry_ok` puts them together (`RetryOk`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpClientStageRenew

open DhcpClientView

section Retry

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `RetryOk`: the retransmission step of every run. -/
theorem retry_ok : RetryOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c c₁ g T hinv hfresh ht hf
  obtain ⟨x, i, ei2, hst⟩ :=
    retry_start asRef cl inst EInst config vals entropy c c₁ g T hinv hfresh ht hf
  show StageConcl asRef inst EInst config vals entropy g T
    ⟨c, some (.retransmit c.now.val), c₁⟩ ∧ Grow c c₁
  rcases hst.phase with hp | hp | hp | hp | hp | hp
  · exact retry_selecting_ok asRef cl inst EInst config vals entropy c c₁ g T hinv hfresh
      x i ei2 hst hp
  · exact retry_requesting_ok asRef cl inst EInst config vals entropy c c₁ g T hinv hfresh
      x i ei2 hst hp
  · exact retry_rebooting_ok asRef cl inst EInst config vals entropy c c₁ g T hinv hfresh
      x i ei2 hst hp
  · exact retry_renewing_ok asRef cl inst EInst config vals entropy c c₁ g T hinv x i ei2 hst hp
  · exact retry_rebinding_ok asRef cl inst EInst config vals entropy c c₁ g T hinv x i ei2 hst hp
  · exact retry_informing_ok asRef cl inst EInst config vals entropy c c₁ g T hinv hfresh
      x i ei2 hst hp

end Retry

end DhcpClientStageRenew
