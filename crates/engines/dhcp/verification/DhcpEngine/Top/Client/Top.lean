import DhcpEngine.Lemmas.Client.Run.Top
import DhcpEngine.Step.Client.Stage.Clock
import DhcpEngine.Step.Client.Stage.Expire
import DhcpEngine.Top.Client.Stage.Recv
import DhcpEngine.Top.Client.Stage.Cmd
import DhcpEngine.Step.Client.Stage.Renew.Lease
import DhcpEngine.Top.Client.Stage.Choose
import DhcpEngine.Top.Client.Stage.Start
import DhcpEngine.Top.Client.Stage.Retry
import DhcpEngine.Top.Client.Stage.GiveUp

/-! # The DHCP client meets the RFC

`client_meets_rfc`: every run of the translated client
(`crates/engines/dhcp/src/lib.rs`, `Client::step`) from `Client::new`, on every
configuration the constructor accepts, every lawful memory and every
entropy source, cuts into stages whose trace `Dhcp.ClientRunOk` allows
(RFC 2131 Figure 5, §4.1, §4.4), with the random words of the run and the
strategy `pol`, which meets `Dhcp.ClientRandomMust`; after every call no
deadline of the spec is overdue (`DhcpClientView.MeetsRfc`). It puts
together the stage contracts (`stage_contracts`) through `meets_rfc_of`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpClientView

namespace DhcpClientTop

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- Every stage of a client call meets its contract. -/
theorem stage_contracts : StageContracts (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst where
  tick := DhcpClientTimers.tick_ok asRef cl inst EInst
  receive := DhcpClientRecv.receive_ok asRef cl inst EInst
  probe := DhcpClientView.probe_ok asRef cl inst EInst
  command := DhcpClientView.command_ok asRef cl inst EInst
  drain := DhcpClientTimers.drain_ok asRef cl inst EInst
  expire := DhcpClientTimers.expire_ok asRef cl inst EInst
  candidateExpire := DhcpClientTimers.candidate_expire_ok asRef cl inst EInst
  rebind := DhcpClientStageRenew.rebind_ok asRef cl inst EInst
  renew := DhcpClientStageRenew.renew_ok asRef cl inst EInst
  choose := DhcpClientStart.choose_ok_stage asRef cl inst EInst
  start := DhcpClientStart.start_ok asRef cl inst EInst
  retry := DhcpClientStageRenew.retry_ok asRef cl inst EInst
  giveUp := DhcpClientStart.give_up_ok asRef cl inst EInst
  idle := DhcpClientTimers.idle_ok asRef cl inst EInst

/-- The top theorem: every run of the translated client is one the RFC
spec allows. -/
theorem client_meets_rfc : MeetsRfc (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst :=
  meets_rfc_of asRef cl inst EInst (stage_contracts asRef cl inst EInst)

#print axioms client_meets_rfc

end DhcpClientTop
