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

/-! # Every stage of a DHCP client call meets its contract

`stage_contracts` puts together the contract of each stage of a call
(`DhcpClientView.StageContracts`). `Top/Client/Rfc.lean` proves the client's
theorem from it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpClientView

namespace DhcpClientTop

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- Every stage of a client call meets its contract. -/
theorem stage_contracts : StageContracts (OUT := OUT) asRef cl inst EInst where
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

end DhcpClientTop
