import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.StepClockPlus
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos

/-! # A host that owes a reply owes the layer below an output, or holds one back -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

/-- `total`: `prepare` answers for every host with these logs. -/
theorem owes_reply_plus (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (owing : 0 < s.owed_len.val)
    (total : ∀ {t}, TcpTopInvPlus mem laws config key cookieKey deviceMtu t l h →
      ∃ o t', (tcpTakes mem).LayerInst.prepare t now = ok (o, t')) :
    OwesReply mem s now :=
  TcpLayerTopTimersProgressWrap.owes_reply_of_owed_pos mem now H.toRel owing (total H) fun _ run => by
    obtain ⟨_, same, kept⟩ := unblocked_step_plus H
    exact total (Library.ok_inj (same.symm.trans run) ▸ kept)

end TcpLayerTopRowsInvPlusPrepare
