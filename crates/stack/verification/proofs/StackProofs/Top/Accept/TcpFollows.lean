import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceStepQuietPollCore

/-! # TCP's log after some steps of a call -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpTop (TcpRel)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- What TCP's log says after steps from the model `m`. -/
theorem rel_follows {state : p.State} (there : PublicReached p state next) (follows : m.Follows seen next) :
    TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (m.tcpLog ++ PublicObservation.tcpSteps seen)
      (m.tcpEvents ++ PublicObservation.tcps seen) := by
  have rel := there.tcp.1
  rwa [follows.base, follows.tcpLog, follows.tcpEvents] at rel

theorem uncalled {events : List TcpLayerTopJoin.LayerEvSettle} (quiet : ∀ e ∈ events, ¬ TcpUserEvent e) :
    ∀ call, .above (.call (.inl call)) ∉ events := fun _ there => quiet _ there trivial

end StackAccept
