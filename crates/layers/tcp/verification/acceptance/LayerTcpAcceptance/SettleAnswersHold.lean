import LayerTcpAcceptance.SettleFormMeets
import LayerTcpAcceptance.SettleAnswer

/-! # `Tcp::settle` answers as `SettleAnswers` says -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

theorem tcp_settle_answers : SettleAnswers tcpTakes Tcp.settle := by
  intro M Bf Rn Rw Ow mem laws counts
  refine ⟨fun c => GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val, gives_starts counts, fun c => ⟨?_, ?_⟩⟩
  · rw [settlesBy_runs]
    exact tcp_meets_settle_form
  · intro s l h given slot did s' run
    obtain ⟨same, answers⟩ := settle_answers_of_rel given.1 run
    refine ⟨same, fun row ring read taken cs reads => answers row ring read taken cs ?_⟩
    rw [tcpCookieTags_eq_map]
    exact reads

end TcpLayerAcceptance
