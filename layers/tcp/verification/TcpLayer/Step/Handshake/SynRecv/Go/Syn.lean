import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step
import TcpLayer.Lemmas.Handshake.SynRecv.SynCheck
/-! # `SynRecvGoStepSyn` (`TcpLayerTopHandshakeSynRecvGoSyn`)

`synRecvGoStepSyn`: `TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn`, the
case of a SYN-RECEIVED segment with <SYN> processed past the ACK check, does
not occur. Its `Outcome.process` premise is `ActionOk` of the decision with
action `.process`, which RFC 9293 section 3.10.7.4's fourth check never allows
for a non-RST segment with <SYN> in SYN-RECEIVED
(`TcpLayerTopHandshakeSynRecvSynCheck.actionOk_synRecv_syn_ne_process`; the
layer's configuration has the RFC 5961 SYN mitigation on). The log is in
SYN-RECEIVED and not in TIME-WAIT (`SynRecvEnv.phase`, `SynRecvEnv.time_wait`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoSyn

/-- **`SynRecvGoStepSyn`** (see the module comment). -/
theorem synRecvGoStepSyn : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn := by
  unfold TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn
  -- the implicit binders up to `config key`, then up to `inc`, then the rest
  intro _ _ _ _ _ _ _ config key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inc
    _ _ _ _ _ _
    -- the premises: 16 before `wr`, `wr`, two, `env`, five, `hflags`, `hact`, two, `hsyn`
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ env _ _ _ _ _ hflags hact _ _ hsyn
  exact (TcpLayerTopHandshakeSynRecvSynCheck.actionOk_synRecv_syn_ne_process
    (tcpLocalConfigOf config.receive_bytes key) rfl inc.agreed inc.proto _
    env.phase env.time_wait (hact false [] none) hsyn hflags.1 rfl).elim

#print axioms synRecvGoStepSyn

end TcpLayerTopHandshakeSynRecvGoSyn
