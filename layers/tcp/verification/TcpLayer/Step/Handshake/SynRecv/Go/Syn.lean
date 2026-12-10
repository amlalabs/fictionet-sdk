import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step.GoNoPendingSynRecv
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.SynCheck
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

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

variable {cookieKey : Option TcpCookieKey}

/-- **`SynRecvGoStepSyn`** (see the module comment). -/
theorem synRecvGoStepSyn : (TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn cookieKey) := by
  unfold TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn
  -- the implicit binders up to `config key`, then up to `inc`, then the rest
  intro _ _ _ _ _ _ _ config key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inc
    _ _ _ _ _ _ _
    -- the premises: 16 before `wr`, `wr`, two, `env`, five, `hflags`, `hact`, two, `hsyn`
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ env _ _ _ _ _ hflags hact _ _ hsyn
  exact (TcpLayerTopHandshakeSynRecvSynCheck.actionOk_synRecv_syn_ne_process
    (tcpLocalConfigOf config.receive_bytes key) rfl inc.agreed inc.proto _
    env.phase env.time_wait (hact false [] none) hsyn hflags.1 rfl).elim

#print axioms synRecvGoStepSyn

end TcpLayerTopHandshakeSynRecvGoSyn
