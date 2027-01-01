import StackProofs.Acceptance.HeldBack.Host
import StackProofs.Acceptance.ResetsFirst
import StackProofs.Acceptance.Written.Steps

/-! # Records in which a SYN passes a reset of its pair

Each example applies a theorem of `ResetsFirst` to one record, so its premises hold together. The records are written by hand:
they are no runs of our code. All are of the pair 10.0.0.1:12345, 10.0.0.2:80, and IP sent nothing. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses
open TcpProtoSpec.Satisfiable (wire tx lp rp)

set_option autoImplicit false

namespace StackAccept.Met

open HeldBack (settings)
open Written (syn synAck)

private def reset : Tx := tx 0 (wire lp rp 1001 5001 4 0 [] []) []
private def sendsSyn : TcpLayerTopJoin.TcpSettleEv := .base (.host (.conn 1 ⟨some p1, none, .entry (.sent syn sendMore1)⟩))
private def opens : TcpLayerTopJoin.TcpSettleEv :=
  .base (.host (.conn 1 ⟨none, none, .entry (.user 1 (.openActive (some addr1) false none))⟩))

private def owed : TcpLayerTopJoin.TcpSettleEv := .base (.connRstOwe 1 0 p1 synAck recvMore1 reset sendMore1)

private theorem one_hop {tcpLog n service} : ¬ ByAnotherHop settings { tcpLog } n service :=
  sharedRouter_refuted fun _ _ _ _ no => absurd no (by simp)

variable {o : Offsets}

example : ¬ ResetsFirst o settings { tcpLog := [owed, opens, sendsSyn] } :=
  earlierReset_refuted rfl (by decide) (by decide) (by decide) (by decide) one_hop

example : ¬ ResetsFirst o settings { tcpLog := [owed,
    .base (.host (.conn 1 ⟨some p1, none, .rebuilt (.received synAck recvMore1)⟩)), sendsSyn] } :=
  cookieOpensAfterReset_refuted rfl (by decide) (by decide) (by decide) (by decide) one_hop

example : ¬ ResetsFirst o settings { tcpLog := [.base (.abortOwe 0 0 p1 reset sendMore1), opens, sendsSyn] } :=
  resetOutsideQueue_refuted (done := [_, _]) (before := [_]) (since := []) (later := []) rfl rfl rfl (List.forall_mem_nil _) rfl
    (List.mem_singleton_self _) (by decide) (by decide)

example : ¬ ResetsFirst o settings { tcpLog := [.base (.abortOwe 0 0 p1 reset sendMore1), sendsSyn] } :=
  dialsBeforeReset_refuted rfl (by decide) (by decide) (by decide)

/-- The host owes a SYN,ACK with a cookie for a segment of the peer. -/
example {t diffserv reply bytes} : ¬ ResetsFirst o settings { tcpLog := [.base (.abortOwe 0 0 p1 reset sendMore1),
    .base (.cookieOwe t ⟨addr2, addr1, synAck.input recvMore1, synAck.seg⟩ diffserv reply bytes)] } :=
  cookieBeforeReset_refuted rfl (by decide) (by decide) (by decide)

end StackAccept.Met
