import StackProofs.Acceptance.OnMemory
import StackProofs.Lemmas.IpLessons
import StackProofs.Lemmas.TcpQuiet
import StackProofs.Lemmas.TcpHandOff
import UdpLayer.Top.Join.Learned
import LayerJoin.ReachRecorded

/-! # The stack's lesson instances, joins' retries and handoff

The four layers' lesson instances as the stack builds them: IP is told the
`TooBig` the transports learned (`ipTold`), the transports' pair learns
TCP's lesson, else UDP's (`transportsLearn`), and Link is told nothing (IP
learns nothing toward it, `ipLearns`). The two shapes of the stack:

* `stackShapeT`: `Chain Link (Chain Ip (Pair Tcp Udp))`, the stack's own shape;
* `ifaceShapeT`: `Chain (Chain Link Ip) (Pair Tcp Udp)`, the interface's.

Every join keeps the default retries except Link's `want_retry`
(`link_want_retry`), so the joins' retries hold (`transports_calls`,
`link_ipTransports_calls`, `linkIp_transports_calls`). What the chain of
Link and IP hands up IP handed up, after taking from Link only what Link
handed up (`chainInv_handsOff`). -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls
open StackIpLessons StackJoinParts

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackHeadlineJoin

variable {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 MT Bf Rn Rw Ow XU MU PU RU ADU : Type}

/-- The transports, TCP first and UDP second, routed by IP's protocol number. -/
abbrev transportsT (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU) :=
  pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem)

/-- The transports' lesson: TCP's, else UDP's. -/
abbrev transportsLearn (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU) :=
  pairLearns ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem) (UdpLayerTop.udpLearns udpMem)
    (TcpLayerTopJoin.tcpLearns tcpMem)

/-- IP below the transports. -/
abbrev ipTransportsT (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU) :=
  chainT (transportsT tcpMem udpMem) (ipTakes ipMem) (ipTold ipMem) (transportsLearn tcpMem udpMem)

/-- What the chain of IP and the transports learns toward Link: IP's
lesson, none. -/
abbrev ipTransportsLearn (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU) :=
  layer.Chain.Insts.Fictionet_coreLayerLearns (ipLearns ipMem) (transportsT tcpMem udpMem)
    (transportsT tcpMem udpMem).LayerInst (ipTakes ipMem) (ipTold ipMem) (transportsLearn tcpMem udpMem)

/-- The stack's own shape, `Chain Link (Chain Ip (Pair Tcp Udp))`. -/
abbrev stackShapeT (lm : _root_.Link.Calls.LinkMemory) (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU) :=
  chainT (ipTransportsT ipMem tcpMem udpMem) lm.takes linkTold (ipTransportsLearn ipMem tcpMem udpMem)

/-- The interface's shape, `Chain (Chain Link Ip) (Pair Tcp Udp)`. -/
abbrev ifaceShapeT (lm : _root_.Link.Calls.LinkMemory) (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU) :=
  chainT (transportsT tcpMem udpMem) (linkIpTakes lm ipMem) (linkIpTold lm ipMem) (transportsLearn tcpMem udpMem)

/-- The open TCP API on a device of IP MTU `deviceMtu`: the calls TCP
admits there (`TcpProtoSpec.HostCalls.tcpAdmits`). -/
abbrev tcpHostApiOn (mem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow) (deviceMtu : U32) :
    Api (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow)
      (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
      (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) :=
  { call := fun s now q => TcpProtoSpec.HostCalls.inPlaceCall mem s now q
    admits := fun _ q => TcpProtoSpec.HostCalls.tcpAdmits deviceMtu q }

/-- IP learns nothing toward Link, so neither does the chain of IP and the
transports. -/
theorem ipTransportsLearn_stutter
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU) s :
    (ipTransportsLearn ipMem tcpMem udpMem).learned s = ok (none, s) := by
  simp only [layer.Chain.Insts.Fictionet_coreLayerLearns.learned]
  rw [show fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned ipMem s.lower =
    ok (none, s.lower) from ipLearns_stutter ipMem s.lower]
  simp

/-- The retries of IP below the transports: the defaults. -/
theorem transports_calls
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU) {H : Type}
    {inv : _ → H → Prop} :
    JoinCalls (ipTakes ipMem).LayerInst (transportsT tcpMem udpMem).LayerInst inv :=
  JoinCalls.defaults (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)

/-- The retries of Link below IP and the transports: Link's `want_retry`,
the chain's defaults. -/
theorem link_ipTransports_calls
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU) {H : Type}
    {inv : _ → H → Prop} :
    JoinCalls lm.takes.LayerInst (ipTransportsT ipMem tcpMem udpMem).LayerInst inv :=
  joinCalls_of_want link_want_retry (fun _ _ _ => rfl) (fun _ => rfl)

/-- The retries of the chain of Link and IP below the transports: the
defaults. -/
theorem linkIp_transports_calls
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU) {H : Type}
    {inv : _ → H → Prop} :
    JoinCalls (linkIpTakes lm ipMem).LayerInst (transportsT tcpMem udpMem).LayerInst inv :=
  JoinCalls.defaults (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)

section Hands

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

/-- **What a chain hands up, from what its lower layer hands up.** Every
record a chain hands up its upper layer handed up; the upper layer took
from below only what the lower layer handed up (`Linked`), so a fact the
upper layer's records have when every record it took has `P`, the
chain's records have when every record the lower layer handed up has
`P`. -/
theorem chainInv_handsOff {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop} {P : Ab → Prop} {ok : Ab' → Prop}
    (hand₁ : HandsOff I₁ P) (hand₂ : HandsOff (fun s h => I₂ s h ∧ FromBelow P h) ok) :
    HandsOff (ChainInv lo up I₁ I₂) ok := by
  rintro s H x ⟨h₁, h₂, i₁, i₂, lk, -, -, -, eu, -⟩ mem
  have inOuts : Told.record x ∈ outs H :=
    List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  rw [eu] at inOuts
  obtain ⟨e, he, ee⟩ := List.mem_filterMap.mp inOuts
  cases e <;> simp only [Ev.asUp, Option.some.injEq, reduceCtorEq] at ee
  subst ee
  exact hand₂ _ _ x ⟨i₂, fromBelow_of_linked lk (fun y hy => hand₁ _ _ y i₁ hy)⟩ he

end Hands

end StackHeadlineJoin

#print axioms StackHeadlineJoin.ipTransportsLearn_stutter
#print axioms StackHeadlineJoin.transports_calls
#print axioms StackHeadlineJoin.link_ipTransports_calls
#print axioms StackHeadlineJoin.linkIp_transports_calls
#print axioms StackHeadlineJoin.chainInv_handsOff
