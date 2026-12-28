import IpLayer.Lemmas.V6.Send.V6Refused
import IpLayer.Top.Runs.TakenState

/-! # IPv6 ICMPv6 handling and transport refusal (`v6.message_of`, `v6.quoted`, `v6.echo`, `v6.echo_whole`, `v6.icmp`, `v6.refused`)

This file: `v6_refused_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerTop IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `v6.refused` (100% unconditional transport refusal) -/

/-- What `v6.refused` gives when the stack hands back an IPv6 datagram no
upper layer took: the host `h'`, the error owed, if any, and the state `q'`. -/
structure V6RefusedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : Option StackBoundary.Frame)
    (left q' : Whole.State) (drops : List StackBoundary.Frame) : Prop where
  refused_ok : v6.refused mem s.host now cast p why = ok h'
  prefix_run : Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig now.val)) left
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices left
    (.handBack6 now.val (wire p.val) (IpLayerV4.castOf cast)
      (match (generalizing := false) why with | .Protocol => .noTransport | .Port => .noPort) owe) q'
  reasm : q'.reasm = q.reasm
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } q'
  core : HostSameCore s.host h'
  sent4 : q'.sent4 = q.sent4

theorem v6_refused_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hnow_eq : now.val = s.host.now.val)
    (hacc0 : ∃ pr0 pos0, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr0 pos0) :
    ∃ h' owe left q' drops, V6RefusedPost mem c e4 e6 g4 g6 s q now cast p why h' owe left q' drops := by
  obtain ⟨_, _, accepted⟩ := hacc0
  rw [← hostConfigTaking_none (hostOf c e4 e6 g4 g6)] at accepted
  obtain ⟨h', owe, left, drops, back⟩ :=
    v6_refused_routed (.of_ipInv hinv) (UScalar.eq_of_val_eq hnow_eq.symm) cast p why (taken := {}) nofun
      accepted
  have step := back.step
  rw [hostConfigTaking_none] at step
  obtain ⟨ring, prefix_⟩ := back.prefix_
  let settled := { s with host := { s.host with icmp := ring } }
  have owing : Owing6 mem c e6 [] settled left now h' owe := {
    back.toOwing6 with
    core := { back.core with icmp_count := back.core.icmp_count.trans prefix_.count.symm }
    size := back.size.trans prefix_.size.symm }
  refine ⟨h', owe, left, _, drops, back.run, prefix_.runs, takenStep_self.mp step, ?_,
    owing.ipInv (prefix_.ip_inv hinv) hnow_eq, back.core, ?_⟩
  · rw [prefix_.state]
    cases owe <;> rfl
  · change left.sent4 = q.sent4
    rw [prefix_.state]

end IpLayerV6
