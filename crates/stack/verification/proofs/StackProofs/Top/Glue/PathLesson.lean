import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.TransportDispatch
import FictionetCore.Groups.layer_teach
import FictionetStack.Groups.error_taken

/-! # Path MTU lessons across the transport/IP boundary -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_core

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

open StackDriven.Prepare (transportsLearns networkTold)

variable {im : IpMemory}
variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

private theorem pair_learned_eq (pair : _)
    (u : StackDriven.Transports T X B G C O U P D A)
    (same : u = { tcp := pair.first, udp := pair.second }) :
    (transportsLearns tcp udp).learned pair =
      Std.bind ((hosts tcp udp).too_big_taken u)
        (fun (lesson, next) =>
          ok (lesson, { pair with first := next.tcp, second := next.udp })) := by
  subst u
  unfold transportsLearns
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerLearns, hosts]
  unfold layer.Pair.Insts.Fictionet_coreLayerLearns.learned
    hosts.too_big_taken
  rw [Std.bind_assoc]
  congr 1
  funext result
  obtain ⟨lesson, nextTcp⟩ := result
  cases lesson
  · simp only [Std.bind_assoc, uncurry_apply_pair]
    congr 1
    funext result
    obtain ⟨lesson, nextUdp⟩ := result
    simp only [bind_ok, uncurry_apply_pair]
  · simp only [bind_ok, uncurry_apply_pair]

/-- A lesson affects only IP and the transport states. The full joined
call retains the link, pending request, turn, and holder. -/
theorem teach_eq (s : stackOn! lm im)
    (pair : _) (inner : layer.Pending (fictionet_interface_packets.Frame U32)) (now : U64) :
    layer.teach (transportsLearns tcp udp) (networkTold lm im) ⟨s.link, s.ip, inner⟩ pair now =
      Std.bind (error_taken (hosts tcp udp) im.mem
        s.ip { tcp := pair.first, udp := pair.second } now) (fun (ip, transports) =>
          ok (⟨s.link, ip, inner⟩, { pair with first := transports.tcp, second := transports.udp })) := by
  unfold error_taken layer.teach
  rw [pair_learned_eq tcp udp pair _ rfl]
  simp only [Std.bind_assoc, bind_ok]
  congr 1
  funext result
  obtain ⟨lesson, next⟩ := result
  cases lesson
  · simp only [bind_ok, uncurry_apply_pair]
  · simp only [layer.Chain.Insts.Fictionet_coreLayerTold.told,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerToldTooBig.told,
      Std.bind_assoc, bind_ok, uncurry_apply_pair]

/-- With empty lesson fields, looking for a path lesson leaves IP and
both transports exactly as they were. -/
theorem error_taken_empty (s : stackOn! lm im)
    (u : StackDriven.Transports T X B G C O U P D A) (now : U64)
    (tcpEmpty : u.tcp.too_big = none) (udpEmpty : u.udp.too_big = none) :
    error_taken (hosts tcp udp) im.mem s.ip u now = ok (s.ip, u) := by
  unfold error_taken
  dsimp only [hosts]
  unfold hosts.too_big_taken
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned
  simp only [tcpEmpty, udpEmpty, bind_ok, uncurry_apply_pair]
  cases u
  rename_i t u
  cases t
  cases u
  simp_all only

#print axioms error_taken_empty
#print axioms teach_eq
end StackGlue
