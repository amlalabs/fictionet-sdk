import StackProofs.Top.Glue.TransportDispatch
import FictionetCore.Groups.layer_teach
import FictionetStack.Groups.error_taken

/-! # Path MTU lessons across the transport/IP boundary -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (transportsLearns networkTold)

variable {R MB : Usize}
variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- Processing a transport's path lesson returns the same IP and transport
states in the glue and in the joined `Learns` and `Told` calls. -/
theorem error_taken_eq (s : Stack R MB) (u : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (now : U64) :
    error_taken (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s.ip u now =
      (do
        let (network, pair) ← layer.teach (transportsLearns tcp udp) (networkTold R MB)
          ⟨s.link, s.ip, inner⟩
          ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now
        ok (network.upper, { tcp := pair.first, udp := pair.second })) := by
  unfold error_taken layer.teach
  have take := transport_too_big_taken_eq tcp udp u turn holder
  change (upper.Transports.Insts.Fictionet_stackUpper tcp udp).too_big_taken u = _ at take
  rw [take]
  change Std.bind
    (Std.bind ((transportsLearns tcp udp).learned
      ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩)
      (fun (lesson, pair) => ok ((lesson, { tcp := pair.first, udp := pair.second }) :
        Option fictionet_interface_datagrams.TooBig × upper.Transports T X B G C O U P D A)))
    (fun (lesson, after) => match lesson with
      | none => ok (s.ip, after)
      | some lesson =>
        Std.bind (fictionet_layer_ip.Ip.path_too_big (StackEffect.Tx.ipMem R MB) s.ip now lesson)
          (fun ip => ok (ip, after))) = _
  simp only [Std.bind_assoc, bind_ok]
  congr 1
  funext result
  obtain ⟨lesson, pair⟩ := result
  cases lesson
  · simp only [bind_ok, uncurry_apply_pair]
  · simp only [layer.Chain.Insts.Fictionet_coreLayerTold.told,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerToldTooBig.told,
      Std.bind_assoc, bind_ok, uncurry_apply_pair]

private theorem pair_learned_eq (pair : _)
    (u : upper.Transports T X B G C O U P D A)
    (same : u = { tcp := pair.first, udp := pair.second }) :
    (transportsLearns tcp udp).learned pair =
      Std.bind ((upper.Transports.Insts.Fictionet_stackUpper tcp udp).too_big_taken u)
        (fun (lesson, next) =>
          ok (lesson, { pair with first := next.tcp, second := next.udp })) := by
  subst u
  unfold transportsLearns
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerLearns, upper.Transports.Insts.Fictionet_stackUpper]
  unfold layer.Pair.Insts.Fictionet_coreLayerLearns.learned
    upper.Transports.Insts.Fictionet_stackUpper.too_big_taken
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
theorem teach_eq (s : Stack R MB)
    (pair : _) (inner : layer.Pending (fictionet_interface_packets.Frame U32)) (now : U64) :
    layer.teach (transportsLearns tcp udp) (networkTold R MB) ⟨s.link, s.ip, inner⟩ pair now =
      Std.bind (error_taken (upper.Transports.Insts.Fictionet_stackUpper tcp udp)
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
theorem error_taken_empty (s : Stack R MB)
    (u : upper.Transports T X B G C O U P D A) (now : U64)
    (tcpEmpty : u.tcp.too_big = none) (udpEmpty : u.udp.too_big = none) :
    error_taken (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s.ip u now = ok (s.ip, u) := by
  unfold error_taken
  dsimp only [upper.Transports.Insts.Fictionet_stackUpper]
  unfold upper.Transports.Insts.Fictionet_stackUpper.too_big_taken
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
#print axioms error_taken_eq

end StackGlue
