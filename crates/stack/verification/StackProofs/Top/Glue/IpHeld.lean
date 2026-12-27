import StackProofs.Top.Glue.IpUp

/-! # Arrival through IP's held packet path -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (linkTakes ipTakes ipLearns transportsTakes transportsLearns networkTakes networkTold)

variable {R MB : Usize} {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

private abbrev glueUpper := upper.Transports.Insts.Fictionet_stackUpper tcp udp

private theorem pair_release_eq (pair : _) (now : U64) :
    (transportsTakes tcp udp).HoldsInst.release pair now none = ok pair := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerHoldsEither]
  unfold layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release
  cases pair
  rename_i holder
  cases holder <;>
    simp only [fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerHoldsTuple.release,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerHoldsTuple.release, bind_ok]

private theorem held_record_join
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (record answer pair : _)
    (held : (ipTakes R MB).held s.ip = ok (some record))
    (arrived : (transportsTakes tcp udp).arrive
      ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩
      s.last_now record = ok (answer, pair)) :
    layer.held_through (networkTakes R MB) (networkTold R MB)
      (transportsTakes tcp udp) (transportsLearns tcp udp)
      ⟨s.link, s.ip, inner⟩
      ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩
      s.last_now =
      Std.bind (deliver_ip_held (glueUpper tcp udp) s.ip u s.last_now) (fun (ip, transports) =>
        ok (⟨s.link, ip, inner⟩, { pair with first := transports.tcp, second := transports.udp })) := by
  have upperRun := transport_arrive_eq tcp udp u turn holder s.last_now record
  rw [arrived, bind_ok, uncurry_apply_pair] at upperRun
  change upper.Transports.Insts.Fictionet_stackUpper.arrive tcp udp u s.last_now record = _ at upperRun
  have lowerHeld : (networkTakes R MB).held ⟨s.link, s.ip, inner⟩ = ok (some record) := held
  have release := pair_release_eq tcp udp pair s.last_now
  dsimp only [transportsTakes, layer.Pair.Insts.Fictionet_coreLayerHoldsEither,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither] at release
  dsimp only [transportsTakes,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither] at arrived
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
    (StackEffect.Tx.ipMem R MB) s.ip = _ at held
  unfold deliver_ip_held layer.held_through
  rw [lowerHeld, held]
  simp only [upperRun, arrived, bind_ok, uncurry_apply_pair]
  have lesson := teach_eq tcp udp s pair inner s.last_now
  cases answer <;>
    simp only [arrivalRefusal, lesson, release, Std.bind_assoc, bind_ok, uncurry_apply_pair,
      layer.Chain.Insts.Fictionet_coreLayerTakes.held_refused,
      layer.Chain.Insts.Fictionet_coreLayerHolds.release]
  case' Refused =>
    congr 1
    funext refusal
  all_goals
    congr 1
    funext taught
    obtain ⟨ip, transports⟩ := taught
    simp [Std.bind_assoc]

/-- Both public arrival paths forward a held record, once the delivery has told
the transports of a route that ends (`told`), apply any path
lesson, then release IP's held packet with the same refusal. They return
identical layer states and the same cached Link deadline. -/
theorem deliver_ip_held_eq (s : Stack R MB) (u told : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit))
    (frame : Slice U8) (packet record link ip answer pair : _)
    (linkUp : linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link))
    (ipHeld : (ipTakes R MB).arrive s.ip s.last_now packet = ok (.Held, ip))
    (held : (ipTakes R MB).held ip = ok (some record))
    (first : StackEffect.RouteTold (glueUpper tcp udp) s.ip s.last_now u told)
    (arrived : (transportsTakes tcp udp).arrive
      ⟨told.tcp, fictionet_layer_tcp.PROTOCOL, told.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩
      s.last_now record = ok (answer, pair)) :
    Stack.deliver_frame (glueUpper tcp udp) s u frame =
      joinedDelivery tcp udp s told turn holder inner outer frame := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    StackEffect.Tx.linkMem s.link s.last_now { bytes := frame } = _ at linkUp
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    (StackEffect.Tx.ipMem R MB) s.ip s.last_now packet = _ at ipHeld
  have lower : (networkTakes R MB).arrive ⟨s.link, s.ip, inner⟩ s.last_now { bytes := frame } =
      ok (.Held, ⟨link, ip, inner⟩) := by
    unfold networkTakes
    dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
    simp only [linkUp, ipHeld, bind_ok, uncurry_apply_pair, layer.teach, ipLearns,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned]
  have forwards := held_record_join (R := R) (MB := MB) tcp udp { s with link, ip }
    told turn holder inner record answer pair held arrived
  unfold Stack.deliver_frame joinedDelivery ifaceArrive
  rw [linkUp, bind_ok]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
  rw [lower, bind_ok]
  simp only [deliver_ip_packet, first.goes_on, ipHeld, forwards, bind_ok, uncurry_apply_pair, Std.bind_assoc]
  congr 1
  funext result
  obtain ⟨ip, transports⟩ := result
  cases transports
  simp only [bind_ok, uncurry_apply_pair]

#print axioms deliver_ip_held_eq

end StackGlue
