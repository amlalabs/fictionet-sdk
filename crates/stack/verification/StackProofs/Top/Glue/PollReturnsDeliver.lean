import StackProofs.Top.Glue.PollPublicPollJoinRxWent

/-! # A native delivery returns when the joined layers' arrival does

The joined arrival is opened call by call. Each native call is one of them, so it returned too. The
one thing the native path leaves out, the path report after a record that is no error, only saves
it a call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackDriven.Prepare (ipTakes ipLearns networkTakes networkTold transportsTakes transportsLearns)

set_option autoImplicit false

namespace StackGlue.Poll

section Native

variable {R MB : Usize} {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O) (udp : fictionet_layer_udp.memory.Memory X U P D A)

local notation "Hosts" => upper.Transports.Insts.Fictionet_stackUpper tcp udp

/-- What a joined arrival shows of Link, of IP, and of the network made of them. -/
private theorem network_opens {link link' : StackDriven.LinkState} {ip : StackDriven.IpState R MB} {inner} {now : U64}
    {frame : Slice U8} {a low} {packet} (linkRan : linkTakes.arrive link now { bytes := frame } = ok (.Up packet, link'))
    (ran : (networkTakes R MB).arrive ⟨link, ip, inner⟩ now { bytes := frame } = ok (a, low)) :
    ∃ answer ip', (ipTakes R MB).arrive ip now packet = ok (answer, ip') := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    StackEffect.Tx.linkMem link now { bytes := frame } = _ at linkRan
  unfold networkTakes at ran
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes] at ran
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through at ran
  simp only [linkRan, bind_ok, uncurry_apply_pair] at ran
  obtain ⟨_, ran, _⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨answer, ip'⟩, ipRan, _⟩ := Library.bind_ok_inv ran
  exact ⟨answer, ip', ipRan⟩

/-- The network hands up the record IP hands up, and holds the packet IP holds. -/
private theorem network_is {link link' : StackDriven.LinkState} {ip ip' : StackDriven.IpState R MB} {inner} {now : U64}
    {frame : Slice U8} {packet} (linkRan : linkTakes.arrive link now { bytes := frame } = ok (.Up packet, link')) :
    (∀ record, (ipTakes R MB).arrive ip now packet = ok (.Up record, ip') →
      (networkTakes R MB).arrive ⟨link, ip, inner⟩ now { bytes := frame } = ok (.Up record, ⟨link', ip', inner⟩)) ∧
    ((ipTakes R MB).arrive ip now packet = ok (.Held, ip') →
      (networkTakes R MB).arrive ⟨link, ip, inner⟩ now { bytes := frame } = ok (.Held, ⟨link', ip', inner⟩)) := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    StackEffect.Tx.linkMem link now { bytes := frame } = _ at linkRan
  constructor
  all_goals
    intros
    rename_i ipRan
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      (StackEffect.Tx.ipMem R MB) ip now packet = _ at ipRan
    unfold networkTakes
    dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
    simp only [linkRan, ipRan, bind_ok, uncurry_apply_pair, layer.teach, StackDriven.Prepare.ipLearns,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned]

private theorem due_after (s : Stack R MB) : ∃ s', Stack.sync_link_due s = ok s' := by
  rw [StackEffect.sync_link_due_eq]; split <;> exact ⟨_, rfl⟩

/-- **The delivery to the two hosts returns**, when the joined layers' arrival does once the hosts are told of a route
that ends (`told`). -/
theorem hosts_deliver_returns (s : Stack R MB) (u told : upper.Transports T X B G C O U P D A) (turn holder : layer.Turn)
    (inner outer) (frame : Slice U8) {answer final} (first : FrameTold Hosts s frame u told)
    (joined : StackGlue.ifaceArrive tcp udp R MB ⟨⟨s.link, s.ip, inner⟩,
      ⟨told.tcp, fictionet_layer_tcp.PROTOCOL, told.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩, outer⟩ s.last_now
      { bytes := frame } = ok (answer, final)) :
    ∃ next hosts, Stack.deliver_frame Hosts s u frame = ok (next, hosts) := by
  obtain ⟨_, due⟩ := due_after { s with link := final.lower.lower, ip := final.lower.upper }
  have same_ : Stack.deliver_frame Hosts s u frame = StackGlue.joinedDelivery tcp udp s told turn holder inner outer frame →
      ∃ next hosts, Stack.deliver_frame Hosts s u frame = ok (next, hosts) := fun same_ => by
    rw [same_]
    unfold StackGlue.joinedDelivery
    simp only [joined, due, bind_ok, uncurry_apply_pair]
    exact ⟨_, _, rfl⟩
  obtain ⟨a, link, linkRan, first⟩ := first
  have opened := joined
  unfold StackGlue.ifaceArrive layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through at opened
  obtain ⟨⟨_, _, _⟩, opened, _⟩ := Library.bind_ok_inv opened
  obtain ⟨⟨na, low⟩, network, opened⟩ := Library.bind_ok_inv opened
  cases a with
  | Done => exact same_ (first ▸ StackGlue.deliver_link_done_eq tcp udp s _ _ _ _ _ frame link linkRan)
  | Refused why => exact same_ (first ▸ StackGlue.deliver_link_refused_eq tcp udp s _ _ _ _ _ frame why link linkRan)
  | Held => exact (LinkLayerTop.arrive_ne_held _ linkRan).elim
  | Up packet =>
    obtain ⟨ipAnswer, ip, ipRan⟩ := network_opens linkRan network
    cases ipAnswer with
    | Done => exact same_ (StackGlue.deliver_ip_consumed_eq tcp udp s _ _ _ _ _ _ frame packet link ip _ linkRan ipRan first (.inl rfl))
    | Refused why =>
      exact same_ (StackGlue.deliver_ip_consumed_eq tcp udp s _ _ _ _ _ _ frame packet link ip _ linkRan ipRan first (.inr ⟨why, rfl⟩))
    | Held =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (((network_is linkRan).2 ipRan).symm.trans network)
      obtain ⟨_, opened, _⟩ := Library.bind_ok_inv opened
      unfold layer.held_through at opened
      obtain ⟨record, read, opened⟩ := Library.bind_ok_inv opened
      cases record with
      | none => exact same_ (deliver_ip_held_none_eq tcp udp s _ _ _ _ _ _ frame packet link ip linkRan ipRan read first)
      | some record =>
        obtain ⟨_, opened, _⟩ := Library.bind_ok_inv opened
        obtain ⟨⟨answer, pair⟩, pairRan, _⟩ := Library.bind_ok_inv opened
        exact same_ (StackGlue.deliver_ip_held_eq tcp udp s _ _ _ _ _ _ frame packet record link ip answer pair linkRan ipRan
          read first pairRan)
    | Up record =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (((network_is linkRan).1 record ipRan).symm.trans network)
      unfold layer.up_through at opened
      obtain ⟨⟨answer, pair⟩, pairRan, opened⟩ := Library.bind_ok_inv opened
      obtain ⟨isError, kind⟩ : ∃ b, is_error record = ok b := by
        unfold is_error; repeat' split
        all_goals exact ⟨_, rfl⟩
      cases isError with
      | true => exact same_ (StackGlue.deliver_ip_up_eq tcp udp s _ _ _ _ _ _ frame packet record link ip answer pair true
          linkRan ipRan kind first pairRan (by simp))
      | false =>
        have hosts := StackGlue.transport_arrive_eq tcp udp told turn holder s.last_now record
        rw [pairRan, bind_ok] at hosts
        obtain ⟨ip', answered⟩ : ∃ ip', answer_ip_refusal ip s.last_now (StackGlue.arrivalRefusal answer) = ok ip' := by
          cases answer with
          | Refused why =>
            obtain ⟨_, refused, _⟩ := Library.bind_ok_inv opened
            obtain ⟨_, refused, _⟩ := Library.bind_ok_inv refused
            change (do
              let u ← (ipTakes R MB).refused ip s.last_now why
              ok (⟨link, u, inner⟩ : Network R MB)) = ok _ at refused
            obtain ⟨ip', run, _⟩ := Library.bind_ok_inv refused
            exact ⟨ip', run⟩
          | _ => exact ⟨ip, rfl⟩
        obtain ⟨_, due⟩ := due_after { s with link, ip := ip' }
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          s.link s.last_now { bytes := frame } = _ at linkRan
        change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          s.ip s.last_now packet = _ at ipRan
        unfold Stack.deliver_frame deliver_ip_packet
        simp only [linkRan, first.goes_on, ipRan, bind_ok, uncurry_apply_pair, kind, hosts, answered, Bool.false_eq_true, ↓reduceIte, due]
        exact ⟨_, _, rfl⟩

#print axioms hosts_deliver_returns

end Native

end StackGlue.Poll
