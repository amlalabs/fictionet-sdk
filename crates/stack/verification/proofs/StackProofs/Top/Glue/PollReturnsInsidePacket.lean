import StackProofs.Top.Glue.PollPublicPollJoinInsidePacket
import StackProofs.Top.Glue.PollReturnsAbove

/-! # A packet that IP takes in inside the host is delivered, and that returns -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (networkTold transportsLearns)

set_option autoImplicit false

namespace StackGlue.Poll

/-- A path report of a packet inside the host goes to IP as that of any packet does. -/
private theorem error_taken_local_of {im : IpMemory} {U : Type} {above : Upper U} {ip ip' : StackDriven.IpState im} {u u' : U}
    {now : U64} (run : error_taken above im.mem ip u now = ok (ip', u')) :
    ∃ host, tx.error_taken_local above im.mem ip.host u now = ok (host, u') := by
  unfold error_taken at run
  unfold tx.error_taken_local
  obtain ⟨⟨report, next⟩, taken, run⟩ := Library.bind_ok_inv run
  rw [taken, bind_ok]
  cases report with
  | none => cases Library.ok_inj run; exact ⟨_, rfl⟩
  | some report =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rw [path_too_big_host] at told
    obtain ⟨host, told, -⟩ := Library.bind_ok_inv told
    exact ⟨host, by simp only [uncurry_apply_pair, told, bind_ok]⟩

variable {p : PublicProfile} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64}
  {heard : Prop} {links : p.link.State → List PollLinkEv → Prop}
  {ips was : StackDriven.IpState p.ip → List PollIpEv → Prop}

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst

/-- **The delivery of a packet that IP takes in inside the host returns.** `was` is what is known of IP before the packet left it,
`ip` is IP when the packet arrives, `went` puts all that IP did up to its answer on its record, and `back` says that IP takes back
what it handed up. -/
theorem deliver_local_packet_returns (udpLaws : PublicUdpLawfulSince p)
    (lessons : Lessons (networkTold p.link p.ip) (transportsLearns PTcp PUdp)
      (Unlessoned ipLessonCall ipLessonAnswer (PublicNetAs links ips)) (PublicTransportsWith m host T heard)
      (fun now => now = T) fun _ => True)
    (hands : HandsOff (PublicNetAs links ips) fun x =>
      evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence m.base.mtu)) x ∧ evidenceOk (some Udp.Host.udpArrivalEvidence) x)
    {s : p.Iface} (now : s.stack.last_now = T) {before : p.Sockets} {control : Control} {ip : StackDriven.IpState p.ip}
    {taken a} {packet : Slice U8} {H}
    (at_ : PublicJoinedAs links was m host T heard (joinedView s before control) H) (hears : heard)
    (arrives : fictionet_layer_ip.Host.arrive_local (ipMem p.ip) ip.host T packet = ok (a, taken))
    (went : ∀ {h}, was s.stack.ip h → ips { ip with host := taken } (h ++ answer a))
    (back : ∀ {x why}, a = .Up x → RfcFormIpReading.ipBackUp why x → ∃ told,
      fictionet_layer_ip.Host.refused_local (ipMem p.ip) taken T why = ok told ∧
        ∀ {h}, was s.stack.ip h →
          ips { ip with host := told } (h ++ [.up (.record x), .above (.refusal why)])) :
    ∃ last after, tx.deliver_local_packet (socketUpper p.tcp p.udp) p.ip.mem ip.host before T packet = ok (last, after) := by
  subst now
  have sockets := sockets_back s control
  obtain ⟨h₁, h₂, net, transport, -⟩ := at_
  unfold tx.deliver_local_packet
  rw [arrives, bind_ok]
  cases a with
  | Held | Refused => exact ⟨_, _, rfl⟩
  | Done =>
    obtain ⟨_, run, -⟩ := (publicTransports_lawful udpLaws).unblocked transport
    obtain ⟨_, told, -⟩ := sockets.unblocked
      ((StackGlue.transport_unblocked_eq PTcp PUdp (socketTransports before) s.stack.turn control.holder).trans
        ((congrArg (Std.bind · _) run).trans (Std.bind_ok _ _)))
    exact ⟨_, _, (congrArg (Std.bind · _) told).trans (Std.bind_ok _ _)⟩
  | Up x =>
    have handed := net_crossed (more := [.inl (.record x)]) rfl went net
    obtain ⟨reply, pair, run, holds, took⟩ := (publicTransports_lawful udpLaws).arrive _ rfl x
      ⟨hands.unlessoned _ _ _ handed (by simp [crossed]), fun _ => hears⟩ transport
    have settled := transports_arrive_ne_held PTcp PUdp run
    obtain ⟨mid, gave, same⟩ := sockets.arrive
      ((StackGlue.transport_arrive_eq PTcp PUdp (socketTransports before) s.stack.turn control.holder _ x).trans
        ((congrArg (Std.bind · _) run).trans (Std.bind_ok _ _)))
    obtain ⟨_, transport⟩ : ∃ h, PublicTransportsWith m host s.stack.last_now heard pair h := by
      rcases took with ⟨_, kept, -⟩ | ⟨-, kept⟩
      · exact ⟨_, kept settled⟩
      · exact ⟨_, kept⟩
    obtain ⟨told, answered, _, net⟩ : ∃ told,
        tx.answer_local_refusal p.ip.mem taken s.stack.last_now (arrivalRefusal reply) = ok told ∧
        ∃ h, Unlessoned ipLessonCall ipLessonAnswer (PublicNetAs links ips)
          { (joinedView s before control).lower with upper := { ip with host := told } } h := by
      cases reply with
      | Refused why =>
        obtain ⟨told, ran, kept⟩ := back rfl (ipBackUp_eq_pairBack ▸ holds)
        exact ⟨told, ran, _, net_crossed (more := [.inl (.record x), .inr (.refusal why)]) rfl kept net⟩
      | _ => exact ⟨taken, rfl, _, handed⟩
    obtain ⟨error, is⟩ : ∃ error, is_error x = ok error := by
      rcases x with (_ | _) | _ <;> exact ⟨_, rfl⟩
    have gave : fictionet_stack.sockets.SocketSet.Insts.Fictionet_stackUpper.arrive p.tcp p.udp before s.stack.last_now x = _ :=
        gave
    simp only [uncurry_apply_pair, is, gave, answered, bind_ok]
    cases error with
    | false => exact ⟨_, _, rfl⟩
    | true =>
      obtain ⟨_, _, taught, -⟩ := lessons.teach_read rfl net transport
      have native := StackGlue.teach_eq PTcp PUdp { s.stack with ip := { ip with host := told } } pair control.networkPending
          s.stack.last_now
      obtain ⟨⟨_, _⟩, taken, -⟩ := Library.bind_ok_inv (native.symm.trans taught)
      obtain ⟨last, taken, -⟩ := sockets.error_taken (same ▸ taken)
      obtain ⟨host, taken⟩ := error_taken_local_of taken
      exact ⟨host, last, taken⟩

#print axioms deliver_local_packet_returns

end StackGlue.Poll
