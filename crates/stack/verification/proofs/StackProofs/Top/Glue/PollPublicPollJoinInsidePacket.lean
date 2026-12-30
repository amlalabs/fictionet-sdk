import StackProofs.Top.Glue.PollPublicPollJoinInsideChain
import StackProofs.Top.Glue.PollPublicPollJoinInsideIp
import StackProofs.Top.Glue.PollPublicPollJoinReportsArrive
import StackProofs.Top.Glue.PollPublicPollJoinRxDeliver
import StackProofs.Top.Glue.PollPublicPollJoinRxJoined
import StackProofs.Top.Glue.PollPublicPollJoinUdpArrive

/-! # A packet that IP takes in inside the host is a step of the joined layers

Nothing passes below Link. What IP hands up, the transports take as they take a record of a frame: a record they hand back goes
to IP, and so does a path report. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (networkTold transportsTakes transportsLearns)

set_option autoImplicit false

namespace StackGlue.Poll

section Local

variable {im : IpMemory} {U : Type} {above : Upper U}

/-- A path report told to IP changes the host alone. -/
theorem path_too_big_host (ip : StackDriven.IpState im) (now : U64) (report : fictionet_interface_datagrams.TooBig) :
    fictionet_layer_ip.Ip.path_too_big (ipMem im) ip now report =
      Std.bind (fictionet_layer_ip.Host.path_too_big_local (ipMem im) ip.host now report) fun host => ok { ip with host } := by
  unfold fictionet_layer_ip.Ip.path_too_big fictionet_layer_ip.Host.path_too_big_local
  rw [Std.bind_assoc]
  congr 1
  funext ⟨_, _⟩
  simp only [uncurry_apply_pair, lift, bind_ok]
  cases report.destination with
  | V4 _ => rfl
  | V6 _ => dsimp only; split <;> first | rfl | simp only [bind_ok]

/-- The report that a packet inside the host leaves is taken as that of any packet. -/
private theorem error_taken_of_local {ip : StackDriven.IpState im} {host} {u u' : U} {now : U64}
    (run : tx.error_taken_local above im.mem ip.host u now = ok (host, u')) :
    error_taken above im.mem ip u now = ok ({ ip with host }, u') := by
  unfold tx.error_taken_local at run
  unfold error_taken
  obtain ⟨⟨report, next⟩, taken, run⟩ := Library.bind_ok_inv run
  rw [taken, bind_ok]
  cases report with
  | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl
  | some report =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    simp only [uncurry_apply_pair, path_too_big_host, told, bind_ok]

end Local

variable {p : PublicProfile} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64}
  {heard : Prop} {links : p.link.State → List PollLinkEv → Prop}
  {ips was : StackDriven.IpState p.ip → List PollIpEv → Prop}

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst
local notation "Hosts" => hosts PTcp PUdp
local notation "Layers" => Joined p.link p.ip p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr

/-- Link with IP, where Link is as `links` says and IP as `ips` says. -/
abbrev PublicNetAs (links : p.link.State → List PollLinkEv → Prop)
    (ips : StackDriven.IpState p.ip → List PollIpEv → Prop) := ChainInv p.link.takes (ipStill p.ip) links ips

/-- The transports in a step. -/
abbrev PublicTransportsWith (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64) (heard : Prop) :=
  fun (pair : TransportPair p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr) h =>
    PairInv ipUpRouted (PublicTcpSince m host T) (PublicUdpSince m) pair h ∧ FromBelow (TcpHears heard) h

/-- What crosses IP's upper side without a path report crosses that of Link with IP. -/
theorem net_crossed {next : StackDriven.IpState p.ip → List PollIpEv → Prop} {net : Network p.link p.ip}
    {ip : StackDriven.IpState p.ip} {more H}
    (plain : unlesson ipLessonCall ipLessonAnswer (List.map crossed more :
      List (Ev (fictionet_interface_frames.Wire (Slice U8)) _ _ _ fictionet_interface_frames.Device fictionet_interface_frames.Device _ _ _)) =
        List.map crossed more)
    (went : ∀ {h}, was net.upper h → next ip (h ++ List.map crossed more)) :
    Unlessoned ipLessonCall ipLessonAnswer (ChainInv p.link.takes (ipStill p.ip) links was) net H →
      Unlessoned ipLessonCall ipLessonAnswer (ChainInv p.link.takes (ipStill p.ip) links next) { net with upper := ip }
        (H ++ List.map crossed more) :=
  fun ⟨_, inv, is⟩ => ⟨_, inv.crossed_above went, by rw [unlesson_append, is, plain]⟩

/-- What passes the joined layers. -/
abbrev JoinedEv := StackEv (fictionet_interface_frames.Wire (Slice U8)) TcpNotice UdpLayerSim.Ab layer.NoUnit layer.NoUnit
  fictionet_interface_streams.tcp.TcpError fictionet_interface_datagrams_with_ports.RecvError fictionet_interface_frames.Device
  fictionet_interface_frames.Device TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer PublicUdpQuestion PublicUdpAnswer
  fictionet_interface_datagrams.SendRefusal

/-- What the joined layers handed up in `more` while nothing passed below Link: it marks the sockets, their entries hold it, and it
ends no datagram of the program. -/
structure PublicHeard (mtu : Nat) (before after : p.Sockets) (more : List JoinedEv) : Prop where
  quiet : NoFrames more
  marks : outs more ≠ [] → SocketsMarked after
  told : EntriesTold mtu before after (outs more)
  unended : ∀ x, .record (.Second x) ∈ outs more → udpReportFinish x = none

theorem PublicHeard.none {mtu : Nat} {before after : p.Sockets} (kept : SocketsKept before after) : PublicHeard mtu before after
    [] :=
  ⟨.nil, fun up => (up rfl).elim, .none kept, nofun⟩

theorem PublicHeard.append {mtu : Nat} {before mid after : p.Sockets} {a b : List JoinedEv} (first : PublicHeard mtu before mid a)
    (next : PublicHeard mtu mid after b) (keeps : SocketsMarked mid → SocketsMarked after) :
    PublicHeard mtu before after (a ++ b) where
  quiet := first.quiet.append next.quiet
  marks some := by
    rw [outs_append] at some
    by_cases none_ : outs a = []
    · exact next.marks (by simpa [none_] using some)
    · exact keeps (first.marks none_)
  told := outs_append a b ▸ first.told.trans next.told
  unended x here := by
    rw [outs_append] at here
    exact (List.mem_append.mp here).elim (first.unended x) (next.unended x)

/-- What the transports hand up as UDP's, UDP handed up. -/
private theorem second_arrived {pair after : TransportPair p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr} {now : U64}
    {record : StackDriven.IpUp} {y} (took : (transportsTakes PTcp PUdp).arrive pair now record = ok (.Up (.Second y), after)) :
    ∃ next, (udpTakes PUdp).arrive pair.second now record = ok (.Up y, next) := by
  unfold transportsTakes at took
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive] at took
  obtain ⟨_, -, took⟩ := Library.bind_ok_inv took
  split at took
  · obtain ⟨⟨a, _⟩, -, took⟩ := Library.bind_ok_inv took
    cases a <;> cases (Library.ok_pair_inj took).1
  split at took
  · obtain ⟨⟨a, _⟩, arrived, took⟩ := Library.bind_ok_inv took
    cases a <;> cases (Library.ok_pair_inj took).1
    exact ⟨_, arrived⟩
  · cases (Library.ok_pair_inj took).1

/-- A call of IP that nothing passes in. -/
theorem publicJoined_ip {s : p.Iface} {set : p.Sockets} {control : Control} {ip : StackDriven.IpState p.ip} {H}
    (at_ : PublicJoinedAs links was m host T heard (joinedView s set control) H)
    (went : ∀ {h}, was s.stack.ip h → ips ip h) :
    PublicJoinedAs links ips m host T heard (joinedView { s with stack := { s.stack with ip } } set control) H := by
  obtain ⟨h₁, h₂, net, transport, frame⟩ := at_
  refine ⟨h₁, h₂, ?_, transport, frame⟩
  rw [← List.append_nil h₁]
  exact net_crossed (more := []) rfl (fun held => by simpa using went held) net

/-- A path report that the sockets hold goes to IP, and nothing passes. -/
private theorem publicJoined_taught
    (lessons : Lessons (networkTold p.link p.ip) (transportsLearns PTcp PUdp)
      (Unlessoned ipLessonCall ipLessonAnswer (PublicNetAs links ips)) (PublicTransportsWith m host T heard)
      (fun now => now = T) fun _ => True)
    {s : p.Iface} {before after : p.Sockets} {control : Control} {ip : StackDriven.IpState p.ip} {H}
    (at_ : PublicJoinedAs links ips m host T heard (joinedView s before control) H)
    (run : error_taken Hosts p.ip.mem s.stack.ip (socketTransports before) T = ok (ip, socketTransports after)) :
    PublicJoinedAs links ips m host T heard (joinedView { s with stack := { s.stack with ip } } after control) H := by
  obtain ⟨h₁, h₂, net, transport, frame⟩ := at_
  obtain ⟨_, _, taught, net, transport, -⟩ := lessons.teach_read rfl net transport
  have native := StackGlue.teach_eq PTcp PUdp s.stack (socketPair before s.stack.turn control.holder) control.networkPending T
  rw [show error_taken Hosts p.ip.mem s.stack.ip _ T = _ from run, bind_ok] at native
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (taught.symm.trans native)
  exact ⟨h₁, h₂, net, transport, frame⟩

/-- **A packet that IP takes in inside the host.** `was` is what is known of IP before the packet left it, with the unit of a
transport that sent the packet. `ip` is IP when the packet arrives, and `went` puts all that IP did up to its answer on its record.
-/
theorem publicJoined_packet (udpLaws : PublicUdpLawfulSince p)
    (lessons : Lessons (networkTold p.link p.ip) (transportsLearns PTcp PUdp)
      (Unlessoned ipLessonCall ipLessonAnswer (PublicNetAs links ips)) (PublicTransportsWith m host T heard)
      (fun now => now = T) fun _ => True)
    (hands : HandsOff (PublicNetAs links ips) fun x =>
      evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence m.base.mtu)) x ∧ evidenceOk (some Udp.Host.udpArrivalEvidence) x)
    {s : p.Iface} (now : s.stack.last_now = T) {before after : p.Sockets} {control : Control} {ip : StackDriven.IpState p.ip}
    {taken last a} {packet : Slice U8} {H}
    (at_ : PublicJoinedAs links was m host T heard (joinedView s before control) H)
    (arrives : fictionet_layer_ip.Host.arrive_local (ipMem p.ip) ip.host T packet = ok (a, taken))
    (delivered : tx.deliver_local_packet (socketUpper p.tcp p.udp) p.ip.mem ip.host before T packet = ok (last, after))
    (marks : SocketsMarked after → heard) (settled : a ≠ .Held ∧ ∀ why, a ≠ .Refused why)
    (went : ∀ {h}, was s.stack.ip h → ips { ip with host := taken } (h ++ answer a))
    (back : ∀ {x why told h}, a = .Up x → RfcFormIpReading.ipBackUp why x →
      fictionet_layer_ip.Host.refused_local (ipMem p.ip) taken T why = ok told → was s.stack.ip h →
        ips { ip with host := told } (h ++ [.up (.record x), .above (.refusal why)])) :
    ∃ holder more, PublicJoinedAs links ips m host T heard
        (joinedView { s with stack := { s.stack with ip := { ip with host := last } } } after { control with holder }) (H ++ more) ∧
      PublicHeard m.base.mtu.val before after more := by
  subst now
  have hosts := socket_hosts_read (tcp := p.tcp) p.storage.udpEntries s control
  unfold tx.deliver_local_packet at delivered
  rw [arrives, bind_ok] at delivered
  cases a with
  | Held => exact absurd rfl settled.1
  | Refused why => exact absurd rfl (settled.2 why)
  | Done =>
    obtain ⟨_, told, same⟩ := Library.bind_ok_inv delivered
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
    refine ⟨control.holder, [], ?_, .none (unblocked_kept told)⟩
    rw [List.append_nil]
    exact publicJoined_told udpLaws (publicJoined_ip at_ (fun held => by simpa [answer] using went held)) told
  | Up x =>
    obtain ⟨error, _, delivered⟩ := Library.bind_ok_inv delivered
    obtain ⟨⟨refusal, mid⟩, gave, delivered⟩ := Library.bind_ok_inv delivered
    obtain ⟨told, answered, ended⟩ := Library.bind_ok_inv delivered
    obtain ⟨⟨reply, pair⟩, took, same⟩ := Library.bind_ok_inv
      ((StackGlue.transport_arrive_eq PTcp PUdp (socketTransports before) s.stack.turn control.holder _ x).symm.trans
          (hosts.arrive gave))
    obtain ⟨rfl, table⟩ := Library.ok_pair_inj same
    have view : pair = socketPair mid s.stack.turn pair.holder := by
      obtain ⟨first, second, turn⟩ := pair_arrive_keeps_control PTcp PUdp took
      obtain ⟨tcp, udp⟩ := StackDriven.Transports.mk.inj table
      cases pair
      simp only at first second turn tcp udp
      simp only [first, second, turn, tcp, udp]
    obtain ⟨-, ofTcp, ofUp⟩ := socket_arrive_marks gave
    -- After the answer, a path report at most goes to IP.
    have rest : SocketsKept mid after ∧
        (error_taken Hosts p.ip.mem { ip with host := told } (socketTransports mid) s.stack.last_now =
        ok ({ ip with host := last }, socketTransports after) ∨ last = told ∧ after = mid) := by
      split at ended
      · have taken := error_taken_of_local (ip := { ip with host := told }) ended
        exact ⟨error_taken_kept taken, .inl (hosts.error_taken taken)⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ended
        exact ⟨.refl _, .inr ⟨rfl, rfl⟩⟩
    obtain ⟨kept, rest⟩ := rest
    have unended : ∀ y, reply = .Up (.Second y) → udpReportFinish y = none := by
      rintro y rfl
      obtain ⟨_, _, net, ⟨⟨_, _, _, udp, _⟩, _⟩, _⟩ := id at_
      obtain ⟨_, arrived⟩ := second_arrived took
      exact udp.1.arrival_unended
        (hands.unlessoned _ _ _ (net_crossed (more := [.inl (.record x)]) rfl went net) (by simp [crossed])).2 arrived
    have joined := at_.handed_up (publicTransports_lawful udpLaws) rfl (x := x)
      (mid := { (joinedView s before control).lower with upper := { ip with host := taken } })
      (low := { (joinedView s before control).lower with upper := { ip with host := told } })
      (net_crossed (more := [.inl (.record x)]) rfl went)
      (fun inv here => ⟨hands.unlessoned _ _ _ inv here, fun isTcp => marks (.inl (kept.arrived (ofTcp isTcp).1))⟩)
      took (transports_arrive_ne_held PTcp PUdp took)
      (fun none_ => by
        cases reply with
        | Refused why => exact absurd rfl (none_ why)
        | _ => cases Library.ok_inj answered; rfl)
      (fun is holds => by
        subst is
        exact net_crossed (more := [.inl (.record x), .inr (.refusal _)]) rfl
          (back rfl (ipBackUp_eq_pairBack ▸ holds) answered))
    rw [view] at joined
    refine ⟨pair.holder, answer (handedOn reply), ?_, ?_, fun up => ?_, ?_, fun y here => ?_⟩
    · rcases rest with report | ⟨rfl, rfl⟩
      · exact publicJoined_taught (s := { s with stack := { s.stack with ip := { ip with host := told } } })
          (control := { control with holder := pair.holder }) lessons joined report
      · exact joined
    · cases reply <;> exact ⟨rfl, rfl⟩
    · cases reply with
      | Up _ => exact .inl (kept.arrived (ofUp took))
      | _ => exact (up rfl).elim
    · refine Eq.mpr (congrArg (EntriesTold _ _ _) ?_) ((socket_arrive_told gave took).trans (.none kept))
      cases reply <;> rfl
    · cases reply <;> simp [handedOn, answer] at here
      exact unended y (by rw [here])

#print axioms publicJoined_packet

end StackGlue.Poll
