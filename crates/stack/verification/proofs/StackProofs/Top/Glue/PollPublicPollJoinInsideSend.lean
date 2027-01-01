import IpLayer.Top.Wrap
import StackProofs.Top.Glue.InsideNoPlace
import StackProofs.Top.Glue.PollDeviceGrantLengths
import StackProofs.Top.Glue.PollNetTraceTcpEmits
import StackProofs.Top.Glue.PollPublicPollJoinGave
import StackProofs.Top.Glue.PollPublicPollJoinInsideOwed
import StackProofs.Top.Glue.PollPublicPollJoinInsideSendIp
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerLength

/-! # A packet that a transport sends to the host itself is a step of the joined layers

The transport gives IP one unit, and the four layers go on from the model that has it: IP writes the packet and takes it in, and the
transports take what IP hands up; then the messages that IP owes the host itself for it are taken in. Nothing passes below Link. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin
open StackEffect.Tx (ipMem Drained WroteScratch BodyWritten EmitLocalTcp EmitLocalUdp)
open StackEffect.Iface (TcpStayed UdpStayed)
open IpLayerFrontFitting (paths6)

set_option autoImplicit false

namespace StackGlue.Poll

section Layer

variable {S Bl Ab Rq Ur Rd Rf Q A N K : Type} {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat}
  {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop} {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop} {arrivalOk : Bl → Prop} {header : Option (S → Prop)}

/-- What a layer prepares and then writes goes down, at the size it asked for. -/
theorem _root_.Machines.Calls.Lawful.sends
    {fills : Option (Rq → Nat)} (laws : Lawful m api bound back backUp Inv sized sizedDown okT (fun _ _ => False) arrivalOk header (fills := fills)) {s mid after : S} {h}
    {now : U64} (ok_ : okT now) (inv : Inv s h) {hd} (offered : m.LayerInst.prepare s now = ok (some hd, mid))
        {out written : Slice U8}
    (length : out.length = hd.len.val) (emitted : m.LayerInst.emit mid now out = ok (after, written)) :
    sizedDown hd.requested hd.len.val ∧ Inv after (h ++ [.down (.unit hd.requested written.val)]) := by
  obtain ⟨_, _, _, ran, grew, -, more⟩ := laws.prepare now ok_ inv
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (offered.symm.trans ran)
  obtain ⟨-, sized, emit, -⟩ := more _ rfl
  obtain ⟨_, _, ran, -, went⟩ := emit _ length
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (emitted.symm.trans ran)
  exact ⟨sized, grew.eq_of_not id ▸ went⟩

end Layer

variable {p : PublicProfile} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {heard : Prop}
  {links : p.link.State → List PollLinkEv → Prop} {older : List StackBoundary.Frame → Prop}

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst

/-- IP asks for the octets of the whole packet. -/
theorem inside_bytes {s : StackDriven.IpState p.ip} {rq hd} {len total : Usize}
    (header : fictionet_layer_ip.Ip.header_inside (ipMem p.ip) s rq = ok (.Now hd))
    (payload : rq.payload.val = min len.val 4294967295) (sum : hd.len + len = ok total) : hd.requested.bytes.val = total.val := by
  have size := (IpLayerTop.header_inside_size header).1
  have added := UScalar.add_equiv hd.len len
  rw [sum] at added
  have whole := size.whole
  have least := size.least
  have most : hd.requested.bytes.val ≤ 4294967295 := by scalar_tac
  have total_ := added.2.1
  omega

variable {tcpLog : List TcpLayerTopJoin.TcpSettleEv} {tcp : List TcpLayerTopJoin.LayerEvSettle}
    {items : List PublicUdpHistoryItem} {udp : PublicSourceHistory}
    {log : PublicUdpLog}
  {accepted : List PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)}

/-- **IP's part of a packet that a transport sends to the host itself**, from the model that has the unit: the packet arrives, what
IP did up to its answer is on its record, and it takes back what a transport hands back. -/
theorem publicIp_gave (within : callNow T = T) {s : stackOn! p.link p.ip} (ready : IpTurnReadyAt T s.ip) {rq hd}
    (header : fictionet_layer_ip.Ip.header_inside (ipMem p.ip) s.ip rq = ok (.Now hd))
    (home : tx.Stack.turns_back p.link.mem p.ip.mem s rq.destination = ok true) (not4 : rq.protocol.val ≠ 1)
    (not6 : rq.protocol.val ≠ 58) (bare : rq.protocol.val ≠ 17 → rq.options.len = 0#u8)
    {room packet : Slice U8} (length : room.length = hd.requested.bytes.val) {memory} (written : WroteScratch s.ip memory)
    {wrapped} (wraps : fictionet_layer_ip.Host.wrap_inside (ipMem p.ip) s.ip.host T rq room = ok (wrapped, packet))
    (since : PublicIpTimed m T s.ip []) (now : s.last_now = T) :
    let unit := (rq, room.val.drop hd.len.val)
    ∃ ipLog, PublicIpGave m T unit packet.val ipLog ∧ ∃ a taken, fictionet_layer_ip.Host.arrive_local (ipMem p.ip) wrapped T packet
        = ok (a, taken) ∧
      IpLayerTop.routing taken = IpLayerTop.routing wrapped ∧
      (FictionetSpec.Ip.v4Version (IpLayerWire.wire packet.val) = 4 ∧ a = .Done ∨ ∃ d, a = .Up (.Upward (.Transport rq.protocol d))) ∧
      PublicIpLeft (m.gave unit ipLog tcpLog tcp udp accepted ends) T (OwesStill s) none
          (max m.base.ring s.ip.host.icmp.len.val)
        { s.ip with host := taken, reasm := { s.ip.reasm with memory } } (answer a) ∧
      ∀ {x why}, a = .Up x → RfcFormIpReading.ipBackUp why x →
        ∃ told, fictionet_layer_ip.Host.refused_local (ipMem p.ip) taken T why = ok told ∧
          PublicIpLeft (m.gave unit ipLog tcpLog tcp udp accepted ends) T (OwesStill s) none
              (max m.base.ring s.ip.host.icmp.len.val)
            { s.ip with host := told, reasm := { s.ip.reasm with memory } }
            [.up (.record x), .above (.refusal why)] := by
  have time : callTime T = T.val := (callNow_val T).symm.trans (congrArg (·.val) within)
  obtain ⟨ipLog, _, _, a, taken, ran, sent, came, routed, goes, here, went, few, back⟩ :=
    publicIp_crosses_inside (tcpLog := tcpLog) (tcp := tcp) (udp := udp) (accepted := accepted) (ends := ends) within ready header
      home not4 not6 bare length written since now
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (wraps.symm.trans ran)
  refine ⟨ipLog, sent, a, taken, came, routed, goes.imp_left fun dropped => ⟨dropped.2.1, dropped.2.2.2⟩,
    ⟨went, ⟨by dsimp only; rw [here, time], by cases a <;> simp [answer, NoUnitAbove]⟩, few, nofun⟩,
    fun is holds => ?_⟩
  obtain ⟨told, refused, here, handed, few⟩ := back is holds
  exact ⟨told, refused, handed, ⟨by dsimp only; rw [here, time], by simp [NoUnitAbove]⟩, few, nofun⟩

/-- A packet of the host itself is about to arrive: `ip` is IP once it has left, and `m` has its unit. -/
structure PublicInside (links : p.link.State → List PollLinkEv → Prop) (m : PublicModel p)
    (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64) (heard : Prop) (s : p.Iface) (set : p.Sockets)
        (control : Control)
    (ip : StackDriven.IpState p.ip) (protocol : U8) (packet : Slice U8)
    (older : List StackBoundary.Frame → Prop) : Prop where
  linked : LinkedRecords m.linkEvents m.ipEvents
  start : PublicJoinedAs links (fun _ h => h = []) m host T heard (joinedView s set control) []
  clock : ip.host.now = T
  arrives : ∃ a taken, fictionet_layer_ip.Host.arrive_local (ipMem p.ip) ip.host T packet = ok (a, taken) ∧
    IpLayerTop.routing taken = IpLayerTop.routing ip.host ∧
    (FictionetSpec.Ip.v4Version (IpLayerWire.wire packet.val) = 4 ∧ a = .Done ∨ ∃ d, a = .Up (.Upward (.Transport protocol d))) ∧
    PublicIpLeft m T older none (max m.base.ring ip.host.icmp.len.val) { ip with host := taken } (answer a) ∧
    ∀ {x why}, a = .Up x → RfcFormIpReading.ipBackUp why x →
      ∃ told, fictionet_layer_ip.Host.refused_local (ipMem p.ip) taken T why = ok told ∧
        PublicIpLeft m T older none (max m.base.ring ip.host.icmp.len.val) { ip with host := told } [.up (.record x), .above (.refusal why)]

/-- A packet that a transport wrote for the host itself, and that IP wrapped, is about to arrive. The transports are as in `mid`
when they have written it. -/
theorem publicInside_gave (linked : LinkedRecords m.linkEvents m.ipEvents) {s : p.Iface} (within : callNow T = T)
    (ready : IpTurnReadyAt T s.stack.ip) {mid : p.Sockets} {turn : layer.Turn}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} {hd} {total : Usize}
    (header : fictionet_layer_ip.Ip.header_inside (ipMem p.ip) s.stack.ip unit.requested = ok (.Now hd))
    (home : tx.Stack.turns_back p.link.mem p.ip.mem s.stack unit.requested.destination = ok true)
    (not4 : unit.requested.protocol.val ≠ 1) (not6 : unit.requested.protocol.val ≠ 58)
    (bare : unit.requested.protocol.val ≠ 17 → unit.requested.options.len = 0#u8)
    (payload : unit.requested.payload.val = min unit.len.val 4294967295) (sum : hd.len + unit.len = ok total)
    {out body room packet : Slice U8} {wrapped memory} (same : body.length = out.length)
    (stood : BodyWritten ⟨hd.len, total, unit.requested⟩ out body room)
    (wraps : fictionet_layer_ip.Host.wrap_inside (ipMem p.ip) s.stack.ip.host T unit.requested room = ok (wrapped, packet))
    (written : WroteScratch s.stack.ip memory)
    (gave : PublicGave m host T mid (unit.requested, body.val) tcpLog tcp items udp log accepted ends)
    (link : links s.stack.link []) (since : PublicIpTimed m T s.stack.ip []) (now : s.stack.last_now = T)
    (control : Control) :
    ∃ ipLog, PublicIpGave m T (unit.requested, body.val) packet.val ipLog ∧
      PublicInside links (m.gave (unit.requested, body.val) ipLog tcpLog tcp udp accepted ends) mid.tcp.host T heard
        { s with stack := { s.stack with ip := { s.stack.ip with host := wrapped, reasm := { s.stack.ip.reasm with memory } }, turn
            } }
        mid control { s.stack.ip with host := wrapped, reasm := { s.stack.ip.reasm with memory } } unit.requested.protocol packet (OwesStill s.stack) := by
  obtain ⟨-, long, behind⟩ := stood.stands same
  have arrives := publicIp_gave (tcpLog := tcpLog) (tcp := tcp) (udp := udp) (accepted := accepted) (ends := ends) within ready
      header home not4 not6 bare
    (long.trans (inside_bytes header payload sum).symm) written wraps since now
  obtain ⟨-, owes, -, -, is⟩ := IpLayerTop.host_wrap_keeps (IpLayerTop.wrap_of_inside wraps)
  rw [show room.val.drop hd.len.val = body.val from behind, ← owes] at arrives
  obtain ⟨ipLog, sent, arrives⟩ := arrives
  exact ⟨ipLog, sent, {
    linked := by
      simpa using LinkedRecords.append linked (LinkedRecords.mk (h₁ := []) (h₂ := [.above (.unit unit.requested body.val)]) rfl rfl)
    start := publicJoined_start link rfl gave.tcpSince gave.udpSince
    clock := by
      have time : callTime T = T.val := (callNow_val T).symm.trans (congrArg (·.val) within)
      exact UScalar.eq_of_val_eq (by rw [is, within]; exact Nat.max_eq_right (ready.ceiling.trans_eq time))
    arrives }⟩

/-- The clock stands while the packet is delivered. -/
theorem PublicInside.stands {s : p.Iface} {set after : p.Sockets} {control : Control} {ip : StackDriven.IpState p.ip}
    {protocol : U8} {packet : Slice U8} {last} (inside : PublicInside links m host T heard s set control ip protocol packet older)
    (delivered : tx.deliver_local_packet (socketUpper p.tcp p.udp) p.ip.mem ip.host set T packet = ok (last, after)) :
    last.now = T :=
  (StackEffect.Tx.deliver_local_packet_run delivered).keeps (fun at_ => at_.1.host.now = T)
    (fun call kept => inside_call_clock call kept) inside.clock

/-- The next hops are chosen from what they were chosen from before. -/
theorem PublicInside.routed {s : p.Iface} {set after : p.Sockets} {control : Control} {ip : StackDriven.IpState p.ip}
    {protocol : U8} {packet : Slice U8} {last} (inside : PublicInside links m host T heard s set control ip protocol packet older)
    (delivered : tx.deliver_local_packet (socketUpper p.tcp p.udp) p.ip.mem ip.host set T packet = ok (last, after)) :
    IpLayerTop.routing last = IpLayerTop.routing ip.host :=
  delivered_routing delivered fun ran => by
    obtain ⟨_, _, arrives, routed, -⟩ := inside.arrives
    cases Library.ok_inj (arrives.symm.trans ran)
    exact routed

/-- The packet leaves what paths take. -/
theorem PublicInside.paths {s : p.Iface} {set after : p.Sockets} {control : Control} {ip : StackDriven.IpState p.ip}
    {protocol : U8} {packet : Slice U8} {last} (inside : PublicInside links m host T heard s set control ip protocol packet older)
    (delivered : tx.deliver_local_packet (socketUpper p.tcp p.udp) p.ip.mem ip.host set T packet = ok (last, after)) :
    paths6 last = paths6 ip.host :=
  delivered_paths delivered fun ran => by
    obtain ⟨_, _, arrives, _, goes, -⟩ := inside.arrives
    cases Library.ok_inj (arrives.symm.trans ran)
    exact goes.imp_right fun goes => ⟨_, goes⟩

/-- TCP hears errors at most from a packet for another transport. -/
theorem PublicInside.beside_tcp {s : p.Iface} {set after : p.Sockets} {control : Control} {ip : StackDriven.IpState p.ip}
    {protocol : U8} {packet : Slice U8} {last} (inside : PublicInside links m host T heard s set control ip protocol packet older)
    (other : protocol ≠ fictionet_layer_tcp.PROTOCOL)
    (delivered : tx.deliver_local_packet (socketUpper p.tcp p.udp) p.ip.mem ip.host set T packet = ok (last, after)) :
    ∃ own, own.tcp = set.tcp ∧ HearsErrors (socketUpper p.tcp p.udp) T own after :=
  have ⟨_, _, arrives, _, goes, _⟩ := inside.arrives
  deliver_local_beside_tcp other (goes.imp_left And.right) arrives delivered

/-- The packet is delivered. What the host owes itself then is still to be taken in. -/
theorem PublicInside.joined (udpLaws : PublicUdpLawfulSince p)
    (related : ∀ {link h}, links link h → ∃ s l, m.base.link.Rel₁ s l (m.linkEvents ++ h)) {s : p.Iface} {set after : p.Sockets}
    {control : Control} {ip : StackDriven.IpState p.ip} {protocol : U8} {packet : Slice U8} {last}
    (inside : PublicInside links m host T heard s set control ip protocol packet older) (now : s.stack.last_now = T)
    (delivered : tx.deliver_local_packet (socketUpper p.tcp p.udp) p.ip.mem ip.host set T packet = ok (last, after))
    (marks : SocketsMarked after → heard) :
    ∃ holder more, PublicJoinedAs links (PublicIpLeft m T older none (max m.base.ring ip.host.icmp.len.val)) m host T heard
        (joinedView { s with stack := { s.stack with ip := { ip with host := last } } } after { control with holder }) more ∧
      PublicHeard set after more := by
  obtain ⟨a, taken, arrives, -, goes, went, back⟩ := inside.arrives
  exact publicJoined_packet udpLaws (publicOuter_lessons udpLaws publicIp_left_told).toHeldLessons.toLessons
    (publicNet_hands publicIp_left_reads inside.linked related) now inside.start arrives delivered marks
    (by obtain ⟨-, rfl⟩ | ⟨_, rfl⟩ := goes <;> exact ⟨nofun, nofun⟩)
    (by rintro _ rfl; exact went) fun is holds ran none_ => by
      obtain ⟨_, same, kept⟩ := back is holds
      cases Library.ok_inj (same.symm.trans ran)
      cases none_
      exact kept

/-- The packet is delivered, and `rest` takes in what the host then owes itself. -/
private theorem PublicInside.settles (udpLaws : PublicUdpLawfulSince p)
    (related : ∀ {link h}, links link h → ∃ s l, m.base.link.Rel₁ s l (m.linkEvents ++ h)) {s : p.Iface}
        {set after set' : p.Sockets}
    {control : Control} {ip ip' : StackDriven.IpState p.ip} {protocol : U8} {packet : Slice U8} {last}
    (inside : PublicInside links m host T heard s set control ip protocol packet older) (now : s.stack.last_now = T)
        (within : callNow T = T)
    (delivered : tx.deliver_local_packet (socketUpper p.tcp p.udp) p.ip.mem ip.host set T packet = ok (last, after))
    {away : Bool} (medium : Stack.is_ip_medium p.link.mem p.ip.mem s.stack = ok away)
        (apart : (m.base.ipCfg.loopback && away) = false)
    (takes : m.Apart)
    (rest : Drained (socketUpper p.tcp p.udp) s.stack last.icmp.count.val ({ ip with host := last }, after) (ip', set'))
    (marks : SocketsMarked set' → heard) :
    IpLayerTop.routing ip'.host = IpLayerTop.routing ip.host ∧ ip'.host.now = T ∧
      (ip'.host.icmp.len.val < max m.base.ring ip.host.icmp.len.val ∨ paths6 ip'.host = paths6 ip.host) ∧
      ∃ holder more, PublicJoinedOver links m host T (PublicAtMost p T) heard
        (joinedView { s with stack := { s.stack with ip := ip' } } set' { control with holder }) more ∧
      PublicHeard set set' more ∧
      (T.val < ip.reasm.earliest.val → InsideSettled { s.stack with ip := ip' }) ∧ OwesOf older ip' ∧
      (protocol ≠ fictionet_layer_tcp.PROTOCOL → ∃ own, own.tcp = set.tcp ∧ HearsErrors (socketUpper p.tcp p.udp) T own
          set') := by
  have marked : SocketsMarked after → SocketsMarked set' :=
    rest.run.keeps (fun at_ => SocketsMarked at_.2) (fun call mark => inside_call_marks call mark)
  obtain ⟨_, more, joined, heard₁⟩ := inside.joined udpLaws related now delivered (marks ∘ marked)
  obtain ⟨_, _, ⟨_, ⟨_, _, -, left, -⟩, -⟩, -, -⟩ := id joined
  have stood := inside.stands delivered
  have here := (rest.run.keeps (fun at_ => at_.1.host.now = s.stack.last_now) (fun call kept => inside_call_clock call kept)
    (stood.trans now.symm)).trans now
  obtain ⟨routed, fewer, holder, more', joined, heard₂, hears, settled, owed⟩ :=
    publicJoined_drained (frames := none) udpLaws inside.linked related now within medium apart takes rest (publicIp_count left.1) stood marks
      (publicJoined_ip (s := { s with stack := { s.stack with ip := { ip with host := last } } }) joined fun now =>
        ⟨now.1, now.2.1, le_rfl, nofun⟩)
  exact ⟨routed.trans (inside.routed delivered), here,
    fewer.elim (fun same => .inr ((congrArg (paths6 ·.1.host) same :).trans (inside.paths delivered))) (.inl <| ·.1.trans_le left.2.2.1),
    holder, more ++ more', joined, heard₁.append heard₂ marked, settled, owed,
    fun other => (inside.beside_tcp other delivered).imp fun _ => .imp_right (.trans · hears)⟩

/-- A report that IP makes next finds its place: a message of the host itself was taken in, or IP owes what it did and paths
take what they did. -/
private theorem head_after {s : stackOn! p.link p.ip} {ip : StackDriven.IpState p.ip} (ready : IpTurnReadyAt T s.ip)
    (within : callNow T = T) (here : ip.host.now = T) (most : ip.host.icmp.most.val = s.ip.host.icmp.most.val)
    (owed : OwesOf (OwesStill s) ip)
    (kept : ip.host.icmp.len.val < max s.ip.host.icmp.most.val s.ip.host.icmp.len.val ∨ paths6 ip.host = paths6 s.ip.host) (settled : InsideSettled s) :
    IpLayerTop.HeadReady (ipMem p.ip) (callTime T) ip.host := by
  have time : ip.host.now.val = callTime T := by rw [here]; exact (congrArg (·.val) within).symm.trans (callNow_val T)
  obtain ⟨_, owes, still⟩ := owed
  rcases kept with place | paths
  · have same : ip.host.icmp.len.val = s.ip.host.icmp.len.val := by rw [← owes.messages, (still settled).messages]
    exact ⟨fun _ => time, _, owes, .inl (by have := owes.messages; omega)⟩
  · exact ready.head.kept paths (time ▸ ready.ceiling) time.le (still settled) owes (UScalar.eq_of_val_eq most)

/-- **A packet that a transport sends to the host itself**, from the model that has the unit. The transports are as in `mid` when
they have written it, and `rest` takes in what the host then owes itself. -/
theorem publicJoined_gave (udpLaws : PublicUdpLawfulSince p)
    (linked : LinkedRecords m.linkEvents m.ipEvents)
    (related : ∀ {link h}, links link h → ∃ s l, m.base.link.Rel₁ s l (m.linkEvents ++ h)) {s : p.Iface}
        (now : s.stack.last_now = T)
    (within : callNow T = T) (ready : IpTurnReadyAt T s.stack.ip) {mid after set' : p.Sockets} {turn : layer.Turn}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} {hd} {total : Usize}
    (header : fictionet_layer_ip.Ip.header_inside (ipMem p.ip) s.stack.ip unit.requested = ok (.Now hd))
    (home : tx.Stack.turns_back p.link.mem p.ip.mem s.stack unit.requested.destination = ok true)
    (not4 : unit.requested.protocol.val ≠ 1) (not6 : unit.requested.protocol.val ≠ 58)
    (bare : unit.requested.protocol.val ≠ 17 → unit.requested.options.len = 0#u8)
    (payload : unit.requested.payload.val = min unit.len.val 4294967295) (sum : hd.len + unit.len = ok total)
    {out body room packet : Slice U8} {wrapped last memory ip} (same : body.length = out.length)
    (stood : BodyWritten ⟨hd.len, total, unit.requested⟩ out body room)
    (wraps : fictionet_layer_ip.Host.wrap_inside (ipMem p.ip) s.stack.ip.host T unit.requested room = ok (wrapped, packet))
    (written : WroteScratch s.stack.ip memory)
    (gave : PublicGave m host T mid (unit.requested, body.val) tcpLog tcp items udp log accepted ends)
    (delivered : tx.deliver_local_packet (socketUpper p.tcp p.udp) p.ip.mem wrapped mid T packet = ok (last, after))
    (rest : Drained (socketUpper p.tcp p.udp)
      { s.stack with ip := { s.stack.ip with host := wrapped, reasm := { s.stack.ip.reasm with memory } }, turn }
      last.icmp.count.val
      ({ s.stack.ip with host := last, reasm := { s.stack.ip.reasm with memory } }, after) (ip, set'))
    (marks : SocketsMarked set' → heard) (link : links s.stack.link []) (since : PublicIpTimed m T s.stack.ip []) (takes : m.Apart)
    (control : Control) :
    ∃ ipLog, PublicIpGave m T (unit.requested, body.val) packet.val ipLog ∧
      IpLayerTop.routing ip.host = IpLayerTop.routing wrapped ∧
      (InsideSettled s.stack → IpLayerTop.HeadReady (ipMem p.ip) (callTime T) ip.host) ∧
      ∃ holder more, PublicJoinedOver links (m.gave (unit.requested, body.val) ipLog tcpLog tcp udp accepted ends) mid.tcp.host T
        (PublicAtMost p T) heard (joinedView { s with stack := { s.stack with ip, turn } } set' { control with holder }) more ∧
      PublicHeard mid set' more ∧
      (T.val < s.stack.ip.reasm.earliest.val → InsideSettled { s.stack with ip, turn }) ∧ OwesOf (OwesStill s.stack) ip ∧
      (unit.requested.protocol ≠ fictionet_layer_tcp.PROTOCOL →
        ∃ own, own.tcp = mid.tcp ∧ HearsErrors (socketUpper p.tcp p.udp) T own set') := by
  obtain ⟨ipLog, sent, inside⟩ := publicInside_gave (heard := heard) (turn := turn) linked within ready header home not4 not6 bare
    payload sum same stood wraps written gave link since now control
  obtain ⟨away, medium, apart⟩ := turns_back_apart home
  obtain ⟨_, ⟨⟨⟨_, _, _, _, _, _, atSt⟩, -⟩, -⟩, -⟩ := id since
  rw [atSt.loopback_eq] at apart
  have medium : Stack.is_ip_medium p.link.mem p.ip.mem { s.stack with
      ip := { s.stack.ip with host := wrapped, reasm := { s.stack.ip.reasm with memory } }, turn } = ok away := by
    rw [StackEffect.is_ip_medium_eq] at medium ⊢; exact medium
  obtain ⟨routed, here, kept, holder, more, joined, hears, settled, owed, beside⟩ := PublicInside.settles (links := links)
    (m := m.gave (unit.requested, body.val) ipLog tcpLog tcp udp accepted ends) udpLaws
    related (s := { s with stack := { s.stack with
      ip := { s.stack.ip with host := wrapped, reasm := { s.stack.ip.reasm with memory } }, turn } })
    inside now within delivered medium apart takes rest marks
  obtain ⟨-, owes, -, paths, -⟩ := IpLayerTop.host_wrap_keeps (IpLayerTop.wrap_of_inside wraps)
  obtain ⟨_, _, ⟨_, ⟨_, _, -, ⟨⟨_, ⟨⟨⟨_, _, _, _, _, _, next⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -, -⟩ := id joined
  exact ⟨ipLog, sent, routed, head_after ready within here (next.ring.trans atSt.ring.symm) owed
    (kept.imp (fun few => by rw [atSt.ring, ← owes]; exact few) (·.trans paths)),
    holder, more, joined, hears, settled, owed, beside⟩

/-- The octets that a transport writes for a packet inside the host are as many as it asked for. -/
theorem inside_out_length {len total : Usize} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {head : Usize}
    {out body room : Slice U8}
    (stood : BodyWritten ⟨head, total, rq⟩ out body room) (same : body.length = out.length) (sum : head + len = ok total) :
    out.length = len.val := by
  obtain ⟨reach, -, -⟩ := stood.stands same
  have added := UScalar.add_equiv head len
  rw [sum] at added
  have := added.2.1
  dsimp only at reach
  omega

/-- TCP wrote a unit, and UDP passed nothing. What a SYN passed in the queue of replies had been put off. -/
theorem publicTcp_gave {set mid : p.Sockets} {hd u} (tcp : PublicTcpReached p set.tcp m)
    (synced : set.tcp.host.device_mtu = m.base.mtu)
    (udpSince : ∃ owing q tagged, PublicUdpAt m set.udp.udp [] m.udp [] m.accepted [] owing q tagged) (udpSame : mid.udp = set.udp)
    (offered : (tcpTakes PTcp).LayerInst.prepare set.tcp.host T = ok (some hd, u)) {out body : Slice U8}
        (length : out.length = hd.len.val)
    (emitted : (tcpTakes PTcp).LayerInst.emit u T out = ok (mid.tcp.host, body)) :
    ∃ tcpLog, PublicGave m (tcpAtMtu set.tcp.host m.base.mtu) T mid (hd.requested, body.val) tcpLog
        [.down (.unit hd.requested body.val)] [] m.udp [] m.accepted [] ∧
      TcpTop.SynsPass PTcp (tcpAtMtu set.tcp.host m.base.mtu) m.tcpLog tcpLog := by
  unfold PublicTcpReached at tcp
  rw [show tcpAtMtu set.tcp.host m.base.mtu = set.tcp.host by rw [← synced]] at tcp ⊢
  obtain ⟨tcpLog, rel, stamped, syns⟩ := tcp.emits offered length emitted
  exact ⟨tcpLog, ⟨Merge.first [.down (.unit _ _)] .nil (fun _ no => nomatch no), rel, stamped, by simp [NoCallAbove, StackAccept.Answered],
    udpSame ▸ udpSince, .nil⟩, syns⟩

/-- UDP wrote a unit, and TCP passed nothing. -/
theorem publicUdp_gave (udpLaws : PublicUdpLawfulSince p) {state : p.State} (at_ : PublicPollAt p state m) {mid : p.Sockets} {hd u}
    (tcpSince : PublicTcpSince m host T mid.tcp.host [])
    (offered : (udpTakes PUdp).LayerInst.prepare state.sockets.udp.udp T = ok (some hd, u)) {out body : Slice U8}
    (length : out.length = hd.len.val) (emitted : (udpTakes PUdp).LayerInst.emit u T out = ok (mid.udp.udp, body)) :
    ∃ tcpLog udp log accepted id, PublicGave m host T mid (hd.requested, body.val) tcpLog [] [.down (.unit hd.requested body.val)]
        udp log
        accepted
        [(id, .sent body.val)] ∧
      (hd.requested.initializing = true → UdpGoes p state.sockets m.accepted id) := by
  have ⟨_, sent⟩ := (udpLaws m).1.sends trivial ⟨⟨_, _, _, _, at_.udpSince⟩, .nil⟩ offered length emitted
  obtain ⟨⟨tcpLog, rel, stamped⟩, calls⟩ := tcpSince
  obtain ⟨udp, log, accepted, _, owing, q, tagged, on, id, rfl, permitted⟩ :=
    permitted_kept at_ offered length emitted
  exact ⟨tcpLog, udp, log, accepted, id,
      ⟨Merge.second [.down (.unit _ _)] .nil (fun _ no => nomatch no), rel, stamped, calls, ⟨_, _, _, on⟩, sent.2⟩,
      permitted⟩

#print axioms publicJoined_gave
#print axioms publicTcp_gave
#print axioms publicUdp_gave

end StackGlue.Poll
