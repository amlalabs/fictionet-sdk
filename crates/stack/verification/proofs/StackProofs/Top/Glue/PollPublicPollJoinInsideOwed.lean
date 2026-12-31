import StackProofs.Top.Glue.DeliveredRouting
import StackProofs.Top.Glue.HearsErrors
import StackProofs.Top.Glue.InsideSettled
import StackProofs.Top.Glue.PollPublicPollJoinInsidePacket

/-! # The messages IP owes the host itself are taken in as steps of the joined layers -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open StackHeadlineJoin
open StackEffect.Tx (ipMem Drained InsideCall)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

section Kept

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- No call inside the host clears a mark of the sockets. -/
theorem inside_call_marks {now : U64} {a b : StackDriven.IpState im × sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (call : InsideCall (socketUpper tcp udp) now a b) (mark : SocketsMarked a.2) : SocketsMarked b.2 := by
  cases call with
  | host => exact mark
  | passes run => exact (socket_arrive_marks run).1.marked mark
  | unblocks run => exact (unblocked_kept run).marked mark
  | tells run => exact (too_big_taken_kept run).marked mark

/-- A call inside the host at the time of IP's clock leaves the clock there. -/
theorem inside_call_clock {V : Type} {above : Upper V} {now : U64} {a b : StackDriven.IpState im × V}
    (call : InsideCall above now a b) (here : a.1.host.now = now) : b.1.host.now = now := by
  cases call with
  | host call =>
    have moved := call.kept
    have low := moved.clock
    have high := moved.late
    rw [here] at low high
    exact UScalar.eq_of_val_eq (by dsimp only; omega)
  | _ => exact here

end Kept

variable {p : PublicProfile} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {heard : Prop}
  {links : p.link.State → List PollLinkEv → Prop} {errsOnly : Prop} {older : List StackBoundary.Frame → Prop} {frames : Option Nat}

/-- IP takes in the first message that it owes the host itself: what it did up to its answer is on its record, it takes the ICMP
error back that it may have handed up, and it owes one message less. -/
theorem publicIp_owed_crosses (within : callNow T = T) {s : stackOn! p.link p.ip} (here : s.ip.host.now = T) {place : Usize}
    (first : tx.Stack.first_owed_inside p.link.mem p.ip.mem s = ok place) (owed : place ≠ s.ip.host.icmp.len)
    {bytes out packet : Slice U8} {memory}
    (read : fictionet_layer_ip.icmp.Icmp.bytes_at (ipMem p.ip) s.ip.host.icmp place = ok bytes) (length : out.length = bytes.length)
    (written : StackEffect.Tx.WroteScratch s.ip memory) {left taken a}
    (leaves : fictionet_layer_ip.Host.emit_icmp_at (ipMem p.ip) s.ip.host T place out = ok (left, packet))
    (arrives : fictionet_layer_ip.Host.arrive_local (ipMem p.ip) left T packet = ok (a, taken)) {h₀ : List PollIpEv}
    (since : PublicIpInside m T errsOnly older s.ip h₀) :
    let after := { s.ip with host := taken, reasm := { s.ip.reasm with memory } }
    IpLayerTop.BringsError a ∧ IpLayerTop.routing taken = IpLayerTop.routing s.ip.host ∧ (errsOnly → a ≠ .Done) ∧
      (∀ {n h}, PublicIpLeft m T errsOnly older frames (n + 1) s.ip h → PublicIpLeft m T errsOnly older frames n after
          (h ++ answer a)) ∧
      ∀ {x why}, a = .Up x → RfcFormIpReading.ipBackUp why x →
        fictionet_layer_ip.Host.refused_local (ipMem p.ip) taken T why = ok taken ∧
          ∀ {n h}, PublicIpLeft m T errsOnly older frames (n + 1) s.ip h → PublicIpLeft m T errsOnly older frames n after
              (h ++ [.up (.record x), .above (.refusal why)]) := by
  intro after
  have crosses {h} (since : PublicIpInside m T errsOnly older s.ip h) :=
    publicIp_takes_owed within here first owed read length written leaves arrives since
  obtain ⟨-, time, fewer, less, kind, routed, more⟩ := crosses since
  have fewer_ {n h xs} (was : PublicIpLeft m T errsOnly older frames (n + 1) s.ip h) (none_ : NoUnitAbove xs)
      (now : PublicIpInside m T errsOnly older after (h ++ xs)) :
      PublicIpLeft m T errsOnly older frames n after (h ++ xs) :=
    ⟨now, ⟨(congrArg UScalar.val (time.trans here.symm)).trans_le was.2.1.1, was.2.1.2.append none_⟩,
      by have := was.2.2.1; change taken.icmp.len.val ≤ n; omega,
      fun x is => by have := was.2.2.2 x is; dsimp only [after]; omega⟩
  refine ⟨kind, routed, more,
    fun was => fewer_ was (by cases a <;> simp [answer, NoUnitAbove]) (crosses was.1).1, fun is back => ?_⟩
  cases kind <;> cases is
  obtain ⟨same, kept⟩ := publicIp_error_back (ip := after) within time back
  exact ⟨same, fun was => fewer_ was (by simp [NoUnitAbove]) (by simpa [answer] using kept (crosses was.1).1)⟩

variable (udpLaws : PublicUdpLawfulSince p) (linked : LinkedRecords m.linkEvents m.ipEvents)
  (related : ∀ {link h}, links link h → ∃ s l, m.base.link.Rel₁ s l (m.linkEvents ++ h)) {s : p.Iface} (now : s.stack.last_now = T)
  (within : callNow T = T)
include udpLaws linked related now within

/-- **A message that IP owes the host itself is taken in.** -/
theorem publicJoined_takes {n : Nat} {ip : StackDriven.IpState p.ip} {before after : p.Sockets} {place : Usize}
    {bytes out packet : Slice U8}
    {memory left last} (here : ip.host.now = T)
    (first : tx.Stack.first_owed_inside p.link.mem p.ip.mem { s.stack with ip } = ok place)
    (owed : place ≠ ip.host.icmp.len) (read : fictionet_layer_ip.icmp.Icmp.bytes_at (ipMem p.ip) ip.host.icmp place = ok bytes)
    (length : out.length = bytes.length)
    (leaves : fictionet_layer_ip.Host.emit_icmp_at (ipMem p.ip) ip.host T place out = ok (left, packet))
    (written : StackEffect.Tx.WroteScratch ip memory)
    (delivered : tx.deliver_local_packet (socketUpper p.tcp p.udp) p.ip.mem left before T packet = ok (last, after))
    (marks : SocketsMarked after → heard) {control : Control} {H}
    (at_ : PublicJoinedAs links (PublicIpLeft m T errsOnly older frames (n + 1)) m host T heard
      (joinedView { s with stack := { s.stack with ip } } before control) H) :
    last.now = T ∧ IpLayerTop.routing last = IpLayerTop.routing ip.host ∧ ∃ holder more, PublicJoinedAs links
        (PublicIpLeft m T errsOnly older frames n) m host T heard
        (joinedView { s with stack := { s.stack with ip := { ip with host := last, reasm := { ip.reasm with memory } } } } after
          { control with holder }) (H ++ more) ∧
      PublicHeard m.base.mtu.val before after more ∧ HearsErrors (socketUpper p.tcp p.udp) T errsOnly before after := by
  obtain ⟨⟨a, taken⟩, arrives, -⟩ := Library.bind_ok_inv delivered
  obtain ⟨_, _, ⟨_, ⟨_, _, -, ⟨since, -⟩, -⟩, -⟩, -, -⟩ := id at_
  obtain ⟨brings, routed, more_, went, back⟩ :=
    publicIp_owed_crosses (s := { s.stack with ip }) within here first owed read length written leaves arrives since
  have left_ := (IpLayerTop.emit_icmp_at_rests leaves).routing.resolve_right id
  refine ⟨(StackEffect.Tx.deliver_local_packet_run (ip := { ip with host := left, reasm := { ip.reasm with memory } })
      delivered).keeps
    (fun at_ => at_.1.host.now = T) (fun call kept => inside_call_clock call kept)
    (inside_call_clock (.host (above := socketUpper p.tcp p.udp) (ip := ip) (upper := before) (memory := memory) (.leaves leaves))
      here), (delivered_routing delivered fun ran => ?_).trans left_, ?_⟩
  · cases Library.ok_inj (arrives.symm.trans ran)
    exact routed.trans left_.symm
  have settled : a ≠ .Held ∧ ∀ why, a ≠ .Refused why := by rcases brings with - | - <;> exact ⟨nofun, nofun⟩
  obtain ⟨holder, more, joined, heard₁⟩ := publicJoined_packet udpLaws
    (publicOuter_lessons (ips := PublicIpLeft m T errsOnly older frames n) udpLaws publicIp_left_told).toHeldLessons.toLessons
    (publicNet_hands publicIp_left_reads linked related) (s := { s with stack := { s.stack with ip } })
    (ip := { ip with host := left, reasm := { ip.reasm with memory } }) now at_ arrives delivered marks settled went
    fun is holds ran since => by
      obtain ⟨same, kept⟩ := back is holds
      cases Library.ok_inj (same.symm.trans ran)
      exact kept since
  exact ⟨holder, more, joined, heard₁, BringsError.heard brings more_ arrives delivered⟩

/-- **The messages IP owes the host itself are taken in, one after another**, and none is left. With each the frames owed get fewer.
The device does not bring every packet back (`apart`). -/
theorem publicJoined_drained {away : Bool} (medium : Stack.is_ip_medium p.link.mem p.ip.mem s.stack = ok away)
    (apart : (m.base.ipCfg.loopback && away) = false) (takes : m.Apart) {n left : Nat} {a b : StackDriven.IpState p.ip × p.Sockets}
    (drained : Drained (socketUpper p.tcp p.udp) s.stack n a b) (enough : left ≤ n)
    (here : a.1.host.now = T) (marks : SocketsMarked b.2 → heard) {control : Control} {H}
    (at_ : PublicJoinedAs links (PublicIpLeft m T errsOnly older frames left) m host T heard
      (joinedView { s with stack := { s.stack with ip := a.1 } } a.2 control) H) :
    IpLayerTop.routing b.1.host = IpLayerTop.routing a.1.host ∧
      (b = a ∨ b.1.host.icmp.len.val < left ∧ ∀ x ∈ frames, IpLayerQueue.framesOwed (ipMem p.ip) b.1.host.icmp < x + left) ∧
      ∃ holder more, PublicJoinedOver links m host T (PublicAtMost p T) heard
        (joinedView { s with stack := { s.stack with ip := b.1 } } b.2 { control with holder }) (H ++ more) ∧
      PublicHeard m.base.mtu.val a.2 b.2 more ∧ HearsErrors (socketUpper p.tcp p.udp) T errsOnly a.2 b.2 ∧
      (T.val < a.1.reasm.earliest.val → InsideSettled { s.stack with ip := b.1 }) ∧ OwesOf older b.1 := by
  have medium_ ip : Stack.is_ip_medium p.link.mem p.ip.mem { s.stack with ip } = ok away := by
    rw [StackEffect.is_ip_medium_eq] at medium ⊢; exact medium
  have ends {n ip} {set : p.Sockets} {control : Control} {H} (here : ip.host.now = T)
      (none_ : ip.host.icmp.len.val ≤ n → ip.host.icmp.len.val = 0 ∨
        tx.Stack.first_owed_inside p.link.mem p.ip.mem { s.stack with ip } = ok ip.host.icmp.len)
      (at_ : PublicJoinedAs links (PublicIpLeft m T errsOnly older frames n) m host T heard
        (joinedView { s with stack := { s.stack with ip } } set control) H) :
      ∃ holder more, PublicJoinedOver links m host T (PublicAtMost p T) heard
          (joinedView { s with stack := { s.stack with ip } } set { control with holder }) (H ++ more) ∧
        PublicHeard m.base.mtu.val set set more ∧ HearsErrors (socketUpper p.tcp p.udp) T errsOnly set set ∧
        (T.val < ip.reasm.earliest.val → InsideSettled { s.stack with ip }) ∧ OwesOf older ip := by
    have settled {h} (left : PublicIpLeft m T errsOnly older frames n ip h) :=
      publicIp_settled (s := { s.stack with ip }) left.1 here (medium_ ip) apart takes (none_ left.2.2.1)
    obtain ⟨_, _, ⟨_, ⟨_, _, -, left, -⟩, -⟩, -, -⟩ := id at_
    refine ⟨control.holder, [], ?_, .none (.refl _), .same, fun later => ?_, (settled left).2⟩
    · rw [List.append_nil]
      exact publicJoined_ip (s := { s with stack := { s.stack with ip } }) at_ fun left => ⟨(settled left).1, left.2.1⟩
    · obtain ⟨_, ⟨⟨rel, -⟩, -⟩, -⟩ := (settled left).1
      rw [← now] at here later
      exact (none_ left.2.2.1).elim (.of_empty (a := { s.stack with ip }) rel (by rw [here]) later)
        (.of_first (a := { s.stack with ip }) rel here later)
  induction drained generalizing left control H with
  | spent => exact ⟨rfl, .inl rfl, ends here (fun few => .inl (Nat.le_zero.mp (few.trans enough))) at_⟩
  | none first => exact ⟨rfl, .inl rfl, ends here (fun _ => .inr first) at_⟩
  | full first owed read room =>
    obtain ⟨_, _, ⟨_, ⟨_, _, -, ⟨⟨_, ⟨⟨⟨_, _, _, _, _, _, atSt, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -, -⟩ := id at_
    obtain ⟨_, _, found, -⟩ := atSt.owed_finds_place first owed read
    cases Library.ok_inj (room.symm.trans found)
  | takes first owed read length leaves written delivered rest ih =>
    rw [now] at leaves delivered
    obtain ⟨left, rfl⟩ : ∃ more, left = more + 1 := by
      obtain ⟨_, _, ⟨_, ⟨_, _, -, ⟨-, -, few, -⟩, -⟩, -⟩, -, -⟩ := id at_
      exact Nat.exists_eq_succ_of_ne_zero ((first_owed_inside_some (s := { s.stack with ip := _ }) first owed).trans_le few).ne'
    have marked := rest.run.keeps (fun at_ => SocketsMarked at_.2) (fun call mark => inside_call_marks call mark)
    obtain ⟨stands, first_, holder, more, joined, heard₁, hears⟩ :=
      publicJoined_takes udpLaws linked related now within here first owed read length leaves written delivered (marks ∘ marked) at_
    obtain ⟨_, _, ⟨_, ⟨_, _, -, ⟨-, -, few, bound⟩, -⟩, -⟩, -, -⟩ := id joined
    obtain ⟨routed, fewer, holder', more', joined, heard₂, then_, settled⟩ := ih (Nat.le_of_succ_le_succ enough) stands marks joined
    exact ⟨routed.trans first_, .inr (by
        rcases fewer with rfl | ⟨less, fewer⟩
        · exact ⟨Nat.lt_succ_of_le few, fun x is => Nat.lt_succ_of_le (bound x is)⟩
        · exact ⟨Nat.lt_succ_of_lt less, fun x is => Nat.lt_succ_of_lt (fewer x is)⟩),
      holder', more ++ more', by rwa [← List.append_assoc], heard₁.append heard₂ marked, hears.trans then_, settled⟩

#print axioms publicJoined_takes
#print axioms publicJoined_drained

end StackGlue.Poll
