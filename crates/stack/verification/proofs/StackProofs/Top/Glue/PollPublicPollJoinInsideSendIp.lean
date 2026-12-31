import IpLayer.Top.HostWrap
import StackProofs.Effect.Tx.TxIpHeader
import StackProofs.Top.Glue.InsideSettled
import StackProofs.Top.Glue.PollNativeSendInside4
import StackProofs.Top.Glue.PollNativeSendInside6
import StackProofs.Top.Glue.PollPublicPollJoinGave
import StackProofs.Top.Glue.PollPublicPollJoinInsideIp

/-! # A packet that a transport sends to the host itself, as IP's part of a public step

IP writes it and takes it in at once. Both calls return, and so does the one that takes back what a transport hands back; all of it
goes on IP's record since the step began. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip (Host)
open IpLayerTop Machines Machines.Calls
open StackEffect.Tx (ipMem WroteScratch turns_back_loopback)
open StackDriven.Prepare (ipLayer)
open FictionetSpec.Ip.Host (destination4)
open FictionetSpec.Ip.Host.Whole (frameKey laterFragment)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A packet turns back only on a device that does not bring every packet back itself. -/
theorem turns_back_apart {im : IpMemory} {s : stackOn! lm im} {address : addresses.Address}
    (home : tx.Stack.turns_back lm.mem im.mem s address = ok true) :
    ∃ away, Stack.is_ip_medium lm.mem im.mem s = ok away ∧ (s.ip.host.config.loopback && away) = false := by
  refine ⟨_, StackEffect.is_ip_medium_eq s, Bool.eq_false_iff.mpr fun both => ?_⟩
  obtain ⟨loopback, bare⟩ := Bool.and_eq_true_iff.mp both
  have medium : s.link.medium = .Ip := by
    cases is : s.link.medium with
    | Ethernet => rw [is] at bare; cases bare
    | Ip => rfl
  cases Library.ok_inj ((turns_back_loopback loopback medium address).symm.trans home)

/-- A packet turns back when the rules name its destination the host's own. -/
theorem turns_back_self {im : IpMemory} {c₀ : fictionet_layer_ip.Config} {h : Hosted} {s : stackOn! lm im} {st : IpEvolvedState}
    (at_ : RoutedAt (ipMem im) c₀ h s.ip st) {address : addresses.Address} (home : tx.Stack.turns_back lm.mem im.mem s address = ok
        true) :
    st.ToSelf c₀ s.ip.host.now.val (RfcFormIpReading.ipAddrOf address) := by
  obtain ⟨_, taken, means⟩ := at_.takes_itself address
  unfold tx.Stack.turns_back at home
  obtain ⟨_, -, home⟩ := Library.bind_ok_inv home
  obtain ⟨_, -, home⟩ := Library.bind_ok_inv home
  split at home
  · cases Library.ok_inj home
  · rw [ipAddrOf_eq]
    exact means.mp (Library.ok_inj (taken.symm.trans home))

section Away

variable {im : IpMemory} {c₀ c : fictionet_layer_ip.Config} {e4₀ e4 : List fictionet_layer_ip.Cidr4} {e6 r4 r6 g4 g6}
  {six₀ : StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop} {s : stackOn! lm im} {l h st was but}

/-- A message that leaves the host is not for the host itself, on a device that does not bring every packet back. -/
theorem IpNativeUnifiedAt.leaves_away (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s.ip l h st was but)
    (apart : ∃ away, Stack.is_ip_medium lm.mem im.mem s = ok away ∧ (s.ip.host.config.loopback && away) = false)
    (clock : HasRoutes s.ip → s.ip.host.now = s.last_now) {f : StackBoundary.Frame} (leaves : Leaves s f) :
    ¬ st.ToSelf c₀ s.last_now.val (frameKey f).destination := by
  intro self
  obtain ⟨_, medium, apart⟩ := apart
  obtain ⟨to_, is, goes⟩ := leaves
  obtain ⟨_, taken, means⟩ := atSt.routedAt.takes_itself to_
  unfold tx.Stack.turns_back fictionet_layer_ip.Ip.loopback at goes
  simp only [medium, apart, taken, bind_ok, Bool.false_eq_true, ↓reduceIte] at goes
  cases Library.ok_inj goes
  refine absurd (means.mpr ?_) Bool.false_ne_true
  rw [is]
  exact atSt.self_at (fun routes => (congrArg _ (clock routes)).symm) self

/-- When nothing that the host owes is for the host itself, no message that has not begun to leave is. -/
theorem InsideSettled.away (settled : InsideSettled s) (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s.ip l h st
    was but)
    {address : addresses.Address} (home : tx.Stack.turns_back lm.mem im.mem s address = ok true) :
    ∀ f ∈ st.q.owed.dropWhile laterFragment, ¬ st.ToSelf c₀ s.last_now.val (frameKey f).destination := by
  obtain ⟨_, owes, leaves⟩ := settled
  obtain rfl := owes.owes.unique atSt.inv.owed
  exact fun f there => atSt.leaves_away (turns_back_apart home)
    (fun routes => UScalar.eq_of_val_eq (owes.routes (List.ne_nil_of_mem ((List.dropWhile_sublist _).subset there)) routes))
        (leaves f there)

end Away

variable {p : PublicProfile} {m : PublicModel p} {T : U64} {tcpLog : List TcpLayerTopJoin.TcpSettleEv}
    {tcp : List TcpLayerTopJoin.LayerEvSettle} {udp : PublicSourceHistory}
  {accepted : List PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)}

/-- A call inside the host leaves IP with no more messages than it had, or than there are places for replies. -/
private theorem OnRecordAt.few {c e4 e6 r4 r6 l₀ l l' h h' st st' q was but but'} {ip next : StackDriven.IpState p.ip}
    (on : OnRecordAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 l₀ l' st' T next h' q .none but)
    (atSt : IpNativeUnifiedAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 ip l h st was but')
    (took : OwedInside m.base.ipCfg st { st' with q } T.val) :
    next.host.icmp.len.val ≤ max m.base.ring ip.host.icmp.len.val := by
  obtain ⟨_, record, -⟩ := on.on
  have now := record.inv.owed.messages
  rcases took.free with same | few
  · exact le_max_of_le_right (by rw [← now, same, atSt.inv.owed.messages])
  · exact le_max_of_le_left (now.symm.le.trans (few.trans_eq (record.inv.ringFrozen.trans record.ring)))

/-- **IP writes a packet for the host itself and takes it in**, and takes it back when a transport hands it back. All of it is on
the record of the model that has the unit, and the clock is that of the step. When nothing that IP owed was for the host itself and
the packet is UDP's, IP owes the host only errors about UDP datagrams; what it owes that is not for the host itself stays, and
with an error at most the places for replies are taken. -/
theorem publicIp_crosses_inside (within : callNow T = T) {s : stackOn! p.link p.ip} (ready : IpTurnReadyAt T s.ip) {rq hd}
    (header : Host.header_local (ipMem p.ip) s.ip.host rq = ok (.Now hd))
    (home : tx.Stack.turns_back p.link.mem p.ip.mem s rq.destination = ok true) (not4 : rq.protocol.val ≠ 1)
    (not6 : rq.protocol.val ≠ 58)
    {room : Slice U8} (length : room.length = hd.requested.bytes.val) {memory} (written : WroteScratch s.ip memory)
    (since : PublicIpTimed m T s.ip []) (now : s.last_now = T) {errsOnly : Prop}
        (errs : errsOnly → rq.protocol.val = 17 ∧ InsideSettled s) :
    let unit := (rq, room.val.drop hd.len.val)
    ∃ log wrapped packet a taken, Host.wrap (ipMem p.ip) s.ip.host T rq room = ok (wrapped, packet) ∧
      PublicIpGave m T unit packet.val log ∧
      Host.arrive_local (ipMem p.ip) wrapped T packet = ok (a, taken) ∧
      IpLayerTop.routing taken = IpLayerTop.routing wrapped ∧ (∃ d, a = .Up (.Upward (.Transport rq.protocol d))) ∧
      taken.now = T ∧ PublicIpInside (m.gave unit log tcpLog tcp udp accepted ends) T errsOnly (OwesStill s)
        { s.ip with host := taken, reasm := { s.ip.reasm with memory } } (answer a) ∧
      taken.icmp.len.val ≤ max m.base.ring s.ip.host.icmp.len.val ∧
      ∀ {x why}, a = .Up x → RfcFormIpReading.ipBackUp why x →
        ∃ told, Host.refused_local (ipMem p.ip) taken T why = ok told ∧ told.now = T ∧
          PublicIpInside (m.gave unit log tcpLog tcp udp accepted ends) T errsOnly (OwesStill s) { s.ip with host := told, reasm :=
              { s.ip.reasm with memory } }
            [.up (.record x), .above (.refusal why)] ∧
          told.icmp.len.val ≤ max m.base.ring s.ip.host.icmp.len.val := by
  obtain ⟨l, ⟨⟨⟨_, _, _, _, _, st, atSt⟩, quiet⟩, sent⟩, stamped⟩ := since
  rw [List.append_nil] at atSt
  have self := turns_back_self atSt.routedAt home
  have away (settled : InsideSettled s) := now ▸ settled.away atSt home
  replace errs (is : errsOnly) : rq.protocol.val = 17 ∧ OnlyErrors m.base.ipCfg st T.val :=
    (errs is).imp_right fun settled f there self => (away settled f there self).elim
  have stays : OwesStill s (owedAway m.base.ipCfg st T.val) := fun settled => owedAway_all (away settled) ▸ atSt.inv.owed
  replace atSt := atSt.forget (but' := fun b => st.ToSelf m.base.ipCfg T.val (aimOf b)) fun _ no => no.elim
  have time : callTime T = T.val := (callNow_val T).symm.trans (congrArg (·.val) within)
  obtain ⟨_, packet, wrote, -, -, es, _, _, table, went, came, here, record, a, taken, ran, routed, goes, ⟨_, on, keep⟩, back⟩ :
      ∃ host packet, (ipLayer p.ip).wrap s.ip T rq room = ok ({ s.ip with host }, packet) ∧ packet.length = room.length ∧
        packet.val.drop hd.len.val = room.val.drop hd.len.val ∧
          CrossesInside (but := fun b => st.ToSelf m.base.ipCfg T.val (aimOf b)) .. := by
    cases to_ : rq.destination with
    | V4 => exact atSt.crosses_inside4 (quiet.mono (·.mono fun _ => trivial)) nofun within ready to_ header self not4 (fun _ => id) length
    | V6 => exact atSt.crosses_inside6 (quiet.mono (·.mono fun _ => trivial)) nofun within ready to_ header self not6 (fun _ => id) length
  obtain ⟨_, is, wraps⟩ := IpLayerTop.wrap_iff.mp wrote
  cases is
  have clock : m.ipClockRules.clock (m.ipLog ++ l) T = T.val := by
    rw [Rfc.clock, time, ← atSt.now_eq]; exact Nat.max_eq_left (ready.ceiling.trans_eq time)
  have aims {b} := (atSt.same_self record table (t := T.val) (address := aimOf b)).mpr
  have split := List.append_assoc m.ipLog l es
  rw [split] at record on
  have few := on.few atSt keep.2
  refine ⟨l ++ es, _, packet, a, taken, wraps, ⟨went.mono (List.subset_append_right ..), ?_, ?_, ?_⟩, ran, routed, goes, on.1,
    (on.scratch written).starts within here record (fun _ => aims) ⟨fun is => keep.1 (errs is).1 (errs is).2, keep.2.away ▸ stays⟩, few,
    fun is holds => ?_⟩
  · exact EventTailFrom.extract (l₀ := m.ipLog) (split ▸ came.tail)
  · rw [← split, ipOffTurn_append, sent, came.silent, List.append_nil]
  · rw [← split]
    exact (PublicIpAt.of_clock stamped quiet.extract (clock.trans time.symm)).grow (by rw [time]; exact came.timed)
      (ipOwnClock_onTime.1 (by rw [time]; exact came.onTime))
  · obtain ⟨told, _, refused, on, keep⟩ := back is holds
    rw [split] at on
    have few := on.few atSt keep.2
    exact ⟨told, refused, on.1, (on.scratch written).starts within here record (fun _ => aims)
        ⟨fun is => keep.1 (errs is).1 (errs is).2, keep.2.away ▸ stays⟩, few⟩

#print axioms publicIp_crosses_inside

end StackGlue.Poll
