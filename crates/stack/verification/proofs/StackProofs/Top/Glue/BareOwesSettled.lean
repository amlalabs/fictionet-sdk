import StackProofs.Top.Glue.OwesStay
import StackProofs.Top.Glue.PollEgressBareLower
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollIpNoWaitKept
import StackProofs.Top.Glue.PollNetTraceLinkStage
import StackProofs.Top.Glue.PollPublicPollJoinInsideSendIp
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollReturnsInsideSearch
import StackProofs.Top.Glue.NoneDueKept
import StackProofs.Top.Glue.SixKept

/-! # What the host takes in from itself leaves the messages that go to its neighbours

`BareOwes.settles`: on bare IP the messages owed at the start of a phase stay owed, first and in their order, when each of them goes
to an address on a network of the host that the host does not hold. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerHost IpLayerMoves IpLayerQueue IpLayerTop IpLayerV4 IpLayerWire FictionetSpec.Ip FictionetSpec.Ip.Host.Whole LinkLayerForm
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {p : PublicProfile} {s settled : p.State} {m : PublicModel p} {rest : List StackBoundary.Frame}

/-- A state that public calls reach on bare IP owes the messages `rest` when IP does. -/
theorem BareOwes.of_reached (reached : PublicPollAt p s m) (bare : s.ifaceState.stack.link.medium = .Ip)
    (silent : s.ifaceState.stack.link.owed_up_len = 0#usize) (gathers : GathersSix s.ifaceState.stack.ip)
    (waits : NoWait s.ifaceState.stack.ip) (quiet : NoneDue s.ifaceState.stack.ip)
    (owes : OwesThenSix s.ifaceState.stack.ip rest)
    (icmp : ∀ f ∈ rest, byteAt f.bytes 0 / 16 = 4 ∧ byteAt f.bytes 9 = 1 ∧ f.nextHop.length = 4) :
    BareOwes rest s.ifaceState.stack := by
  obtain ⟨c, _, _, _, _, _, ip⟩ := reached.ipRel.1
  have inv := ip.inv
  have link := PublicLowerReached.bare_link reached.lower bare
  have mtu : c.mtu.val = s.ifaceState.stack.link.device_mtu.val := by
    rw [ip.mtu_eq_base, m.base.ipMtu]; exact (m.base.device_mtus reached.lower.lower).2.symm
  obtain ⟨_, owed, _, rfl, _⟩ := id owes
  refine ⟨link.quiet, silent, ⟨quiet, owes, gathers, waits, inv.nowBelowMax⟩, fun f here => ?_⟩
  obtain ⟨version, protocol, hop⟩ := icmp f here
  exact ⟨version, protocol, hop, mtu ▸ (inv.owedWire f (owed.unique inv.owed ▸ List.mem_append_left _ here)).1⟩

/-- `f` goes to an address on a network of the host that the host does not hold. -/
def ToNeighbour (host : StackDifftest.StackHost p.ip) (f : StackBoundary.Frame) : Prop :=
  ∃ d : U32, (frameKey f).destination = natBytes 4 d.val ∧ ¬ IsLocal4 (ipAdmissionView host).addresses4 d ∧
    onNet4 (ipAdmissionView host).addresses4 d = true

private theorem leaves_neighbour {im : IpMemory} {c₀ : fictionet_layer_ip.Config} {h : Hosted} {s : stackOn! lm im}
    {st : IpEvolvedState}
    (at_ : RoutedAt (ipMem im) c₀ h s.ip st) {f : StackBoundary.Frame} {d : U32} (to_ : (frameKey f).destination = natBytes 4 d.val)
    (other : ¬ IsLocal4 h.addresses4 d) (near : onNet4 h.addresses4 d = true) : Leaves s f := by
  have is := (addrOf_v4 d).2
  obtain ⟨home, run⟩ := turns_back_returns at_ (.V4 (core.num.U32.to_be_bytes d))
  cases home with
  | false => exact ⟨_, is.trans to_.symm, run⟩
  | true =>
    have self := turns_back_self at_ run
    rw [ipAddrOf_eq, is] at self
    obtain held | ⟨_, -, -, off, -⟩ := at_.self4 self
    · exact absurd held other
    · cases near.symm.trans off

/-- Such a message leaves the host, also when reassemblies have ended. -/
private theorem ToNeighbour.leaves {f : StackBoundary.Frame} (goes : ToNeighbour s.ifaceState.stack.ip.host f)
    (reached : PublicPollAt p s m) {aged : StackDriven.IpState p.ip} (is : Aged s.ifaceState.stack aged) :
    Leaves { s.ifaceState.stack with ip := aged } f := by
  obtain ⟨d, to_, other, near⟩ := goes
  obtain ⟨_, _, _, _, _, _, ip⟩ := reached.ipRel.1
  rw [ip.inv.reading.2.2.1] at other near
  cases is with
  | same => exact leaves_neighbour ip.routedAt to_ other near
  | ended clock ends =>
    obtain ⟨_, _, _, run, expired⟩ := expire_routed (ip.routedAt.set_now clock) s.ifaceState.stack.last_now
      (core.cmp.impls.OrdU64.max_val _ _)
    cases Library.ok_inj (ends.symm.trans run)
    exact leaves_neighbour (s := { s.ifaceState.stack with ip := _ }) expired.at_ to_ other near

/-- When all of `rest` stay, they stay in front. -/
private theorem rest_stays {stays : StackBoundary.Frame → Bool} {more : List StackBoundary.Frame} :
    ∀ {rest : List StackBoundary.Frame}, (∀ f ∈ rest, stays f = true) →
      ∃ left ⊆ more, (rest ++ more).takeWhile laterFragment ++ ((rest ++ more).dropWhile laterFragment).filter stays = rest ++ left
  | [], _ => ⟨_, List.append_subset.mpr ⟨(List.takeWhile_sublist _).subset,
      fun _ here => (List.dropWhile_sublist _).subset (List.mem_of_mem_filter here)⟩, rfl⟩
  | f :: rest, stay => by
    obtain ⟨stays_, stay⟩ := List.forall_mem_cons.mp stay
    by_cases later : laterFragment f = true
    · obtain ⟨left, fewer, same⟩ := rest_stays (more := more) stay
      exact ⟨left, fewer, by simpa [later] using same⟩
    · exact ⟨more.filter stays, fun _ => List.mem_of_mem_filter, by simp [later, stays_, List.filter_eq_self.mpr stay]⟩

/-- **What IP owes the host itself is settled**, and the messages to its neighbours stay owed. -/
theorem BareOwes.settles {isIp : Bool} (owes : BareOwes rest s.ifaceState.stack) (here : PublicLoopState p isIp s)
    (goes : ∀ f ∈ rest, ToNeighbour s.ifaceState.stack.ip.host f) (run : PhaseSettles p.tcp p.udp s settled) :
    BareOwes rest settled.ifaceState.stack := by
  obtain ⟨⟨_, at_, synced, -⟩, -⟩ := here
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, there, -, -, -, -, -, -, aged, is, _, owed, _, was, stays, rfl, leave⟩ :=
    (public_poll_step_laws p).inside run _ at_ synced
  have first : IpOwesFirst rest aged := by
    cases is with
    | same => exact owes.ip
    | ended clock ends =>
      obtain ⟨_, _, _, _, _, _, ip⟩ := at_.ipRel.1
      exact (owes.ip.with_host (set_now_moves_clock clock)).expire owes.four (ip.routedAt.set_now clock) ends
  obtain ⟨_, had, more, rfl, six⟩ := first.owes
  cases was.unique had
  obtain ⟨left, fewer, same⟩ := rest_stays (more := more) fun f here => leave f ((goes f here).leaves at_ is)
  obtain ⟨call⟩ := run
  have settles := StackEffect.Tx.SettlesInside.of_due call
  have link := congrArg (·.link) settles.beside
  exact .of_reached there (link ▸ owes.link.medium) (link ▸ owes.silent)
    (settles.keeps_ip sixKeeper.inside (fun ran six => have ⟨count, four⟩ := expire_slots4 StackDriven.ipMem_laws ran; six.fewer
        count four) owes.ip.gathers)
    (noWaitKeeper.toIpQuietKeeper.settles settles owes.ip.waits)
    (settles.keeps_ip noneDueKeeper.inside (fun ran none_ => none_.same (expire_groups ran)) owes.ip.quiet) ⟨_, owed, left, same, fun f here => six f (fewer here)⟩
    fun f here => have fits := owes.fits f here; ⟨fits.four, fits.icmp, fits.hop⟩

/-- The clocks are set before the transports' turn, and nothing of these messages is dropped. -/
theorem BareOwes.clocks {start : p.State} (owes : BareOwes rest s.ifaceState.stack)
    (reached : IpReached s.ifaceState.stack.ip s.ifaceState.stack.last_now) (small : s.ifaceState.stack.last_now.val < U64.max)
    (clocked : BetweenClocked s start) : BareOwes rest start.ifaceState.stack := by
  cases clocked with
  | mk linked ticks drops =>
    obtain ⟨quiet, mtu, up⟩ := owes.link.advance linked
    obtain ⟨⟨_, _, _, at_⟩, forward⟩ := reached
    exact ⟨quiet, up.trans owes.silent, owes.ip.clocks owes.four at_ (by rwa [callNow_of_lt small] at forward) small ticks drops,
      by rw [mtu]; exact owes.fits⟩

/-- **A step of a transport** leaves the messages owed as they are, once nothing owed is for the host itself. -/
theorem BareOwes.turned {after : p.State} {next : PublicModel p} {turn : layer.Turn} {isIp : Bool} {now : fictionet_core.Time}
    {device : List (PublicDeviceCall p.D)} {unit : Option PublicTransportUnit} (owes : BareOwes rest s.ifaceState.stack)
    (inside : InsideSettled s.ifaceState.stack) (native : PublicTurnNative p turn isIp now device s after m next unit)
    (there : PublicPollAt p after next) (link : after.ifaceState.stack.link = s.ifaceState.stack.link)
    (kept : ∀ {P : StackEffect.StackIp p.ip → Prop}, IpSendKeeper P → IpKept P s.ifaceState.stack.ip after.ifaceState.stack.ip) :
    BareOwes rest after.ifaceState.stack := by
  obtain ⟨_, owed, still⟩ := native.owed
  obtain ⟨_, had, more, rfl, six⟩ := owes.ip.owes
  cases (still inside).unique had
  exact .of_reached there (link ▸ owes.link.medium) (link ▸ owes.silent) (kept sixKeeper owes.ip.gathers)
    (kept noWaitKeeper.toIpSendKeeper owes.ip.waits) (kept noneDueKeeper owes.ip.quiet) ⟨_, owed, more, rfl, six⟩
    fun f here => have fits := owes.fits f here; ⟨fits.four, fits.icmp, fits.hop⟩

#print axioms BareOwes.settles
#print axioms BareOwes.clocks
#print axioms BareOwes.turned

end StackGlue.Poll
