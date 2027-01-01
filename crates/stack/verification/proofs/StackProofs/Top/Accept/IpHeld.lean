import IpLayer.Lemmas.Wire
import IpLayer.Top.Inside.HeaderSource
import IpLayer.Top.Runs.Addresses
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Glue.PollAnyIpSender4Native
import StackProofs.Top.Glue.PollNativeUnifiedIpInForce
import StackProofs.Top.Glue.PollPublicClockContextObservationsInstalled

/-! # The addresses IP holds at a reached state

They are those IP was last configured with. So from a state whose addresses are all of a list, by a
log whose configurations have only addresses of that list, IP comes to a state whose addresses are of
the list too. And a send that IP gives a header, but for one of an initializing host or with `any_ip`
on, is from an address of the list. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop IpLayerSend StackAcceptJoin

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The addresses IP holds or has configured are all in `held`, as (address, prefix), by family. -/
structure HeldIn {im : IpMemory} (ip : StackDriven.IpState im) (held : Bool → List (Nat × Nat)) : Prop where
  fours : ∀ c ∈ liveAddrs4 ip, (c.address.val, c.«prefix».val) ∈ held false
  sixes : ∀ c ∈ ip.host.six.addresses.val.take ip.host.six.len.val, (c.address.val, c.«prefix».val) ∈ held true

/-- The addresses of IP's rules, `addrs4` and those configured in `six`, are all in `held`. -/
abbrev RulesHeldIn (held : Bool → List (Nat × Nat)) (addrs4 : List fictionet_layer_ip.Cidr4)
    (six : FictionetSpec.Ip.Host.Whole.Six) : Prop :=
  AddressesAre (fun c => (c.address.val, c.«prefix».val) ∈ held false)
    (fun c => ∃ e : fictionet_layer_ip.Cidr6, cidr6Of e = c ∧ (e.address.val, e.«prefix».val) ∈ held true) addrs4 six

private theorem of_cidr6 {held : List (Nat × Nat)} {c : fictionet_layer_ip.Cidr6}
    (here : ∃ e : fictionet_layer_ip.Cidr6, cidr6Of e = cidr6Of c ∧ (e.address.val, e.«prefix».val) ∈ held) :
    (c.address.val, c.«prefix».val) ∈ held := by
  obtain ⟨e, same, here⟩ := here
  have address := IpLayerWire.natBytes16_inj _ _ (by scalar_tac) (by scalar_tac) (congrArg Prod.fst same)
  have bits : e.«prefix».val = c.«prefix».val := congrArg Prod.snd same
  rwa [address, bits] at here

/-- The rules have the addresses of the native state. -/
theorem heldIn_rules {im : IpMemory} {ip : StackDriven.IpState im} {held : Bool → List (Nat × Nat)}
    {addrs4 : List fictionet_layer_ip.Cidr4} {six : FictionetSpec.Ip.Host.Whole.Six} (fours : addrs4 = liveAddrs4 ip)
    (cidrs : six.configured.map (·.cidr) = (ip.host.six.addresses.val.take ip.host.six.len.val).map cidr6Of) :
    HeldIn ip held ↔ RulesHeldIn held addrs4 six := by
  subst fours
  refine ⟨fun at_ => ⟨at_.fours, fun c here => ?_⟩,
    fun at_ => ⟨at_.fours, fun c here => of_cidr6 (at_.sixes (cidr6Of c) ?_)⟩⟩
  · rw [cidrs] at here
    obtain ⟨e, here, same⟩ := List.mem_map.mp here
    exact ⟨e, same, at_.sixes e here⟩
  · rw [cidrs]
    exact List.mem_map_of_mem here

/-- What a configuration logs is what it left IP with. -/
theorem HeldIn.commit {im : IpMemory} {before out : stackOn! lm im} {held : Bool → List (Nat × Nat)}
    (at_ : HeldIn out.ip held) : RulesHeldIn held (commitOf before out).addrs4 (commitOf before out).six :=
  (heldIn_rules rfl (configuredOf_cidrs _)).1 at_

/-- IP has only addresses of the addressing it was configured with. -/
theorem HeldIn.installed {before after : ifaceOn! p.link p.ip} {a : iface.Addressing}
    (installed : PublicAddressingInstalled before after a) : HeldIn after.stack.ip (heldBy a) where
  fours c here := by
    rw [installed.installed4] at here
    exact List.mem_map_of_mem (List.mem_of_mem_take here)
  sixes c here := by
    rw [installed.installed6] at here
    exact List.mem_map_of_mem here

/-- IP's rules at a reached state, with the addresses and the settings of the native one. -/
theorem reached_rules {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    ∃ st, IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix m.ipLog st ∧
      IpInForce state.ifaceState.stack.ip st := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached_ip reached
  exact ⟨st, at_.runsInit, (reached_ip reached).in_force at_.runsInit⟩

/-- **The addresses after more of IP's log**: they stay in `held` if those of each configuration are. -/
theorem HeldIn.carried {state later : p.State} {m next : PublicModel p} (reached : PublicReached p state m)
    (there : PublicReached p later next) (base : next.base = m.base) {more : List IpNativeRoutedEv}
    (log : next.ipLog = m.ipLog ++ more) {held : Bool → List (Nat × Nat)}
    (at_ : HeldIn state.ifaceState.stack.ip held)
    (commits : ∀ change, .evolved (.commit change) ∈ more → RulesHeldIn held change.addrs4 change.six) :
    HeldIn later.ifaceState.stack.ip held := by
  obtain ⟨st, runs, now⟩ := reached_rules reached
  obtain ⟨st', runs', later⟩ := reached_rules there
  rw [base, log] at runs'
  exact (heldIn_rules later.addresses4 later.addresses6).2
    (ipNativeRoutedRuns_addressesAre runs ((heldIn_rules now.addresses4 now.addresses6).1 at_) commits runs')

/-- `any_ip` stays as it is if no setting is on the log. -/
theorem any_ip_carried {state later : p.State} {m next : PublicModel p} (reached : PublicReached p state m)
    (there : PublicReached p later next) (base : next.base = m.base) {more : List IpNativeRoutedEv}
    (log : next.ipLog = m.ipLog ++ more) (settings : ∀ e ∈ more, ∀ ev, e ≠ .evolved (.setting ev)) :
    later.ifaceState.stack.ip.host.config.any_ip = state.ifaceState.stack.ip.host.config.any_ip := by
  obtain ⟨st, runs, now⟩ := reached_rules reached
  obtain ⟨st', runs', later⟩ := reached_rules there
  rw [base, log] at runs'
  rw [← now.anyIp, ← later.anyIp, (ipNativeRoutedRuns_settings runs).1,
    (ipNativeRoutedRuns_settings runs').1, List.foldl_append]
  generalize List.foldl IpNativeRoutedEv.anyIpAfter _ m.ipLog = on
  clear log runs' later
  induction more with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldl_cons, show IpNativeRoutedEv.anyIpAfter on e = on from ?_]
    · exact ih fun x here => settings x (List.mem_cons_of_mem _ here)
    · cases e with
      | evolved ev => cases ev <;> first | rfl | exact (settings _ (.head _) _ rfl).elim
      | _ => rfl

/-- When the stack is made, IP has no address. -/
theorem HeldIn.start {initial : p.State} {start : PublicNetStart p initial} {m : PublicModel p}
    (made : p.InitialModel start m) (reached : PublicReached p initial m) (held : Bool → List (Nat × Nat)) :
    HeldIn initial.ifaceState.stack.ip held := by
  obtain ⟨st, runs, now⟩ := reached_rules reached
  rw [made.ipLog] at runs
  generalize none_ : ([] : List IpNativeRoutedEv) = log at runs
  cases runs with
  | nil init =>
    obtain ⟨_, addrs4, -, -, -, -, -, ⟨six, -⟩, -⟩ := init
    refine (heldIn_rules now.addresses4 now.addresses6).2 ⟨?_, ?_⟩
    · rw [addrs4]; exact fun c (here : c ∈ []) => nomatch here
    · rw [six]; exact fun c (here : c ∈ []) => nomatch here
  | _ => simp at none_

/-- **The source of a datagram IP gives a header**, for the link or inside the host, at a reached state. -/
theorem HeldIn.source {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    {held : Bool → List (Nat × Nat)} (at_ : HeldIn state.ifaceState.stack.ip held)
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {head : layer.Header (fictionet_interface_packets.Frame U32)}
    (header : (∃ next, (StackDriven.Prepare.ipTakes p.ip).LayerInst.header state.ifaceState.stack.ip send =
      ok (.Now head, next)) ∨
      fictionet_layer_ip.Ip.header_inside (StackEffect.Tx.ipMem p.ip) state.ifaceState.stack.ip send = ok (.Now head))
    (ready : send.initializing = false) :
    state.ifaceState.stack.ip.host.config.any_ip = true ∨ ∃ c ∈ held (isV6 send.source), c.1 = valueOf send.source := by
  obtain ⟨c, e4, e6, _, _, st, inv⟩ := reached_ip reached
  have holds : HoldsAddresses (StackEffect.Tx.ipMem p.ip) state.ifaceState.stack.ip.host e4 e6 :=
    ⟨inv.inv.addr4, inv.inv.addr6,
      fun _ _ _ last => (inv.inv.routeCache.last6_valid _ _ _ last).1⟩
  rcases header.elim (fun ⟨_, header⟩ => header_now_source holds header) (header_inside_source inv.inv.sender_reads.1 holds) with
      yes | on | from_
  · rw [ready] at yes; cases yes
  · exact .inl on
  right
  have now := (reached_ip reached).in_force inv.runsInit
  have rules := (heldIn_rules now.addresses4 now.addresses6).1 at_
  generalize send.source = source at from_ ⊢
  cases source with
  | V4 =>
    obtain ⟨e, here, same⟩ := from_
    exact ⟨_, rules.fours e (by rw [inv.addrs4Eq]; exact here), congrArg (·.val) same⟩
  | V6 =>
    obtain ⟨e, here, same⟩ := from_
    refine ⟨_, of_cidr6 (rules.sixes (cidr6Of e) ?_), congrArg (·.val) same⟩
    have named : cidr6Of e ∈ st.q.six.held := by rw [inv.inv.six.held]; exact List.mem_map_of_mem here
    rw [inv.inv.six.held_assigned] at named
    replace named := List.mem_of_mem_take named
    simp only [FictionetSpec.Ip.Host.Whole.Six.assigned, List.map_append, List.mem_append, List.mem_map,
      List.mem_filter] at named ⊢
    rcases named with ⟨x, ⟨inside, _⟩, is⟩ | ⟨x, ⟨inside, _⟩, is⟩ <;> exact ⟨x, inside, is⟩

#print axioms HeldIn.carried
#print axioms HeldIn.start
#print axioms HeldIn.source

end StackAccept
