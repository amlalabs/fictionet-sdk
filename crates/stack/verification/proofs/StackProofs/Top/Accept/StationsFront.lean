import IpLayer.Top.Admission.Words4
import IpLayer.Top.FrontWritten
import IpLayer.Top.Runs.NotTcp
import IpLayer.Top.Runs.OwnProtocol
import StackProofs.Top.Accept.StationsOwnFrame
import StackProofs.Top.Control.OwnHops
import StackProofs.Top.Glue.NextOwedAt
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepare
import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead

/-! # The message that IP writes next

The hop of an IPv4 message at the front of IP's ring or of a report still due is no broadcast address but its own destination, and
when the message is a later fragment it is of ICMP and stands behind the last one that left (`Front`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole IpLayerHost IpLayerTop IpLayerWire
open RfcFormIpReading (ipReading)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- The last ICMP message for an IPv4 station among the messages `sent`. -/
def lastIcmp4 (sent : List (Nat × StackBoundary.Frame)) : Option StackBoundary.Frame :=
  ((sent.map Prod.snd).filter ownIcmp4).getLast?

theorem lastIcmp4_concat (sent : List (Nat × StackBoundary.Frame)) (t : Nat) (f : StackBoundary.Frame) :
    lastIcmp4 (sent ++ [(t, f)]) = if ownIcmp4 f then some f else lastIcmp4 sent := by
  unfold lastIcmp4
  split <;> simp [List.filter_append, *]

/-- The last ICMP message that IP's log sent for itself to an IPv4 station on the link. -/
def lastOwn (log : List IpNativeRoutedEv) : Option StackBoundary.Frame := lastIcmp4 (ipOwedOutputs log)

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s s' : StackDriven.IpState im} {l es : List IpNativeRoutedEv} {h : List IpEv} {st st' : IpEvolvedState}

/-- A report of a group is no ICMP message for an IPv4 station. -/
private theorem report_not_icmp4 (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    ownIcmp4 (call.frameFrom addrs4 addrs6) = false := by
  obtain four | ⟨-, sixteen⟩ := frameFrom_own call addrs4 addrs6
  · simp [ownIcmp4, (MulticastCall.frameFrom_igmp four.version).1]
  · have := sixteen.octets
    simp_all [ownIcmp4, Whole.key6, addressOctets]

/-- What the log sent on the link is what its queue sent, and reports of groups. -/
private theorem _root_.StackGlue.Poll.AccountedLog.lastOwn {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv}
    (run : AccountedLog c₀ start log st) : lastOwn log = ((log.flatMap owedOnLink).filter ownIcmp4).getLast? := by
  refine congrArg List.getLast? ?_
  induction run with
  | nil => rfl
  | @next _ _ _ e _ step _ before =>
    rw [ipOwedOutputs_append, List.map_append, List.filter_append, before, List.flatMap_append, List.filter_append]
    refine congrArg _ ?_
    cases e with
    | evolved ev => cases ev with
      | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev => cases ev <;> rfl
      | groupOut =>
        obtain ⟨_, ⟨_, _, _, rfl⟩, -⟩ := step.1
        simp [ipOwedOutputs, ipOwedOutputsOf, owedOnLink, owedSent, report_not_icmp4]
      | _ => rfl
    | _ => rfl

/-- A report of a group is a right `Front` whatever was sent before: it goes to its own destination, in one piece. -/
theorem Front.of_report {call : MulticastCall} (reportable : call.Reportable) {addrs4 : List Cidr4} {addrs6 : List Cidr6}
    {last : Option StackBoundary.Frame} (four : Owed4 (call.frameFrom addrs4 addrs6)) :
    Front e4 last (call.frameFrom addrs4 addrs6) where
  long := four.long
  legal hop is _ := natBytes4_inj _ _ (u32_lt _) (by rw [← wireDestination4_val]; exact u32_lt _)
    (is.symm.trans (call.frameFrom_hop4 reportable four.version).2)
  follows later := absurd (MulticastCall.frameFrom_igmp four.version).2 later

/-- After events `es` in which nothing crossed to the link, the first message owed is a right `Front`. -/
theorem _root_.StackGlue.Poll.IpNativeUnifiedAt.front (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (atEnd : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) h st')
    (run : AccountedLog c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ es) st')
    (router : ∀ g, six₀.table.defaultRouter = some g → g.length = 16) :
    ∀ f ∈ st'.q.owed.head?, f.nextHop.length = 4 → Front e4 (lastOwn l) f := by
  intro f first hop
  have owed := List.mem_of_mem_head? first
  have begins : ∀ {st}, ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor st → OwnHops st := (.start · router)
  have four := (run.own_hops begins).owed4 owed hop
  have key := frameKey4 four.version
  have silent : ipOwedOutputs es = [] :=
    (IpLogShows.of_kept (more := []) atSt.kept (by simpa using atEnd.kept)).no_unit rfl
  have none_ : ∀ {st}, ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor st → st.q.owed = [] := fun start => by
    obtain ⟨-, -, -, -, -, -, ⟨-, owed, -⟩, -⟩ := start; exact owed
  have rest := run.rest_follows begins none_
  have own := atEnd.inv.owed.protocol4 f owed four.version
  have last_ := run.lastOwn
  rw [lastOwn, ipOwedOutputs_append, silent, List.append_nil] at last_
  refine { long := four.long, legal := fun hop is all => ?_, follows := fun later => ⟨own, ?_⟩ }
  · have legal := legal_of_broadcast4 (cfg' := hostOf c e4 ⟨[], []⟩ [] []) (by rw [← atEnd.addrs4Eq]; rfl)
        (run.legal_hops none_ f owed)
    rw [key, key4_words four.long, is] at legal
    simp only [LinkBroadcastLegal, linkBroadcastLegal, linkBroadcastHop_hostOf, all, Bool.not_true, Bool.false_or,
        beq_iff_eq] at legal
    rw [← wireDestination4_val]
    exact natBytes4_inj _ _ (u32_lt _) (u32_lt _) legal
  · have is : laterFragment f = true := by simp [laterFragment, key, Whole.key4, later]
    cases queue : st'.q.owed with
    | nil => rw [queue] at first; cases first
    | cons _ _ =>
      rw [queue] at first rest
      cases first
      obtain ⟨e, last, next⟩ := rest.chain.1 is
      have hops := rest.hop f (by rw [List.takeWhile_cons, ite_eq_left is]; exact .head _)
      replace hops : e.nextHop = f.nextHop := Option.some.inj (by rw [last] at hops; exact hops)
      obtain ⟨datagram, more⟩ := next.four (by rw [key]; rfl)
      have icmp : ownIcmp4 e := by
        simp [ownIcmp4, hops, hop, (Key.v4.inj datagram).2.2.1.symm.trans own]
      refine ⟨e, last_.trans ?_, datagram, more, hops⟩
      obtain ⟨_, is⟩ := List.getLast?_eq_some_iff.mp last
      simp [is, List.filter_append, icmp]

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- **The message that IP writes next in a reached state** goes to a station of its own family and is one of neither transport; to
an IPv4 station it is a right `Front`. -/
theorem _root_.StackGlue.Poll.PublicReached.front (reached : PublicReached p state m) {plan ready}
    (prepared : tx.Stack.prepare_lower p.link.mem p.ip.mem state.ifaceState.stack = ok (some (.Ip plan), ready)) :
    NextOwed (StackEffect.Tx.ipMem p.ip) ready.ip
      fun f => OwnHop f ∧ OfNeither f.bytes ∧
        (f.nextHop.length = 4 → Front (liveAddrs4 state.ifaceState.stack.ip) (lastOwn m.ipLog) f) := by
  obtain ⟨_, planned, ip, same, -⟩ := native_prepare_lower_owed_plan_with_entry prepared
  obtain ⟨_, _, ran, -⟩ := planned.headers
  rw [ip, same] at ran
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, hostClock⟩ := reached.ipRel
  obtain ⟨_, _, _, _, ran', atEnd, -, accounted, -⟩ := ipNativeUnifiedAt_prepare_spec_quiet (apart := True) _ atSt hostClock
  cases Library.ok_inj (ran'.symm.trans ran)
  rw [atSt.inv.live.1]
  have run := accounted.extends (atSt.control.reasons reached.covered)
  exact atEnd.next_owed (fun f first => ⟨(run.own_hops (.start · nofun)).owed f (List.mem_of_mem_head? first),
      ipNativeRoutedRuns_ofNeither atEnd.runsInit f (List.mem_of_mem_head? first), atSt.front atEnd run nofun f first⟩)
    fun call _ reportable _ => ⟨frameFrom_own call .., call.frameFrom_ofNeither .., fun hop =>
      .of_report reportable ((frameFrom_own call ..).owed4 hop)⟩

#print axioms PublicReached.front

end StackAccept
