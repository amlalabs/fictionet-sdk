import IpLayer.Top.Admission.Words4
import IpLayer.Top.FrontWritten
import IpLayer.Top.Runs.OwnProtocol
import StackProofs.Top.Accept.StationsOwnFrame
import StackProofs.Top.Control.OwnHops
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepare
import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead

/-! # The message that IP writes next

An IPv4 message at the front of IP's ring is ICMP or IGMP, its hop is no broadcast address but its own destination, and when it is a
later fragment it stands behind the last one that left (`Front`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole IpLayerHost IpLayerTop IpLayerWire
open RfcFormIpReading (ipReading)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- The last message of IP's own that its log sent on the link. -/
def lastOwn (log : List IpNativeRoutedEv) : Option StackBoundary.Frame := ((ipOwedOutputs log).map Prod.snd).getLast?

private theorem owedOnLink_outputs (log : List IpNativeRoutedEv) : log.flatMap owedOnLink = (ipOwedOutputs log).map Prod.snd := by
  rw [ipOwedOutputs, List.map_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  cases e with
  | evolved ev => cases ev with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev => cases ev <;> rfl
    | _ => rfl
  | _ => rfl

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s s' : StackDriven.IpState im} {l es : List IpNativeRoutedEv} {h : List IpEv} {st st' : IpEvolvedState}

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
  rw [owedOnLink_outputs, ipOwedOutputs_append, silent, List.append_nil] at rest
  refine { long := four.long, own := atEnd.inv.owed.protocol4 f owed four.version, legal := fun hop is all => ?_, follows :=
      fun later => ?_ }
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
      obtain ⟨datagram, more⟩ := next.four (by rw [key]; rfl)
      exact ⟨e, last, datagram, more, Option.some.inj (by rw [last] at hops; exact hops)⟩

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- **The message that IP writes next in a reached state.** -/
theorem _root_.StackGlue.Poll.PublicReached.front (reached : PublicReached p state m) {plan ready}
    (prepared : tx.Stack.prepare_lower p.link.mem p.ip.mem state.ifaceState.stack = ok (some (.Ip plan), ready)) :
    NextOwed (StackEffect.Tx.ipMem p.ip) ready.ip
      fun f => f.nextHop.length = 4 → Front (liveAddrs4 state.ifaceState.stack.ip) (lastOwn m.ipLog) f := by
  obtain ⟨_, planned, ip, same, -⟩ := native_prepare_lower_owed_plan_with_entry prepared
  obtain ⟨_, _, ran, -⟩ := planned.headers
  rw [ip, same] at ran
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, hostClock⟩ := reached.ipRel
  obtain ⟨_, _, _, _, ran', atEnd, -, accounted, -⟩ := ipNativeUnifiedAt_prepare_spec_quiet (apart := True) _ atSt hostClock
  cases Library.ok_inj (ran'.symm.trans ran)
  rw [atSt.inv.live.1]
  exact IpLayerQueue.Owes.next StackDriven.ipMem_laws (ip := ready.ip) atEnd.inv.owed
    (atSt.front atEnd (accounted.extends (atSt.control.reasons reached.covered)) nofun)

#print axioms PublicReached.front

end StackAccept
