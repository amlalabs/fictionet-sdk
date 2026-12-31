import IpLayer.Lemmas.V6.Send.Owing6
import IpLayer.Top.Join.HostParts
import IpLayer.Top.Routed.Answers6
import IpLayer.Top.Routed.Event6
import IpLayer.Top.Routed.Frame

/-! # The host after an ICMPv6 error message, or none

The call writes the messages owed and the limits on errors (`wrote`), and the host agrees with the rules after it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerTop IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}
  {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owe : Option StackBoundary.Frame}

/-- The state after the call agrees with the rules. -/
theorem Owing6.at_ (owing : Owing6 mem h.config h.addresses6 h.routes6 { s with host } st.q now host' owe)
    (wrote : host' = withOwed host (hostOwed host')) (at_ : RoutedAt mem c₀ h { s with host } st)
    (clock : host.now = now) :
    RoutedAt mem c₀ h { s with host := host' } { st with q := { st.q.owe st.q.paths owe with
      errors6 := st.q.errors6 ++ (owe.map fun _ => now.val).toList } } := by
  have inv := at_.inv.owing (o := hostOwed host') (by rw [clock]; exact owing.last) owing.owes owing.core.icmp_count
    owing.core.icmp_most owing.size (congrArg _ owing.core.ident4) owing.limit (by show host'.limit4.tokens.val ≤ 10; rw [owing.core.limit4]; exact at_.inv.limit4)
    (by rw [show (hostOwed host').2.2.2.2 = host.ident6 from owing.core.ident6]; exact at_.inv.counts6)
    (fun f inside => by
      obtain ⟨_, fits, _, goes⟩ := owing.sent f (by simpa using inside)
      exact ⟨fits, goes.tos, goes.header⟩)
    ((taken_sent (ends_option owe) (owing.room.imp (fun none_ => by rw [none_]; rfl) id)).trans at_.inv.waits)
  rw [← wrote] at inv
  exact { at_ with inv, entries4 := by rw [hostSameCore_redirOf owing.core]; exact at_.entries4 }

/-- The message goes to a first hop of its own path. -/
theorem Owing6.goes {taken : TakenAddress} (at_ : RoutedAt mem c₀ h s st)
    (owing : Owing6 mem h.config h.addresses6 h.routes6 s st.q now host' owe) : ∀ f ∈ owe.toList,
      OrderedFirstHopWithStatic (hostConfigTaking h.host taken) h.routes4 h.routes6 st.q.paths now.val
        (if byteAt f.bytes 0 / 16 = 6 then key6 f.bytes else key4 f.bytes) f.nextHop := by
  intro f inside
  obtain ⟨_, _, dst, goes⟩ := owing.sent f (by simpa using inside)
  have first := goes.first_hop at_.inv.paths at_.entries6 (selectRoute6_longest _ dst now) h.addresses4 h.routes4 h.groups4
    h.groups6
  rw [ite_eq_left goes.version] at first ⊢
  exact (ordered_first_hop6_taking rfl).mpr first

/-- One event of the rules about the packet `p`, at the time of the call, says what the host owes for it. -/
theorem Owing6.answered (owing : Owing6 mem h.config h.addresses6 h.routes6 { s1 with host } st.q now host' owe)
    (wrote : host' = withOwed host (hostOwed host')) (at_ : RoutedAt mem c₀ h { s1 with host } st)
    (clock : host.now = now) (redirect : redirOf host = redirOf s.host) (idle : (hostIds s.host).Idle (hostIds host))
    {p : List UInt8} {destination : U128} (to_ : destination6 p = natBytes 16 destination.val) {ev : Whole.Ev}
    (quiet : ¬ ev.SetsHost)
    (ordinary : ¬ ev.Reconfig) (other : endsReasm4 ev = false)
    (time : ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some now.val)
    (step : TakenStep (hostConfigTaking h.host (st.takenFor6 c₀ now p)) h.host ipChoices st.q ev
      { st.q.owe st.q.paths owe with errors6 := st.q.errors6 ++ (owe.map fun _ => now.val).toList })
    (reasoned : Reasoned6 c₀ st (routedEv ev now (st.takenFor6 c₀ now p) none)) :
    ∃ st', Answered6 mem c₀ h now s st ev (st.takenFor6 c₀ now p) none st { s1 with host := host' } st' := by
  refine ⟨_, {
    first := ⟨[], by
      rw [hostIds_same (host := host) (host' := host') owing.core.ident4 owing.core.now_eq]
      exact .idle .nil idle, List.forall_mem_nil _, .inr (owing.core.now_eq.trans clock)⟩
    step := ⟨routedEv_step (router := none) to_ quiet ordinary other (fun _ => .inr time) nofun
      (by rw [at_.host]; exact step) (by cases ev <;> first | rfl | cases time), reasoned, ?_⟩
    left := owing.at_ wrote at_ clock
    same := ⟨rfl, rfl, rfl, rfl⟩
    redirect := (hostSameCore_redirOf owing.core).trans redirect }⟩
  intro ev' address rule more owed f inside
  rw [routedEv_rule] at rule
  cases rule
  obtain rfl := List.append_cancel_left owed
  refine ⟨now.val, .inr ((routedEv_shows ev now _ none).2.2.2.2.trans time), ?_⟩
  rw [at_.host, at_.routes4, at_.routes6, routedEv_seen]
  exact owing.goes at_ f inside

end IpLayerV6
