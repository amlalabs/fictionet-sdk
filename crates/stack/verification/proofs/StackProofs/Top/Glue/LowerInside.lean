import StackProofs.Top.Glue.InsideSettled
import StackProofs.Top.Glue.OwedFresh
import StackProofs.Top.Glue.StepInside

/-! # What stays inside the host, over a send of Link and IP

Link and IP send only once what IP owes the host itself is settled (`InsideSettled`). So the messages of the host's own that the
link is given are ones that leave the host, or the rest of a datagram that has begun to leave. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerTop IpLayerQueue Machines Machines.Calls StackAccept
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- Of a send of Link and IP: no event sets whether the link loops back, and the datagrams for the link are of `frames`, the
messages owed before it or reports of groups, with no event in front that moves the host. -/
structure LinkGets (c₀ : fictionet_layer_ip.Config) (frames : List StackBoundary.Frame) (es : List IpNativeRoutedEv) : Prop where
  still : ∀ e ∈ es, movesHost e = false
  gets : ∀ ev, .evolved ev ∈ es → ∀ address ∈ linkDestinations c₀ ev, (∃ f ∈ frames, address ∈ frameDestinations f) ∨
    ∃ call f, ReportOf call f ∧ address ∈ frameDestinations f

section Gets

variable {c₀ : fictionet_layer_ip.Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {frames : List StackBoundary.Frame} {l es es' : List IpNativeRoutedEv} {h more : List IpEv}

/-- Nothing was asked for and nothing handed down. -/
theorem LinkGets.of_silent (before : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (after : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ more))
    (sets : ∀ e ∈ es, IpEvSetsNothing e) (none_ : NoRecordBelow more) (unasked : NoUnitAbove more)
    (silent : packetsDown more = [] ∧ setsHostCalls more = []) : LinkGets c₀ frames es :=
  have shows := IpLogShows.of_kept before after
  have on := shows.on_turn silent
  ⟨still_of_turn before after none_ on sets, fun _ here _ aims =>
    let ⟨_, asked, _⟩ := shows.asked on here _ aims
    (unasked.not_asked asked).elim⟩

theorem LinkGets.append (first : LinkGets c₀ frames es) (next : LinkGets c₀ frames es') : LinkGets c₀ frames (es ++ es') :=
  ⟨List.forall_mem_append.mpr ⟨first.still, next.still⟩, fun ev here =>
    (List.mem_append.mp here).elim (first.gets ev) (next.gets ev)⟩

end Gets

variable {p : PublicProfile} {m : PublicModel p} {s : stackOn! p.link p.ip} {es : List IpNativeRoutedEv}
    {frames : List StackBoundary.Frame}

/-- **Such a send keeps what `StaysInside` says of the log.** -/
theorem PublicModel.Inside.lower (was : m.Inside m.ipLog)
    (here : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart s.ip m.ipLog m.ipEvents)
    (at_ : PublicIpAt m s.last_now (m.ipLog ++ es)) (within : callTime s.last_now = s.last_now.val)
    (medium : s.link.medium = m.base.medium) (apart : ∀ e ∈ es, insideOnly e = true → m.Apart)
    (owes : OwesAt s.last_now frames s.ip) (leaves : ∀ f ∈ frames.dropWhile laterFragment, Leaves s f)
    (gets : LinkGets m.base.ipCfg frames es) : m.Inside (m.ipLog ++ es) := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := here
  obtain rfl := owes.owes.unique atSt.inv.owed
  refine was.step atSt at_ (fun e listed is_ => ⟨apart e listed is_, fun e' there => .inl (gets.still e' there)⟩)
    fun pre ev post whole address aims => ?_
  subst whole
  refine ⟨fun e listed => gets.still e (List.mem_append_left _ listed), fun t when_ keeps => ?_⟩
  obtain ⟨f, owed, named⟩ | ⟨call, f, report, named⟩ :=
    gets.gets ev (List.mem_append_right _ List.mem_cons_self) address aims
  case inr =>
    obtain rfl : address = (frameKey f).destination := by unfold frameDestinations at named; grind
    exact atSt.routedAt.report_not_self report keeps.2
  obtain ⟨fresh, rfl⟩ := atSt.routedAt.owed_self_fresh owed named keeps.2
  have behind : f ∈ st.q.owed.dropWhile laterFragment := by
    rw [← List.takeWhile_append_dropWhile (p := laterFragment) (l := st.q.owed)] at owed
    exact (List.mem_append.mp owed).resolve_left fun front =>
      Bool.false_ne_true (fresh.symm.trans (List.all_eq_true.mp List.all_takeWhile f front))
  obtain ⟨to_, is, goes⟩ := leaves f behind
  exact atSt.not_kept (owes.routes (List.ne_nil_of_mem owed)) goes t (within ▸ when_) (is ▸ medium ▸ keeps)

#print axioms PublicModel.Inside.lower

end StackGlue.Poll
