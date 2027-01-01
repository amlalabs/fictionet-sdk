import IpLayer.Top.Inside.SelfRest
import StackProofs.Top.Glue.IpLogOfTurn
import StackProofs.Top.Glue.PollNativeArriveInside
import StackProofs.Top.Glue.PollPublicOnClock
import StackProofs.Top.Glue.PollPublicPollJoinSince
import StackProofs.Top.Glue.PollScheduledTransportRetry

/-! # What stays inside the host, over one step

IP's log meets `StaysInside` after a step when each datagram that a transport asked the link to carry is for no address of the
host's own (`Stack::turns_back`), and so is each message of the host's own that the link was given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop IpLayerHost IpLayerQueue Machines Machines.Calls StackAccept
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerWire (addrOf)
open StackEffect.Tx (ipMem)
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Where a packet turns back does not depend on the receive limit. -/
theorem turns_back_at_any_limit {im : IpMemory} (limit : Usize) (s : stackOn! lm im) (remote : fictionet_core.addresses.Address)
    (now : U64) : tx.Stack.turns_back_at lm.mem im.mem { s with link := LinkLayerTop.limited limit s.link } remote now =
      tx.Stack.turns_back_at lm.mem im.mem s remote now := by
  simp only [tx.Stack.turns_back_at, Stack.is_ip_medium, LinkLayerTop.limited_medium]

/-- `Stack::turns_back_at` answers whether a packet stays inside by the rules, at the time asked for. -/
theorem turns_back_at_kept {im : IpMemory} {c₀ : fictionet_layer_ip.Config} {h : Hosted} {s : stackOn! lm im} {st : IpEvolvedState}
    (at_ : RoutedAt (ipMem im) c₀ h s.ip st) (to_ : addresses.Address) (now : U64) :
    ∃ home, tx.Stack.turns_back_at lm.mem im.mem s to_ now = ok home ∧
      (home = true ↔ st.Keeps c₀ (s.link.medium = .Ip) now.val (addrOf to_)) := by
  obtain ⟨own, taken, means⟩ := at_.takes_itself_at to_ now
  have loopback : s.ip.host.config.loopback = st.q.loopback := by rw [at_.inv.loopback, at_.inv.cfgEq]
  refine ⟨!(st.q.loopback && (s.link.medium matches .Ip)) && own, ?_, ?_⟩
  · unfold tx.Stack.turns_back_at fictionet_layer_ip.Ip.loopback
    simp only [StackEffect.is_ip_medium_eq, taken, loopback, Std.bind_ok]
    cases s.link.medium <;> cases st.q.loopback <;> rfl
  · unfold IpEvolvedState.Keeps
    rw [Bool.and_eq_true, means]
    cases s.link.medium <;> cases st.q.loopback <;> simp

/-- What `Stack::turns_back` sends out stays inside by no rule. -/
theorem not_kept_of_leaves {im : IpMemory} {c₀ : fictionet_layer_ip.Config} {h : Hosted} {s : stackOn! lm im} {st : IpEvolvedState}
    (at_ : RoutedAt (ipMem im) c₀ h s.ip st) {to_ : addresses.Address} (leaves : tx.Stack.turns_back lm.mem im.mem s to_ = ok
        false) :
    ¬ st.Keeps c₀ (s.link.medium = .Ip) s.ip.host.now.val (addrOf to_) := by
  obtain ⟨_, home, means⟩ := turns_back_at_kept at_ to_ s.ip.host.now
  cases Library.ok_inj (leaves.symm.trans home)
  exact fun keeps => Bool.false_ne_true (means.mpr keeps)

/-- So it is at the host's clock and at the time of the call. -/
theorem IpNativeUnifiedAt.not_kept {im : IpMemory} {c₀ : fictionet_layer_ip.Config} {e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l h st was
    but}
    {s : stackOn! lm im} (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s.ip l h st was but) {now : Nat}
    (clock : HasRoutes s.ip → s.ip.host.now.val = now) {to_ : addresses.Address} (leaves : tx.Stack.turns_back lm.mem im.mem s to_ =
        ok false) :
    ∀ t, t = st.q.aged ∨ t = now → ¬ st.Keeps c₀ (s.link.medium = .Ip) t (addrOf to_) := by
  refine fun t when_ kept => not_kept_of_leaves atSt.routedAt leaves ⟨kept.1, ?_⟩
  rcases when_ with rfl | rfl
  · exact atSt.aged ▸ kept.2
  · exact atSt.self_at (fun routes => (clock routes).symm) kept.2

variable {p : PublicProfile} {m : PublicModel p} {T : U64} {s : stackOn! p.link p.ip} {next : StackDriven.IpState p.ip}
  {es : List IpNativeRoutedEv} {more : List IpEv}

/-- **A step keeps the log so** when nothing it gives the link stays inside. -/
theorem PublicModel.Inside.step {c e4 e6 r4 r6 st was_ but} (was : m.Inside m.ipLog)
    (atSt : IpNativeUnifiedAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 s.ip m.ipLog m.ipEvents st was_
        but)
    (at_ : PublicIpAt m T (m.ipLog ++ es)) (inside : ∀ e ∈ es, insideOnly e = true → m.Apart ∧ ∀ e' ∈ es, KeepsLoopback m.base.ipCfg
        e')
    (leaves : ∀ pre ev post, es = pre ++ .evolved ev :: post → ∀ address ∈ linkDestinations m.base.ipCfg ev,
      (∀ e ∈ pre, movesHost e = false) ∧
        ∀ t, t = st.q.aged ∨ t = callTime T → ¬ st.Keeps m.base.ipCfg (m.base.medium = .Ip) t address) :
    m.Inside (m.ipLog ++ es) := by
  obtain ⟨_, is, times, -⟩ := at_
  obtain rfl := List.append_cancel_left is
  have loops : st.q.loopback = m.base.ipCfg.loopback := by rw [atSt.inv.loopback, atSt.cfgBase]
  exact StaysInside.grow (T := callTime T) was atSt.runs.runsAny times (fun e here is_ => (inside e here is_).imp_left (loops ▸ ·))
      leaves

/-- So does a step that gives the link no datagram. -/
theorem PublicModel.Inside.still (was : m.Inside m.ipLog)
    (here : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart s.ip m.ipLog m.ipEvents)
    (at_ : PublicIpAt m T (m.ipLog ++ es)) (inside : ∀ e ∈ es, insideOnly e = true → m.Apart ∧ ∀ e' ∈ es, KeepsLoopback m.base.ipCfg
        e')
    (none_ : ∀ ev, .evolved ev ∈ es → linkDestinations m.base.ipCfg ev = []) : m.Inside (m.ipLog ++ es) := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := here
  refine was.step atSt at_ inside fun _ _ _ whole _ aims => ?_
  rw [none_ _ (whole ▸ List.mem_append_right _ List.mem_cons_self)] at aims
  cases aims

section Stayed

variable (was : m.Inside m.ipLog)
  (here : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart s.ip m.ipLog m.ipEvents)
  (there : PublicIpStayed m next (m.ipLog ++ es) (m.ipEvents ++ more)) (at_ : PublicIpAt m T (m.ipLog ++ es))
include was here there at_

/-- **So does a turn or an arrival.** A transport asks for a datagram only while no record comes up from Link, and only for one that
leaves the host. -/
theorem PublicModel.Inside.turn (apart : ∀ e ∈ es, insideOnly e = true → m.Apart)
    (asks : ∀ rq, RequestIn more rq → NoRecordBelow more ∧ s.link.medium = m.base.medium ∧
      (HasRoutes s.ip → s.ip.host.now.val = callTime T) ∧ ForLink s rq) : m.Inside (m.ipLog ++ es) := by
  have on : ipOffTurn es = [] := List.append_cancel_left (by rw [← ipOffTurn_append, there.2, List.append_nil])
  have sets := there.1.2.extract
  obtain ⟨_, _, _, _, _, st, atSt⟩ := id here
  refine was.step atSt at_ (fun e listed is_ => ⟨apart e listed is_, keepsLoopback_of_on_turn on sets⟩) fun pre ev post whole
      address aims => ?_
  subst whole
  obtain ⟨rq, asked, is⟩ := (IpLogShows.of_kept here.kept there.1.1.kept).asked on (List.mem_append_right _ List.mem_cons_self)
      address aims
  obtain ⟨none_, medium, clock, goes⟩ := asks rq asked
  exact ⟨fun e listed => still_of_turn here.kept there.1.1.kept none_ on sets e (List.mem_append_left _ listed),
    is ▸ medium ▸ atSt.not_kept clock goes⟩

/-- **And one that sent the host itself the one packet asked for.** -/
theorem PublicModel.Inside.beside (apart : m.Apart) {what} {rest : List IpEv} (one : more = .above what :: rest)
    (unasked : NoUnitAbove rest)
    {unit : PublicTransportUnit} {packet : List U8} (went : WentInside es T unit.1 unit.2 packet) : m.Inside (m.ipLog ++ es) := by
  subst one
  have on : ipOffTurn es = [] := List.append_cancel_left (by rw [← ipOffTurn_append, there.2, List.append_nil])
  exact was.still here at_ (fun _ _ _ => ⟨apart, keepsLoopback_of_on_turn on there.1.2.extract⟩)
    ((IpLogShows.of_kept here.kept there.1.1.kept).none_beside on unasked went)

end Stayed

#print axioms PublicModel.Inside.step
#print axioms PublicModel.Inside.turn
#print axioms PublicModel.Inside.beside

end StackGlue.Poll
