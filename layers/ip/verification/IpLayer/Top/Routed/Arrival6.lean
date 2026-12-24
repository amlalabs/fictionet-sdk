import IpLayer.Step.ArriveCall
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.Answers6
import IpLayer.Top.Routed.Event6
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Routed.Takes6
import IpLayer.Top.Routed.Upper6

/-! # A whole IPv6 packet arrives, up to its delivery

The public `arrive` gives the host the time of the call, if it has IPv6 routes, and then runs `v6::arrive`
(`RoutedAt.arrive6`). A packet that is dropped is one silent event (`RoutedAt.silent6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerSend IpLayerFrontFitting IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

/-- The arrival runs from a host at the time of the call, if it has IPv6 routes. -/
theorem RoutedAt.arrive6 (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val) (p : Slice U8)
    (group : Bool) :
    ∃ s1, RoutedAt mem c₀ h s1 st ∧ (h.routes6 = [] ∧ s1 = s ∨ s1.host.now = callNow now) ∧
      s1.host.now.val ≤ (callNow now).val ∧ redirOf s1.host = redirOf s.host ∧
      (LeftOwed mem s1.host (callNow now) → LeftOwed mem s.host (callNow now)) ∧
      (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group)) =
        v6.arrive mem s1 (callNow now) (if group then .Multicast else .Unicast) p := by
  have called := arrive_ipv6_sets_now (mem := mem) (ip := s) now p group
  by_cases none_ : s.host.routes6_len = 0#usize
  · refine ⟨s, at_, .inl ⟨?_, rfl⟩, forward, rfl, id, arrive_ipv6 none_ now p group⟩
    obtain ⟨_, _, _, taken⟩ := at_.inv.routes6Take
    rw [← taken, none_]
    rfl
  · have again : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
    have run := set_now_route_cache_eq_of_le mem s.host (callNow now) (by rw [again]; exact forward)
    refine ⟨_, at_.set_now run, .inr again, le_of_eq (congrArg _ again), rfl, fun left => ?_, called.trans ?_⟩
    · obtain ⟨entries, active, head, next, table, cut, front, some_⟩ := left
      refine ⟨entries, active, head, next, table, cut, ?_, some_⟩
      have latest : core.cmp.impls.OrdU64.max (callNow now) s.host.now =
          core.cmp.impls.OrdU64.max (callNow now) (callNow (callNow now)) := UScalar.eq_of_val_eq (by
        rw [core.cmp.impls.OrdU64.max_val, core.cmp.impls.OrdU64.max_val, again]; omega)
      rw [latest]
      exact front
    · rw [ite_eq_left (by simpa using none_), run, bind_ok]

/-- **The packet is dropped**, for a reason that the state has whatever its learned path MTUs and its clock are. When the
host takes its destination in, the learned path MTUs age first, so that the state of the rules has the time at which the
routes gave it. -/
theorem RoutedAt.unread6 (at_ : RoutedAt mem c₀ h s st) (clock : h.routes6 = [] ∨ s.host.now = now)
    {p : List UInt8} {destination : U128} (group : Bool) (to_ : destination6 p = natBytes 16 destination.val)
    (step : ∀ q, Whole.Step (hostConfigTaking h.host (st.takenFor6 c₀ now p)) ipChoices q (.recv6 p group .none) q)
    (reason : ∀ q : Whole.State, q.loopback = st.q.loopback → q.reassembly_data4 = st.q.reassembly_data4 →
      Silent6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) q q.aged p ∨
        SmallSlot6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) q p) :
    ∃ before st0, ReasonedRun c₀ st before st0 ∧ (∀ e ∈ before, Between now.val e) ∧
      (before = [] ∨ s.host.now = now) ∧
      ReasonedStep c₀ st0 (routedEv (.recv6 p group .none) now (st.takenFor6 c₀ now p) none) st0 ∧
      RoutedAt mem c₀ h s st0 ∧
      st0 = { st with q := st0.q } ∧ st0.q.paths.routes = st.q.paths.routes ∧ st0.q.six = st.q.six ∧
      st0.q.reasm = st.q.reasm := by
  have last : ∀ {q}, RoutedAt mem c₀ h s { st with q } → q.six = st.q.six → q.loopback = st.q.loopback →
      q.reassembly_data4 = st.q.reassembly_data4 → ((st.takenFor6 c₀ now p).v6.isSome = true → now.val = q.aged) →
      ReasonedStep c₀ { st with q } (routedEv (.recv6 p group .none) now (st.takenFor6 c₀ now p) none) { st with q } := by
    intro q here six loopback room aged
    have same : ({ st with q } : IpEvolvedState).takenFor6 c₀ now p = st.takenFor6 c₀ now p :=
      takenFor6_same (here.host.trans at_.host.symm) rfl rfl six rfl now
    have moved := routedEv_step (c₀ := c₀) (st := { st with q }) (router := none) (ev := .recv6 p group .none) to_
      (by not_sets_host) id rfl (by rw [same]; rintro (taken | no); exacts [.inl (aged taken), by cases no]) nofun
      (q := q) (by rw [same, here.host]; exact step q)
    rw [same] at moved
    refine ⟨moved, ?_, owedByRoute_none rfl⟩
    unfold Reasoned6
    rw [← same, routedEv_rule, same, here.host]
    exact reason q loopback room
  by_cases taken : (st.takenFor6 c₀ now p).v6.isSome = true
  · have routes : h.routes6 ≠ [] := by
      intro none_
      rw [at_.taken6 clock to_] at taken
      obtain ⟨_, named⟩ := Option.isSome_iff_exists.mp taken
      have takes := (IpAdmissionView.taken_v6 named).2.1
      simp [IpAdmissionView.takes6, hostView, none_, selectRoute6_nil] at takes
    have clocked := clock.resolve_left routes
    obtain ⟨e, q, ages, between, here, same⟩ := at_.ages
    refine ⟨[e], { st with q }, .snoc (log := []) (.nil rfl) ages, by simpa [clocked] using between, .inr clocked,
      last here (by rw [same]) (by rw [same]) (by rw [same]) fun _ => by rw [same, clocked], here, rfl, ?_, ?_, ?_⟩ <;>
      rw [same]
  · exact ⟨[], st, .nil rfl, List.forall_mem_nil _, .inl rfl, last (q := st.q) at_ rfl rfl rfl fun some_ => absurd some_ taken, at_, rfl,
      rfl, rfl, rfl⟩

/-- So is one to drop whatever it is, or with an error that needs no message. -/
theorem RoutedAt.silent6 (at_ : RoutedAt mem c₀ h s' st) (clock : h.routes6 = [] ∨ s'.host.now = now)
    (redirect : redirOf s'.host = redirOf s.host) {p : List UInt8} {destination : U128} (group : Bool)
    (to_ : destination6 p = natBytes 16 destination.val)
    (step : ∀ q, Whole.Step (hostConfigTaking h.host (st.takenFor6 c₀ now p)) ipChoices q (.recv6 p group .none) q)
    (reason : Dropped6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) h.config.loopback p ∨
      NeedsNoMessage6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) p) :
    ∃ st0, Answered6 mem c₀ h now s st (.recv6 p group .none) (st.takenFor6 c₀ now p) none st0 s' st0 := by
  obtain ⟨before, st0, first, quiet, -, last, left, same⟩ := at_.unread6 clock group to_ step fun q loopback _ =>
    .inl (reason.imp (fun dropped => by rw [loopback, at_.inv.loopback]; exact dropped) .inl)
  exact ⟨st0, ⟨before, first, quiet⟩, last, left, same, redirect⟩

end IpLayerTop
