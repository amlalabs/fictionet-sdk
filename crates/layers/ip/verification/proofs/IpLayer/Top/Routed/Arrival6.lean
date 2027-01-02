import IpLayer.Step.ArriveCall
import IpLayer.Top.Admission.Arrive6
import IpLayer.Top.Fragment.Rule
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.Answers6
import IpLayer.Top.Routed.Event6
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Routed.Takes6
import IpLayer.Top.Routed.Upper6

/-! # A whole IPv6 packet arrives, up to its delivery

The public `arrive` gives the host the time of the call, if it has IPv6 routes, and then runs `v6::arrive`
(`RoutedAt.arrive6`). A packet that is dropped is one silent event (`RoutedAt.silent6`). One that decodes goes on to its
delivery when it is for this host (`RoutedAt.arrive_decoded6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerSend IpLayerFrontFitting IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

/-- The arrival runs from a host at the time of the call, if it has IPv6 routes. -/
theorem RoutedAt.arrive6 (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val) (p : Slice U8)
    (group : Bool) :
    ∃ s1, RoutedAt mem c₀ h s1 st ∧ (h.routes6 = [] ∧ s1.host.now = s.host.now ∨ s1.host.now = callNow now) ∧
      s1.host.now.val ≤ (callNow now).val ∧ redirOf s1.host = redirOf s.host ∧ (hostIds s.host).Idle (hostIds s1.host) ∧
      (LeftOwed mem s1.host (callNow now) → LeftOwed mem s.host (callNow now)) ∧
      (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group)) =
        v6.arrive mem s1 (callNow now) (if group then .Multicast else .Unicast) p := by
  have called := arrive_ipv6_sets_now (mem := mem) (ip := s) now p group
  by_cases none_ : s.host.routes6_len = 0#usize
  · refine ⟨s, at_, .inl ⟨?_, rfl⟩, forward, rfl, .refl _, id, arrive_ipv6 none_ now p group⟩
    obtain ⟨_, _, _, taken⟩ := at_.inv.routes6Take
    rw [← taken, none_]
    exact triedOrder_nil
  · have again : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
    have run := set_now_route_cache_eq_of_le mem s.host (callNow now) (by rw [again]; exact forward)
    refine ⟨_, at_.set_now run, .inr again, le_of_eq (congrArg _ again), rfl,
      hostIds_idle rfl (forward.trans_eq (congrArg _ again.symm)), fun left => ?_, called.trans ?_⟩
    · obtain ⟨entries, active, head, next, table, cut, front, some_⟩ := left
      refine ⟨entries, active, head, next, table, cut, ?_, some_⟩
      have latest : core.cmp.impls.OrdU64.max (callNow now) s.host.now =
          core.cmp.impls.OrdU64.max (callNow now) (callNow (callNow now)) := UScalar.eq_of_val_eq (by
        rw [core.cmp.impls.OrdU64.max_val, core.cmp.impls.OrdU64.max_val, again]; omega)
      rw [latest]
      exact front
    · rw [ite_eq_left (by simpa using none_), run, bind_ok]

/-- Why the packet `p` is dropped, or that nothing drops it, when `out` goes up. -/
def Reason6 (cfg : HostConfig) (q : Whole.State) (p : List UInt8) : Host.Upward → Prop
  | .none => Silent6 cfg q p ∨ SmallSlot6 cfg q p
  | _ => ¬ Dropped6 cfg q.loopback p

/-- When the host takes in the destination of `p`, the learned path MTUs age first, so that the state of the rules has the time at
which the routes gave it. -/
theorem RoutedAt.ages_for (at_ : RoutedAt mem c₀ h s st) (clock : h.routes6 = [] ∨ s.host.now = now) {p : List UInt8}
    {destination : U128} (to_ : destination6 p = natBytes 16 destination.val) :
    ∃ before q, ReasonedRun c₀ st (hostIds s.host) before { st with q } (hostIds s.host) ∧ (∀ e ∈ before, Between now.val e) ∧
      (before = [] ∧ q = st.q ∨ s.host.now = now) ∧ OnlyAged st.q q ∧
      ((st.takenFor6 c₀ now p).v6.isSome = true → now.val = q.aged) ∧ RoutedAt mem c₀ h s { st with q } := by
  by_cases taken : (st.takenFor6 c₀ now p).v6.isSome = true
  · have routes : h.routes6 ≠ [] := by
      intro none_
      rw [at_.taken6 clock to_] at taken
      obtain ⟨_, named⟩ := Option.isSome_iff_exists.mp taken
      have takes := (IpAdmissionView.taken_v6 named).2.1
      simp [IpAdmissionView.takes6, IpAdmissionView.tried6, hostView, none_, triedOrder_nil, selectRoute6_nil] at takes
    have clocked := clock.resolve_left routes
    obtain ⟨e, q, ages, still, between, here, same⟩ := at_.ages
    exact ⟨[e], q, .one ages (still _), by simpa [clocked] using between, .inr clocked, by rw [same],
      fun _ => by rw [same, clocked], here⟩
  · exact ⟨[], st.q, .nil, List.forall_mem_nil _, .inl ⟨rfl, rfl⟩, rfl, fun some_ => absurd some_ taken, at_⟩

/-- **The packet is received**: it is dropped, for a reason that the state has whatever its learned path MTUs and its clock
are, or it goes up. -/
theorem RoutedAt.recv6 (at_ : RoutedAt mem c₀ h s st) (clock : h.routes6 = [] ∨ s.host.now = now)
    {p : List UInt8} {destination : U128} (group : Bool) (to_ : destination6 p = natBytes 16 destination.val)
    {out : Host.Upward}
    (step : ∀ q, OnlyAged st.q q →
      Whole.Step (hostConfigTaking h.host (st.takenFor6 c₀ now p)) ipChoices q (.recv6 p group out) q)
    (reason : ∀ q, OnlyAged st.q q →
      Reason6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) q p out) :
    ∃ before st0, ReasonedRun c₀ st (hostIds s.host) before st0 (hostIds s.host) ∧ (∀ e ∈ before, Between now.val e) ∧
      (before = [] ∧ st0 = st ∨ s.host.now = now) ∧
      ReasonedStep c₀ st0 (routedEv (.recv6 p group out) now (st.takenFor6 c₀ now p) none) st0 ∧
      RoutedAt mem c₀ h s st0 ∧
      st0 = { st with q := st0.q } ∧ st0.q.paths.routes = st.q.paths.routes ∧ st0.q.six = st.q.six ∧
      st0.q.reasm = st.q.reasm := by
  obtain ⟨before, q, run, between, still, later, aged, here⟩ := at_.ages_for (p := p) clock to_
  have same : ({ st with q } : IpEvolvedState).takenFor6 c₀ now p = st.takenFor6 c₀ now p :=
    takenFor6_same (here.host.trans at_.host.symm) rfl rfl (by rw [later]) rfl now
  have moved := routedEv_step (c₀ := c₀) (st := { st with q }) (router := none) (ev := .recv6 p group out) to_
    (by not_sets_host) id rfl (by rw [same]; rintro (taken | no); exacts [.inl (aged taken), by cases no]) nofun
    (q := q) (by rw [same, here.host]; exact step q later)
  rw [same] at moved
  refine ⟨before, { st with q }, run, between, still.imp_left fun ⟨none_, is⟩ => ⟨none_, by rw [is]⟩,
    ⟨moved, ?_, .of_no_more le_rfl⟩, here, rfl, by rw [later], by rw [later], by rw [later]⟩
  unfold Reasoned6
  rw [← same, routedEv_rule, same, here.host]
  simp only [routedEv_seen]
  have reason := reason q later
  cases out <;> exact reason

/-- What the call leaves is `Answered6`. -/
theorem RoutedAt.answers_recv6 (at_ : RoutedAt mem c₀ h s' st)
    (clock : h.routes6 = [] ∧ s'.host.now = s.host.now ∨ s'.host.now = now)
    (redirect : redirOf s'.host = redirOf s.host) (idle : (hostIds s.host).Idle (hostIds s'.host)) {p : List UInt8}
    {destination : U128} (group : Bool) (to_ : destination6 p = natBytes 16 destination.val) {out : Host.Upward}
    (step : ∀ q, Whole.Step (hostConfigTaking h.host (st.takenFor6 c₀ now p)) ipChoices q (.recv6 p group out) q)
    (reason : ∀ q : Whole.State, q.loopback = st.q.loopback → q.reassembly_data4 = st.q.reassembly_data4 →
      Reason6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) q p out) :
    ∃ st0, Answered6 mem c₀ h now s st (.recv6 p group out) (st.takenFor6 c₀ now p) none st0 s' st0 := by
  obtain ⟨before, st0, first, quiet, still, last, left, same⟩ := at_.recv6 (clock.imp_left And.left) group to_
    (fun q _ => step q) fun q later =>
      reason q (by rw [later]) (by rw [later])
  refine ⟨st0, ⟨before, first.after idle, quiet, ?_⟩, last, left, same, redirect⟩
  rcases still with ⟨rfl, rfl⟩ | late
  · exact clock.imp_left fun stays => ⟨stays.1, stays.2, rfl, rfl, (routedEv_shows _ _ _ _).2.2.2.2⟩
  · exact .inr late

/-- So it does for a packet to drop whatever it is, or with an error that needs no message. -/
theorem RoutedAt.silent6 (at_ : RoutedAt mem c₀ h s' st)
    (clock : h.routes6 = [] ∧ s'.host.now = s.host.now ∨ s'.host.now = now)
    (redirect : redirOf s'.host = redirOf s.host) (idle : (hostIds s.host).Idle (hostIds s'.host)) {p : List UInt8}
    {destination : U128} (group : Bool) (to_ : destination6 p = natBytes 16 destination.val)
    (step : ∀ q, Whole.Step (hostConfigTaking h.host (st.takenFor6 c₀ now p)) ipChoices q (.recv6 p group .none) q)
    (reason : Dropped6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) h.config.loopback p ∨
      NeedsNoMessage6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) p) :
    ∃ st0, Answered6 mem c₀ h now s st (.recv6 p group .none) (st.takenFor6 c₀ now p) none st0 s' st0 :=
  at_.answers_recv6 clock redirect idle group to_ step fun _ loopback _ =>
    .inl (reason.imp (fun drops => by rw [loopback, at_.inv.loopback]; exact drops) .inl)

/-- **A whole IPv6 packet whose headers decode arrives.** It is dropped, or it is for this host and the call goes on with it
from a host at the time of the call, if it has IPv6 routes. -/
theorem RoutedAt.arrive_decoded6 (at_ : RoutedAt mem c₀ h s st) (now : U64)
    (forward : s.host.now.val ≤ (callNow now).val) (group : Bool) {p : Slice U8}
    {header : fictionet_proto_ip.ipv6.Packet}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (plain : ∀ protocol position, header.tail ≠ .Ipsec protocol position) :
    let arrives := (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group))
    let link : fictionet_interface_packets.LinkCast := if group then .Multicast else .Unicast
    let taken := st.takenFor6 c₀ (callNow now) (wire p.val)
    (∃ s' st0, arrives = ok (.Done, s') ∧
        Answered6 mem c₀ h (callNow now) s st (.recv6 (wire p.val) group .none) taken none st0 s' st0) ∨
      ∃ s1, RoutedAt mem c₀ h s1 st ∧ (h.routes6 = [] ∧ s1.host.now = s.host.now ∨ s1.host.now = callNow now) ∧
        s1.host.now.val ≤ (callNow now).val ∧ redirOf s1.host = redirOf s.host ∧ (hostIds s.host).Idle (hostIds s1.host) ∧
        (LeftOwed mem s1.host (callNow now) → LeftOwed mem s.host (callNow now)) ∧
        Addressed6 (hostConfigTaking h.host taken) (wire p.val) ∧
        (∀ d, taken.v6 = some d → d = header.destination ∧ unicastSource6 d = true) ∧
        arrives = (match header.tail with
          | .Fragment at_ => v6.gather mem s1 (callNow now) link p header at_
          | _ => (do
            let (a, next) ← v6.deliver mem s1.host (callNow now) header link false p
            ok (a, { s1 with host := next }))) := by
  intro arrives link taken
  obtain ⟨whole, -, -, from_, to_, -, -⟩ := decode6_readback p header decode
  have there : destination6 (wire p.val) = natBytes 16 header.destination.val := by rw [destination6_eq _ whole.1, to_]
  obtain ⟨s1, at1, clock, reached, redirect, idle, waits, called⟩ := at_.arrive6 forward p group
  obtain ⟨good, ours, source, mine, meant⟩ := at1.inv.ends6 whole.1 from_ to_
  rw [← at1.taken6 (clock.imp_left And.left) there] at meant
  by_cases both : good = true ∧ ours = true
  · obtain ⟨rfl, rfl⟩ := both
    refine .inr ⟨s1, at1, clock, reached, redirect, idle, waits, meant.mpr ⟨rfl, rfl⟩, fun d named => ?_,
      called.trans (v6_arrive_delivers decode source mine plain)⟩
    rw [show taken = _ from at1.taken6 (clock.imp_left And.left) there] at named
    obtain ⟨same, takes, -⟩ := IpAdmissionView.taken_v6 named
    exact ⟨same, same ▸ takes6_unicast takes⟩
  · have foreign := mt meant.mp both
    obtain ⟨st0, answered⟩ := at1.silent6 clock redirect idle group there
      (fun _ => recv6_silent (fun _ _ accepted => foreign accepted.2.1) fun _ input => (foreign input.2.1).elim)
      (.inl (.inr (.inr (.inl (.inl foreign)))))
    refine .inl ⟨s1, st0, called.trans (v6_arrive_not_ours decode source fun sends => ?_), answered⟩
    rw [mine, Bool.eq_false_iff.mpr fun is => both ⟨sends, is⟩]

/-- A packet with an upper layer that ends past the positions `v6::deliver` can record is dropped. -/
theorem RoutedAt.long6 (at_ : RoutedAt mem c₀ h s' st)
    (clock : h.routes6 = [] ∧ s'.host.now = s.host.now ∨ s'.host.now = now)
    (redirect : redirOf s'.host = redirOf s.host) (idle : (hostIds s.host).Idle (hostIds s'.host))
    (group : Bool) {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet}
    {protocol : U8} {offset : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper protocol offset) (long : U32.max < header.end.val) :
    ∃ st0, Answered6 mem c₀ h now s st (.recv6 (wire p.val) group .none) (st.takenFor6 c₀ now (wire p.val)) none st0 s'
      st0 := by
  obtain ⟨whole, limit, -, -, to_, -, -⟩ := decode6_readback p header decode
  have long : 2 ^ 32 ≤ limit6 (wire p.val) := by
    have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
    omega
  exact at_.silent6 clock redirect idle group (by rw [destination6_eq _ whole.1, to_]) (fun _ => ⟨.inr ⟨rfl, rfl, long⟩, rfl⟩)
    (.inl (.inr (.inr (.inr (.inr (.inr ⟨long, not_stops6_of_decode decode upper⟩))))))

end IpLayerTop
