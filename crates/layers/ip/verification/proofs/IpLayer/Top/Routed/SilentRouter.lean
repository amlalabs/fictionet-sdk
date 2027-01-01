import IpLayer.Lemmas.Id4.HostIds
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.ReasonedRun
import IpLayer.Top.Routed.Unreachable
import IpLayer.Top.Routes.PassTried
import IpLayer.Top.UnreachableRedirect4
import IpLayer.Top.SameWay

/-! # The rules of a next hop the link gave up, on a host with static routes

The rules take the notice as one event, `linkUnreachable`. When the link says that a router was silent, the clock of the
rules moves on first, and the default routes are tried from the next one on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerDropTo IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}
  {rows4 : List routes.Route4} {rows6 : List routes.Route6} {now : U64}
  {hop : fictionet_core.addresses.Address} {silent : Bool}
  {before after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- Unless a router was silent, neither the clock nor the choice of a default route changes. -/
theorem HostGaveUp.answered (gave : HostGaveUp mem rows4 rows6 now hop silent before after) (heard : silent = false) :
    after.now = before.now ∧ after.default4 = before.default4 ∧ after.default6 = before.default6 := by
  subst heard
  obtain ⟨_, rfl⟩ := gave
  exact ⟨rfl, rfl, rfl⟩

/-- When a router was silent, the default route through it is passed over at the time of the notice. -/
theorem HostGaveUp.passed (gave : HostGaveUp mem rows4 rows6 now hop silent before after) (heard : silent = true) :
    after.now.val = max (callNow now).val before.now.val ∧
      after.default4.val = passedDefault (liveDefault4 after.now.val)
        (fun row => decide (natBytes 4 row.gateway.val = addrOf hop)) before.default4.val rows4 ∧
      after.default6.val = passedDefault (liveDefault6 after.now.val)
        (fun row => decide (natBytes 16 row.gateway.val = addrOf hop)) before.default6.val rows6 := by
  subst heard
  obtain ⟨_, timed, clock, passed⟩ := gave
  rw [set_now_route_cache_eq] at clock
  cases Library.ok_inj clock
  have same : after.now = _ := congrArg (·.now) passed.host
  exact ⟨same ▸ later_clock now before.now, same ▸ passed.default4, same ▸ passed.default6⟩

/-- IP draws no Identification when it gives a hop up. -/
theorem HostGaveUp.idle (gave : HostGaveUp mem rows4 rows6 now hop silent before after) :
    (hostIds before).Idle (hostIds after) := by
  cases silent with
  | false =>
    obtain ⟨_, rfl⟩ := gave
    exact .refl _
  | true =>
    have clock := (gave.passed rfl).1
    obtain ⟨_, _, timed, passed⟩ := gave
    rw [set_now_route_cache_eq] at timed
    cases Library.ok_inj timed
    exact hostIds_idle (congrArg (·.ident4) passed.host) (by omega)

/-- The places of the IPv6 addresses stay. -/
theorem HostGaveUp.v6 (gave : HostGaveUp mem rows4 rows6 now hop silent before after) : after.v6 = before.v6 := by
  cases silent with
  | false => obtain ⟨_, rfl⟩ := gave; rfl
  | true =>
    obtain ⟨_, _, timed, passed⟩ := gave
    rw [set_now_route_cache_eq] at timed
    cases Library.ok_inj timed
    exact congrArg (·.v6) passed.host

/-- A host that forgets what goes through a hop may forget the aged path MTUs before. -/
private theorem aged_before_lost {hop : fictionet_core.addresses.Address} {q last : Whole.State} {t : Nat}
    {keep4 : Nat → Bool} {keep6 : PathEntry → Bool} (aged : Whole.Aged (hopLost hop q) t keep4 keep6 last) :
    ∃ first, Whole.Aged q t keep4 keep6 first ∧ last = hopLost hop first := by
  obtain ⟨four, six, rfl⟩ := aged
  exact ⟨_, ⟨four, six, rfl⟩, rfl⟩

/-- **IP takes the notice of an unreachable next hop as the rules do.** -/
theorem RoutedAt.arrive_unreachable (at_ : RoutedAt mem c₀ h s st)
    (read4 : ∃ rows, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref s.host.routes4 = ok rows ∧
      st.routes4 = rows.val.take s.host.routes4_len.val)
    (read6 : ∃ rows, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref s.host.routes6 = ok rows ∧
      st.routes6 = rows.val.take s.host.routes6_len.val)
    (now : U64) (notice : fictionet_interface_packets.AddressUnreachable (Slice U8)) :
    let lost := Whole.Ev.linkUnreachable (RfcFormIpReading.ipAddrOf notice.next_hop) (notice.reason matches .NoAnswer)
    ∃ s' es q, let st' := IpEvolvedState.after { st with q } lost (hopLost notice.next_hop q)
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
        mem s now (.Unreachable notice) = ok (.Done, s') ∧
      ReasonedRun c₀ st (hostIds s.host) (es ++ [.evolved (.normal lost)]) st' (hostIds s'.host) ∧
      RoutedAt mem c₀ { h with routes4 := st'.tried4, routes6 := st'.tried6 } s' st' ∧ q.six = st.q.six ∧ s'.host.v6 = s.host.v6 ∧
      (es = [] ∧ q = st.q ∧ s'.host.now = s.host.now ∨
        (∃ keep4 keep6, es = [.evolved (.normal (.age s'.host.now.val keep4 keep6))]) ∧ q.aged = s'.host.now.val ∧
          s'.host.now.val = max (callNow now).val s.host.now.val) := by
  intro lost
  obtain ⟨s', run, gave, inv⟩ := at_.inv.arrive_unreachable read4 read6 now notice
  have redirect : redirOf s'.host = redirectPast (addrOf notice.next_hop) (redirOf s.host) := by
    have laws := at_.inv.memLaws
    obtain ⟨view, reads⟩ := IpReads.exists laws s
    obtain ⟨_, reads', same⟩ := arrive_unreachable_redirect4 laws run view reads
    rwa [reads'.redirect4, reads.redirect4] at same
  have tried4 : triedOrder (·.prefix_len) st.default4 st.routes4 =
      triedOrder (·.prefix_len) s.host.default4.val st.routes4 := by
    obtain ⟨_, table, is⟩ := read4
    obtain ⟨_, table', -, take⟩ := at_.inv.routes4Take
    cases Library.ok_inj (table.symm.trans table')
    exact at_.routes4.trans (is ▸ take.symm)
  have tried6 : triedOrder (·.prefix_len) st.default6 st.routes6 =
      triedOrder (·.prefix_len) s.host.default6.val st.routes6 := by
    obtain ⟨_, table, is⟩ := read6
    obtain ⟨_, table', -, take⟩ := at_.inv.routes6Take
    cases Library.ok_inj (table.symm.trans table')
    exact at_.routes6.trans (is ▸ take.symm)
  -- What holds of the host at any place its default routes may be tried from
  have at' {first4 first6 : Nat}
      (same4 : triedOrder (·.prefix_len) first4 st.routes4 = triedOrder (·.prefix_len) s'.host.default4.val st.routes4)
      (same6 : triedOrder (·.prefix_len) first6 st.routes6 = triedOrder (·.prefix_len) s'.host.default6.val st.routes6) :
      let st' := { st with default4 := first4, default6 := first6, q := hopLost notice.next_hop st.q }
      RoutedAt mem c₀ { h with routes4 := st'.tried4, routes6 := st'.tried6 } s' st' :=
    { at_ with
      inv := by dsimp only [IpEvolvedState.tried4, IpEvolvedState.tried6]; rw [same4, same6]; exact inv
      routes4 := rfl
      routes6 := rfl
      entries4 := fun some_ => redirect ▸ NoStaleRoute4.past (at_.entries4 fun none_ => some_ (by
        rw [← at_.routes4, triedOrder_eq_nil] at none_; simp [IpEvolvedState.tried4, none_, triedOrder_nil])) _
      entries6 := fun some_ e left => at_.entries6 (fun none_ => some_ (by
        rw [← at_.routes6, triedOrder_eq_nil] at none_; simp [IpEvolvedState.tried6, none_, triedOrder_nil])) e (List.mem_filter.mp left).1 }
  have lose (q : Whole.State) (same : q.owed = st.q.owed) : ReasonedStep c₀ { st with q } (.evolved (.normal lost))
      (IpEvolvedState.after { st with q } lost (hopLost notice.next_hop q)) :=
    ⟨⟨.normal (by not_sets_host) _ (by simp [Whole.Ev.Reconfig, lost]) (step_hopLost _ q
        notice.next_hop (notice.reason matches .NoAnswer) (same ▸ at_.inv.owed.sameWay)),
      IpEvolvedEv.noEnd4 rfl⟩, trivial, .of_no_more (List.length_filter_le ..)⟩
  cases heard : notice.reason matches .NoAnswer with
  | false =>
    obtain ⟨clock, stays4, stays6⟩ := gave.answered heard
    refine ⟨s', [], st.q, run, (CountedRun.one (lose st.q rfl) (.still rfl)).idle gave.idle, ?_, rfl, gave.v6,
      .inl ⟨rfl, rfl, clock⟩⟩
    simpa only [IpEvolvedState.after, IpEvolvedState.passed4, IpEvolvedState.passed6, lost, heard] using
      at' (stays4 ▸ tried4) (stays6 ▸ tried6)
  | true =>
    obtain ⟨clock, moved4, moved6⟩ := gave.passed heard
    have here := at' (triedOrder_passed (live := liveDefault4 s'.host.now.val) (by simp +contextual) tried4 |>.trans (by rw [moved4]))
      (triedOrder_passed (live := liveDefault6 s'.host.now.val) (by simp +contextual) tried6 |>.trans (by rw [moved6]))
    obtain ⟨keep4, keep6, last, aged, left, -⟩ := here.age (t := s'.host.now.val) here.inv.agedLe le_rfl
    obtain ⟨q, ages, rfl⟩ := aged_before_lost aged
    obtain ⟨time, six, owed⟩ : q.aged = s'.host.now.val ∧ q.six = st.q.six ∧ q.owed = st.q.owed := by
      obtain ⟨-, -, rfl⟩ := ages; exact ⟨rfl, rfl, rfl⟩
    have ages : ReasonedRun c₀ st (hostIds s.host) [.evolved (.normal (.age s'.host.now.val keep4 keep6))] { st with q }
        (hostIds s.host) :=
      .one ⟨⟨.normal (by not_sets_host) q id ages, IpEvolvedEv.noEnd4 rfl⟩, trivial, .of_no_more (by rw [owed])⟩ (.still rfl)
    refine ⟨s', _, q, run, (ages.snoc (lose q owed) (.still rfl)).idle gave.idle, ?_, six, gave.v6, .inr ⟨⟨_, _, rfl⟩, time, clock⟩⟩
    simpa only [IpEvolvedState.after, IpEvolvedState.passed4, IpEvolvedState.passed6, lost, heard, time, ipAddrOf_eq] using left

#print axioms RoutedAt.arrive_unreachable

end IpLayerTop
