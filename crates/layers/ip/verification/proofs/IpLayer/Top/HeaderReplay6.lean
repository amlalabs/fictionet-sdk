import IpLayer.Top.HeaderArguments6
import IpLayer.Top.Admission.Takes
import IpLayer.Top.HeaderReadback
import IpLayer.Top.RoutesClock

/-! # Reoffering an IPv6 request -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {before after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {v w : IpHostView} {tick : U64}

/-- The host takes in the same IPv6 addresses while its routing reading is kept. -/
theorem takes6_kept (routed : v.Routed w)
    (beforeAt : RoutesAt mem before tick) (afterAt : RoutesAt mem after tick)
    (old : IpReads mem before v) (new : IpReads mem after w) (source : U128) :
    w.takes6 source = v.takes6 source := by
  unfold IpAdmissionView.takes6
  rw [beforeAt.select_route6 old, afterAt.select_route6 new]
  rw [show w.toIpAdmissionView = _ from routed]
  rfl

/-- A destination that was not refused is not refused later: routing keeps the loopback setting. -/
private theorem allowed6_kept (routed : v.Routed w) (old : IpAdmissionReads mem before.host v.toIpAdmissionView)
    (new : IpAdmissionReads mem after.host w.toIpAdmissionView)
    {d high16 high8 : U128} (away : ¬ IpEffect.destinationRefused6 before.host.config.loopback d high16 high8) :
    ¬ IpEffect.destinationRefused6 after.host.config.loopback d high16 high8 := by
  rw [← new.config, show w.toIpAdmissionView = _ from routed]
  exact old.config ▸ away

/-- Only an IPv6 request waits in IP: `route6_for` puts it off. -/
theorem header_later {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (waits : Host.header_for mem host request = ok .Later) :
    ∃ d, request.destination = .V6 d ∧
      IpEffect.Route6OutRun mem host request (core.num.U128.from_be_bytes d) (.Err .Later) := by
  cases (IpEffect.header_for_effect mem _ _ _).mp waits with
  | unspecified _ _ _ _ _ _ route | held _ _ _ _ _ _ route =>
    cases route with
    | routed _ _ _ _ _ made =>
      obtain ⟨_, _, made⟩ := IpEffect.header4_run mem made
      cases (IpEffect.header_to_effect _ _ _ _ _).mp made
  | anyIp _ _ _ _ _ _ _ route =>
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp route with
    | routed _ _ _ _ _ made =>
      obtain ⟨_, _, made⟩ := IpEffect.header4_run mem made
      cases (IpEffect.header_to_effect _ _ _ _ _).mp made
  | v6 _ _ made => cases (IpEffect.header_to_effect _ _ _ _ _).mp made
  | v6Refused dest found =>
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
    | refused route => exact ⟨_, dest, (IpEffect.route6_for_effect mem _ _ _ _).mp route⟩

/-- If the route readings and IPv6 address tests are kept, a request that IP put off waits on reoffer. -/
theorem RoutedInv.reoffer_later
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 after q)
    (old : IpReads mem before v) (new : IpReads mem after w)
    (beforeAt : RoutesAt mem before tick) (afterAt : RoutesAt mem after tick)
    (routed : v.Routed w) (tests : after.host.six = before.host.six)
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (oldAdmission : IpAdmissionReads mem before.host v.toIpAdmissionView)
    (first : Host.header_for mem before.host request = ok .Later) :
    Host.header_for mem after.host request = ok .Later := by
  obtain ⟨d, dest, route⟩ := header_later first
  cases route with
  | @checked s _ _ _ _ source plain scope top away first allowed pick =>
    cases pick with
    | lookup named _ lookup =>
      cases lookup with
      | later held ours test =>
        have heldView := Library.ok_inj ((oldAdmission.holds6_run _).symm.trans held)
        have oursView := Library.ok_inj ((oldAdmission.takes6_run _).symm.trans ours)
        have holds : w.holds6 (core.num.U128.from_be_bytes s) = false := by
          rw [show w.toIpAdmissionView = _ from routed]
          exact heldView
        have take := (takes6_kept routed beforeAt afterAt old new _).trans oursView
        have cold : IpEffect.cachedHop6 after.host (core.num.U128.from_be_bytes s) (core.num.U128.from_be_bytes d) = none := by
          cases cached : IpEffect.cachedHop6 after.host (core.num.U128.from_be_bytes s) (core.num.U128.from_be_bytes d) with
          | none => rfl
          | some hop =>
            obtain ⟨row, _⟩ := IpEffect.cachedHop6_hit cached
            have yes := (inv.routeCache.last6_valid _ _ hop row).1
            rw [← (inv.reads6 new).2.1] at yes
            exact Bool.noConfusion (holds.symm.trans yes)
        have native := inv.admission_reads new
        exact (IpEffect.header_for_effect mem _ _ _).2 (.v6Refused dest
          ((IpEffect.hop6_for_effect mem _ _ _ _).2 (.refused
            ((IpEffect.route6_for_effect mem _ _ _ _).2 (.checked source plain scope top
              (allowed6_kept routed oldAdmission native away) first allowed
              (.lookup named cold (.later ((native.holds6_run _).trans (congrArg ok holds))
                ((native.takes6_run _).trans (congrArg ok take)) (tests.symm ▸ test))))))))

private theorem route6_reoffers
    {c c' : Config} {e4 e4' : List Cidr4} {e6 e6' : Addresses6}
    {r4 r4' : List routes.Route4} {r6 r6' : List routes.Route6} {g4 g4' : List U32} {g6 g6' : List U128}
    {q q' : Whole.State}
    (oldInv : RoutedInv mem c e4 e6 r4 r6 g4 g6 before q)
    (newInv : RoutedInv mem c' e4' e6' r4' r6' g4' g6' after q')
    (old : IpReads mem before v) (new : IpReads mem after w)
    (oldAt : RoutesAt mem before tick) (newAt : RoutesAt mem after tick) (routed : v.Routed w)
    {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {d : U128} {a : fictionet_core.addresses.Address}
    (route : Host.route6_for mem before.host rq d = ok (.Ok (some a)))
    (hop : (w.nextHop6 after.host.now d).isSome = true) :
    ∃ next, Host.route6_for mem after.host rq d = ok (.Ok (some next)) := by
  have admission := newInv.admission_reads new
  obtain ⟨hop, is⟩ := Option.isSome_iff_exists.mp hop
  have table := admission.six.next_hop6_run d after.host.now
  rw [is] at table
  have cached_or_table (src : U128) (nonzero : src ≠ 0#u128)
      (allowed : w.holds6 src = true ∨ w.takes6 src = true) :
      ∃ next, IpEffect.Pick6 mem after.host rq src d (.Ok (some next)) := by
    cases cached : IpEffect.cachedHop6 after.host src d with
    | some next =>
      exact ⟨.V6 (core.num.U128.to_be_bytes next), .cached nonzero cached (by simp [fictionet_core.addresses.Address.v6, lift, Std.bind_ok])⟩
    | none =>
      refine ⟨.V6 (core.num.U128.to_be_bytes hop), .lookup nonzero cached ?_⟩
      cases held : w.holds6 src with
      | true => exact .held ((admission.holds6_run src).trans (congrArg ok held)) table
      | false =>
        simp only [held, Bool.false_eq_true, false_or] at allowed
        exact .anyIp ((admission.holds6_run src).trans (congrArg ok held))
          ((admission.takes6_run src).trans (congrArg ok allowed)) table
  cases (IpEffect.route6_for_effect mem _ _ _ _).1 route with
  | @checked s _ _ _ _ source plain scope top away first allowed pick =>
    let src := core.num.U128.from_be_bytes s
    have held (fact : v.holds6 src = true) : w.holds6 src = true := by
      rw [show w.toIpAdmissionView = _ from routed]
      exact fact
    have picked : ∃ next, IpEffect.Pick6 mem after.host rq src d (.Ok (some next)) := by
      cases pick with
      | unspecified zero init _ => exact ⟨_, .unspecified zero init table⟩
      | cached named hit _ =>
        obtain ⟨row, _⟩ := IpEffect.cachedHop6_hit hit
        have owns := (oldInv.routeCache.last6_valid _ _ _ row).1
        rw [← (oldInv.reads6 old).2.1] at owns
        exact cached_or_table src named (.inl (held owns))
      | lookup named _ picked =>
        have oldAdmission := oldInv.admission_reads old
        cases picked with
        | held owns _ =>
          exact cached_or_table src named (.inl (held (Library.ok_inj ((oldAdmission.holds6_run _).symm.trans owns))))
        | anyIp _ owns _ =>
          exact cached_or_table src named (.inr ((takes6_kept routed oldAt newAt old new src).trans
            (Library.ok_inj ((oldAdmission.takes6_run _).symm.trans owns))))
    obtain ⟨next, picked⟩ := picked
    exact ⟨next, (IpEffect.route6_for_effect mem _ _ _ _).mpr (.checked source plain scope top
      (allowed6_kept routed (oldInv.admission_reads old) admission away) first allowed picked)⟩

/-- While routing is kept, a short IPv6 request that got a header gets that header again, including under any-IP. -/
theorem RoutedInv.reoffer_ready6
    {c c' : Config} {e4 e4' : List Cidr4} {e6 e6' : Addresses6}
    {r4 r4' : List routes.Route4} {r6 r6' : List routes.Route6} {g4 g4' : List U32} {g6 g6' : List U128}
    {q q' : Whole.State}
    (oldInv : RoutedInv mem c e4 e6 r4 r6 g4 g6 before q)
    (newInv : RoutedInv mem c' e4' e6' r4' r6' g4' g6' after q')
    (old : IpReads mem before v) (new : IpReads mem after w)
    (oldAt : RoutesAt mem before tick) (newAt : RoutesAt mem after tick) (routed : v.Routed w)
    (aged : q'.aged = after.host.now.val) (floor : KeepsFloor4 c'.mtu.val q'.pmtu4)
    {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} (fits : rq.payload.val + 40 ≤ min c'.mtu.val 1280)
    {s d : Std.Array U8 16#usize} (source : rq.source = .V6 s) (dest : rq.destination = .V6 d)
    {head answer} (first : Host.header_for mem before.host rq = ok (.Now head))
    (again : Host.header_for mem after.host rq = ok answer) :
    answer = .Now head := by
  let dst := core.num.U128.from_be_bytes d
  have same : w.nextHop6 after.host.now dst = v.nextHop6 before.host.now dst := by
    rw [newAt.next_hop6 new, oldAt.next_hop6 old, show w.toIpAdmissionView = _ from routed]
    rfl
  have oldHop := (oldInv.header_now_hop6 old source dest first).1
  obtain ⟨hop, isHop, to_⟩ := oldHop
  by_cases oversize : ∃ most, answer = .Never (.TooLarge most)
  · obtain ⟨most, rfl⟩ := oversize
    have small := newInv.header_most aged floor again
    unfold OverMost at small
    rw [dest] at small
    omega
  have found : ∃ next, Host.route6_for mem before.host rq dst = ok (.Ok (some next)) := by
    cases (IpEffect.header_for_effect mem _ _ _).mp first with
    | unspecified there | held there | anyIp there => cases dest.symm.trans there
    | v6 there routes made =>
      cases dest.symm.trans there
      cases (IpEffect.header_to_effect _ _ _ _ _).mp made with
      | now =>
        cases (IpEffect.hop6_for_effect mem _ _ _ _).mp routes with
        | fits route => exact ⟨_, route⟩
    | v6Refused there refused =>
      cases (IpEffect.hop6_for_effect mem _ _ _ _).mp refused with
      | refused route =>
        cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
        | checked _ _ _ _ _ _ _ pick =>
          cases pick with
          | lookup _ _ lookup =>
            cases lookup with
            | later _ _ wait => split at wait <;> cases wait
  obtain ⟨_, oldRoute⟩ := found
  obtain ⟨_, newRoute⟩ := route6_reoffers oldInv newInv old new oldAt newAt routed oldRoute (by rw [same, isHop]; rfl)
  have ready : ∃ next, answer = .Now next := by
    cases (IpEffect.header_for_effect mem _ _ _).mp again with
    | mixed there | zeroTtl there | unspecifiedRefused there | unspecified there | held there | anyIp there
    | unowned there => cases dest.symm.trans there
    | v6 there routes made =>
      cases dest.symm.trans there
      cases (IpEffect.hop6_for_effect mem _ _ _ _).mp routes with
      | noHop route => cases Library.ok_inj (newRoute.symm.trans route)
      | fits _ =>
        cases (IpEffect.header_to_effect _ _ _ _ _).mp made with
        | tooLarge => exact (oversize ⟨_, rfl⟩).elim
        | now => exact ⟨_, rfl⟩
    | v6Refused there refused =>
      cases dest.symm.trans there
      cases (IpEffect.hop6_for_effect mem _ _ _ _).mp refused with
      | refused route => cases Library.ok_inj (newRoute.symm.trans route)
      | tooLarge => exact (oversize ⟨_, rfl⟩).elim
  obtain ⟨next, rfl⟩ := ready
  obtain ⟨hop', isHop', toNext⟩ := (newInv.header_now_hop6 new source dest again).1
  rw [same, isHop] at isHop'
  cases Option.some.inj isHop'
  exact congrArg _ (ready_header_eq first again (to_.trans toNext.symm)).symm

#print axioms RoutedInv.reoffer_later
#print axioms RoutedInv.reoffer_ready6

end IpLayerTop
