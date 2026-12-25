import StackProofs.Top.Glue.IpWrapReading
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressIpClock
import StackProofs.Top.Glue.PollTcpSentIpWrapFields
import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4HeaderReplay
import IpLayer.Top.SetNow

/-! # What one native IP wrap writes to the last IPv6 route -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem wrap_not_v6_entry {s next : StackDriven.IpState R MB} {now : U64}
    {request : IpSend U32 Unit} {out out' : Slice U8}
    (other : ∀ a b, request.source = .V6 a → request.destination ≠ .V6 b)
    (run : (ipLayer R MB).wrap s now request out = ok (next, out')) :
    lastRoute6 next = lastRoute6 s := by
  have mixed : (∀ a b, request.source = .V4 a → request.destination ≠ .V4 b) →
      lastRoute6 next = lastRoute6 s := by
    intro mixed
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      (ipMem R MB) s now request out = _ at run
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at run
    iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases source : request.source with
    | V4 a =>
      cases destination : request.destination with
      | V4 b => exact (mixed a b source destination).elim
      | V6 b =>
        simp only [source, destination] at run
        cases (Library.ok_pair_inj run).1; rfl
    | V6 a =>
      cases destination : request.destination with
      | V6 b => exact (other a b source destination).elim
      | V4 b =>
        simp only [source, destination] at run
        cases (Library.ok_pair_inj run).1; rfl
  by_cases four : ∃ a b, request.source = .V4 a ∧ request.destination = .V4 b
  · obtain ⟨_, _, source, _⟩ := four
    obtain ⟨entry, until_⟩ := ip_wrap4_keeps_last6 source run
    exact Prod.ext entry until_
  · exact mixed fun a b source destination => four ⟨a, b, source, destination⟩

/-- A wrap that is not between two IPv6 addresses keeps the entry and the
static routes, and moves the clock to the call time. The returned state is
fresh exactly when the kept entry lasts to that time: an entry that does not
stays in the state, ended. -/
theorem ip_wrap_not_v6_lastRoute6 {s next : StackDriven.IpState R MB} {now : U64}
    {request : IpSend U32 Unit} {out out' : Slice U8}
    (admitted : s.host.now.val ≤ callTime now)
    (other : ∀ a b, request.source = .V6 a → request.destination ≠ .V6 b)
    (run : (ipLayer R MB).wrap s now request out = ok (next, out')) :
    lastRoute6 next = lastRoute6 s ∧ liveRoutes6 next = liveRoutes6 s ∧
      next.host.now.val = callTime now ∧
      (Last6Fresh (liveRoutes6 next) next ↔
        (liveRoutes6 s ≠ [] → LastRoute6Lasts now (lastRoute6 s))) := by
  have fields := ip_wrap_fields_preserved run
  have tick : (callNow now).val = callTime now := callNow_val now
  have clock : next.host.now.val = callTime now := by
    rw [fields.now_eq, core.cmp.impls.OrdU64.max_val, tick]
    exact Nat.max_eq_left admitted
  have routes : liveRoutes6 next = liveRoutes6 s := by
    rw [liveRoutes6, liveRoutes6, fields.routes6, fields.routes6_len]
  have entry : lastRoute6 next = lastRoute6 s := wrap_not_v6_entry other run
  refine ⟨entry, routes, clock, ?_⟩
  obtain ⟨last, until_⟩ := Prod.mk.inj entry
  unfold Last6Fresh LastRoute6Lasts
  rw [routes, clock, last, until_]
  exact forall_congr' fun _ => ⟨fun lasts => or_iff_not_imp_left.mpr lasts, fun lasts => lasts.resolve_left⟩

/-- Native `wrap6` on a host whose entry lasts past its clock. -/
private theorem wrap6_lastRoute6 {host last : StackIpHost R MB} {tos protocol hops : U8}
    {sa da : Array U8 16#usize} {out out' : Slice U8}
    (more : host.routes6_len > 0#usize) (lasts : ¬ host.now ≥ host.last6_until)
    (run : wrap6 (ipMem R MB) host tos protocol hops sa da out = ok (last, out')) :
    let src := core.num.U128.from_be_bytes sa
    let dst := core.num.U128.from_be_bytes da
    last.now = host.now ∧
      if host.last6.1 = src ∧ host.last6.2.1 = dst
      then (last.last6, last.last6_until) = (host.last6, host.last6_until)
      else ∃ hop, Host.next_hop6_v6 (ipMem R MB) last src dst = ok hop ∧
        last.last6 = (src, dst, hop) ∧
        routes.earliest_expiry6 last.routes6.to_slice last.routes6_len last.now =
          ok last.last6_until := by
  unfold wrap6 at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s1, d1, hop1, until1⟩, chosen, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).1
  refine ⟨rfl, ?_⟩
  have fresh (found : (do
      let hop ← Host.next_hop6_v6 (ipMem R MB) host (core.num.U128.from_be_bytes sa)
        (core.num.U128.from_be_bytes da)
      let ends ← if host.routes6_len > 0#usize then do
          let table ← (ipMem R MB).coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6
          routes.earliest_expiry6 table host.routes6_len host.now
        else ok host.last6_until
      ok (core.num.U128.from_be_bytes sa, core.num.U128.from_be_bytes da, hop, ends)) =
        ok (s1, d1, hop1, until1)) :
      s1 = core.num.U128.from_be_bytes sa ∧ d1 = core.num.U128.from_be_bytes da ∧
      Host.next_hop6_v6 (ipMem R MB) host (core.num.U128.from_be_bytes sa)
        (core.num.U128.from_be_bytes da) = ok hop1 ∧
      routes.earliest_expiry6 host.routes6.to_slice host.routes6_len host.now = ok until1 := by
    obtain ⟨hop, looked, found⟩ := Library.bind_ok_inv found
    obtain ⟨ends, expiry, found⟩ := Library.bind_ok_inv found
    rw [ite_eq_left more] at expiry
    have table : (ipMem R MB).coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 =
      ok host.routes6.to_slice := rfl
    rw [table, bind_ok] at expiry
    simp only [ok.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl, rfl, rfl⟩ := found
    exact ⟨rfl, rfl, looked, expiry⟩
  have write (found : s1 = core.num.U128.from_be_bytes sa ∧ d1 = core.num.U128.from_be_bytes da ∧
      Host.next_hop6_v6 (ipMem R MB) host (core.num.U128.from_be_bytes sa)
        (core.num.U128.from_be_bytes da) = ok hop1 ∧
      routes.earliest_expiry6 host.routes6.to_slice host.routes6_len host.now = ok until1) :
      ∃ hop, Host.next_hop6_v6 (ipMem R MB)
          { host with last6 := (s1, d1, hop1), last6_until := until1 }
          (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da) = ok hop ∧
        (s1, d1, hop1) = (core.num.U128.from_be_bytes sa, core.num.U128.from_be_bytes da, hop) ∧
        routes.earliest_expiry6 host.routes6.to_slice host.routes6_len host.now = ok until1 := by
    obtain ⟨rfl, rfl, looked, expiry⟩ := found
    exact ⟨hop1, looked, rfl, expiry⟩
  by_cases sameSource : host.last6.1 = core.num.U128.from_be_bytes sa
  · by_cases sameDestination : host.last6.2.1 = core.num.U128.from_be_bytes da
    · rw [ite_eq_left ⟨sameSource, sameDestination⟩]
      have used : (host.routes6_len != 0#usize) = true := by
        simpa using (ne_of_gt more)
      simp only [sameSource, sameDestination, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        used, lasts, ok.injEq, Prod.mk.injEq] at chosen
      obtain ⟨rfl, rfl, rfl, rfl⟩ := chosen
      rw [← sameSource, ← sameDestination]
    · rw [ite_eq_right fun both => sameDestination both.2]
      simp only [sameSource, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
        sameDestination, not_false_eq_true] at chosen
      exact write (fresh chosen)
  · rw [ite_eq_right fun both => sameSource both.1]
    simp only [bne_iff_ne, ne_eq, sameSource, not_false_eq_true, ↓reduceIte] at chosen
    exact write (fresh chosen)

/-- A wrap between two IPv6 addresses with a static route installed keeps the
entry if it is for this pair and lasts. Otherwise it writes this pair, the
native next hop at the call time, and the earliest end of a live route. -/
theorem ip_wrap_v6_lastRoute6 {s next : StackDriven.IpState R MB} {now : U64}
    {request : IpSend U32 Unit} {sa da : Array U8 16#usize} {out out' : Slice U8}
    (installed : liveRoutes6 s ≠ []) (admitted : s.host.now.val ≤ callTime now)
    (source : request.source = .V6 sa) (destination : request.destination = .V6 da)
    (run : (ipLayer R MB).wrap s now request out = ok (next, out')) :
    let src := core.num.U128.from_be_bytes sa
    let dst := core.num.U128.from_be_bytes da
    liveRoutes6 next = liveRoutes6 s ∧ next.host.now.val = callTime now ∧
      if (lastRoute6At now (lastRoute6 s)).1.1 = src ∧
          (lastRoute6At now (lastRoute6 s)).1.2.1 = dst
      then lastRoute6 next = lastRoute6At now (lastRoute6 s)
      else ∃ hop, Host.next_hop6_v6 (ipMem R MB) next.host src dst = ok hop ∧
        next.host.last6 = (src, dst, hop) ∧
        routes.earliest_expiry6 next.host.routes6.to_slice next.host.routes6_len next.host.now =
          ok next.host.last6_until := by
  have fields := ip_wrap_fields_preserved run
  have live : liveRoutes6 next = liveRoutes6 s := by
    rw [liveRoutes6, liveRoutes6, fields.routes6, fields.routes6_len]
  have count : s.host.routes6_len ≠ 0#usize := fun zero =>
    installed (by rw [liveRoutes6, zero]; rfl)
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    (ipMem R MB) s now request out = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at run
  rw [call_time_eq, bind_ok] at run
  obtain ⟨moved, pick, run⟩ := Library.bind_ok_inv run
  rw [IpLayerHost.later_clock_of_le (by rw [callNow_val]; exact admitted)] at pick
  cases Library.ok_inj pick
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, source, destination] at run
  obtain ⟨host, set, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨last, _⟩, wrapped, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases (Library.ok_pair_inj run).1
  have used : (s.host.routes6_len != 0#usize) = true := by simpa using count
  rw [ite_eq_left used, IpLayerHost.set_now_route_cache_eq_of_le (ipMem R MB) _ _
    (le_of_eq (by rw [callNow_callNow_eq])), callNow_callNow_eq] at set
  have reached := Library.ok_inj set
  have clock : host.now = callNow now := by rw [← reached]
  have entry : (host.last6, host.last6_until) = lastRoute6At now (lastRoute6 s) := by
    rw [← reached]
    unfold lastRoute6At lastRoute6 noLastRoute6
    dsimp only
    split <;> rfl
  have lasts : ¬ host.now ≥ host.last6_until := by
    rw [clock, ← reached]
    dsimp only
    split
    · exact not_le_of_gt (callNow_lt_u64_max now)
    · assumption
  have more : host.routes6_len > 0#usize := by
    have same : host.routes6_len = s.host.routes6_len := by rw [← reached]
    rw [same]
    exact Nat.pos_of_ne_zero fun zero => count (UScalar.eq_of_val_eq zero)
  rw [← entry]
  obtain ⟨time, written⟩ := wrap6_lastRoute6 more lasts wrapped
  exact ⟨live, by rw [time, clock]; exact callNow_val now, written⟩

#print axioms ip_wrap_not_v6_lastRoute6
#print axioms ip_wrap_v6_lastRoute6

end StackGlue.Poll
