import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressIpClockKept

/-! # The last IPv6 route through one native IP `prepare`

With a static route installed, `prepare` reads the clock first. Everything after
that keeps the static IPv6 routes, the entry and its end exactly. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem liveRoutes6_eq_nil_iff (ip : StackDriven.IpState R MB) :
    liveRoutes6 ip = [] ↔ ip.host.routes6_len = 0#usize := by
  constructor
  · intro none
    have size : ip.host.routes6.val.length = 8 := by simp
    have len := congrArg List.length none
    rw [liveRoutes6, List.length_take, size, List.length_nil] at len
    exact UScalar.eq_of_val_eq (by change ip.host.routes6_len.val = 0; omega)
  · intro zero
    rw [liveRoutes6, zero]
    rfl

private theorem tick_route6Part {h h' : StackIpHost R MB} {now t : U64}
    (run : Host.tick (ipMem R MB) h now = ok (t, h')) : route6Part h' = route6Part h := by
  unfold Host.tick at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run <;> (cases (Library.ok_pair_inj run).2; rfl)

private theorem expire_route6Part {s s' : StackDriven.IpState R MB} {now : U64}
    (run : Ip.expire (ipMem R MB) s now = ok s') : route6Part s'.host = route6Part s.host := by
  have loop : ∀ (n1 : U64) (ip : StackDriven.IpState R MB) (at_ : Usize) res,
      Ip.expire_loop (ipMem R MB) ip n1 at_ = ok res → route6Part res.1 = route6Part ip.host := by
    intro n1
    apply Ip.expire_loop.fixpoint_induct (ipMem R MB) n1
      (motive := fun loop => ∀ ip at_ res, loop ip at_ = ok res → route6Part res.1 = route6Part ip.host)
    · exact Loop.answers_admissible2 _
    · intro loop ih ip at_ res run
      dsimp only at run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨ip1, ended, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        refine (ih ip1 _ res run).trans ?_
        split at ended
        · unfold Ip.end_slot at ended
          obtain ⟨_, _, ended⟩ := Library.bind_ok_inv ended
          obtain ⟨_, _, ended⟩ := Library.bind_ok_inv ended
          obtain ⟨slot, _, ended⟩ := Library.bind_ok_inv ended
          obtain ⟨_, _, ended⟩ := Library.bind_ok_inv ended
          obtain ⟨h1, reported, ended⟩ := Library.bind_ok_inv ended
          obtain ⟨_, _, ended⟩ := Library.bind_ok_inv ended
          cases Library.ok_inj ended
          split at reported
          · cases version : slot.key.version with
            | V4 =>
              rw [version] at reported
              have same := v4_timed_out_keeps_route6 reported
              exact same
            | V6 =>
              rw [version] at reported
              have same := v6_timed_out_keeps_route6 reported
              exact same
          · cases Library.ok_inj reported; rfl
        · cases Library.ok_inj ended; rfl
      · cases Library.ok_inj run; rfl
  unfold Ip.expire at run
  obtain ⟨n1, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨h0, t, t1, i, i1, i2, i3, i4, o, i5⟩, steps, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases Library.ok_inj run
  exact loop n1 s 0#usize _ steps

private theorem ip_prepare_at_callNow {s next : StackDriven.IpState R MB} {tick : U64}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (run : (ipLayer R MB).prepare s tick = ok (header, next)) :
    (ipLayer R MB).prepare s (callNow tick) = ok (header, next) := by
  rw [← run]
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare _ _ _ =
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare _ _ _
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  rw [call_time_eq, call_time_eq, callNow_callNow_eq]

private theorem none_of_no_route {a b : Usize} (none : ¬ ((a ||| b) != 0#usize) = true) : b = 0#usize := by
  have zero : a.val = 0 ∧ b.val = 0 := by simpa using none
  exact UScalar.eq_of_val_eq zero.2

private theorem ip_prepare_route6Part {s next : StackDriven.IpState R MB} {tick : U64}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (run : (ipLayer R MB).prepare s tick = ok (header, next)) :
    ∃ (wake : U64) (base : StackIpHost R MB),
      (if ((s.host.routes4_len ||| s.host.routes6_len) != 0#usize) = true
        then Host.set_now (ipMem R MB) { s.host with want_wake := wake } (callNow tick)
        else ok { s.host with want_wake := wake }) = ok base ∧
      route6Part next.host = route6Part base := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) s tick = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at run
  rw [call_time_eq, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, mask, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj mask
  obtain ⟨base, start, run⟩ := Library.bind_ok_inv run
  refine ⟨_, base, start, ?_⟩
  obtain ⟨fields, waited, run⟩ := Library.bind_ok_inv run
  have afterWait : (fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fields.2.2.2.2.2.2.2.2.2.2.2.2.1, fields.2.2.2.2.2.2.1,
      fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) = route6Part base := by
    split at waited
    · split at waited
      · obtain ⟨⟨_, h1⟩, ticked, waited⟩ := Library.bind_ok_inv waited
        simp only [Std.uncurry_apply_pair] at waited
        cases Library.ok_inj waited
        exact tick_route6Part ticked
      · split at waited
        · obtain ⟨⟨_, h1⟩, ticked, waited⟩ := Library.bind_ok_inv waited
          simp only [Std.uncurry_apply_pair] at waited
          cases Library.ok_inj waited
          exact tick_route6Part ticked
        · cases Library.ok_inj waited; rfl
    · cases Library.ok_inj waited; rfl
  obtain ⟨h1, clocked, run⟩ := Library.bind_ok_inv run
  have same1 : route6Part h1 = route6Part base := by
    rw [IpLayerPmtu.path_mtu_clock_eq] at clocked
    split at clocked
    · obtain ⟨⟨_, _⟩, ticked, clocked⟩ := Library.bind_ok_inv clocked
      simp only [Std.uncurry_apply_pair] at clocked
      cases Library.ok_inj clocked
      exact (tick_route6Part ticked).trans afterWait
    · cases Library.ok_inj clocked; exact afterWait
  obtain ⟨h2, settled, run⟩ := Library.bind_ok_inv run
  have same2 : route6Part h2 = route6Part base := by
    split at settled
    · unfold Host.settle_owed at settled
      obtain ⟨⟨_, _⟩, _, settled⟩ := Library.bind_ok_inv settled
      simp only [Std.uncurry_apply_pair] at settled
      iterate 3 obtain ⟨_, _, settled⟩ := Library.bind_ok_inv settled
      obtain ⟨⟨_, _⟩, _, settled⟩ := Library.bind_ok_inv settled
      simp only [Std.uncurry_apply_pair] at settled
      split at settled
      · obtain ⟨⟨_, _⟩, ticked, settled⟩ := Library.bind_ok_inv settled
        simp only [Std.uncurry_apply_pair] at settled
        cases Library.ok_inj settled
        have same := tick_route6Part ticked
        exact same.trans same1
      · cases Library.ok_inj settled; exact same1
    · cases Library.ok_inj settled; exact same1
  obtain ⟨s1, expired, run⟩ := Library.bind_ok_inv run
  have same3 : route6Part s1.host = route6Part base := by
    split at expired
    · iterate 2 obtain ⟨_, _, expired⟩ := Library.bind_ok_inv expired
      split at expired
      · exact (expire_route6Part expired).trans same2
      · cases Library.ok_inj expired; exact same2
    · cases Library.ok_inj expired; exact same2
  have unblocked : ∀ {s2 : StackDriven.IpState R MB},
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
        (ipMem R MB) s1 = ok s2 → route6Part s2.host = route6Part base := by
    intro s2 clear
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at clear
    cases Library.ok_inj clear; exact same3
  obtain ⟨front, _, run⟩ := Library.bind_ok_inv run
  cases front with
  | none => cases (Library.ok_pair_inj run).2; exact same3
  | some _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases waiting : s1.retry with
    | none =>
      rw [waiting] at run; dsimp only at run
      split at run <;> (cases (Library.ok_pair_inj run).2; exact same3)
    | some pair =>
      rw [waiting] at run
      rcases pair with ⟨_, retry⟩
      dsimp only at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases retry with
        | At _ =>
          dsimp only at run
          split at run
          · obtain ⟨s2, clear, run⟩ := Library.bind_ok_inv run
            cases (Library.ok_pair_inj run).2; exact unblocked clear
          · cases (Library.ok_pair_inj run).2; exact same3
        | OnLowerProgress => cases (Library.ok_pair_inj run).2; exact same3
      · obtain ⟨s2, clear, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2; exact unblocked clear

/-- What one or more calls of IP at the poll clock `tick` leave of the last
IPv6 route, with the clock and the static routes. Without a static IPv6 route
an entry that has ended goes only if a static IPv4 route makes IP read the
clock; nothing then depends on it. -/
structure LastRoute6Settled (tick : U64) (before after : StackDriven.IpState R MB) : Prop where
  routes : after.host.routes6 = before.host.routes6
  count : after.host.routes6_len = before.host.routes6_len
  admitted : after.host.now.val ≤ callTime tick
  clock : liveRoutes6 before ≠ [] → after.host.now.val = callTime tick
  entry : liveRoutes6 before ≠ [] → lastRoute6 after = lastRoute6At tick (lastRoute6 before)
  idle : liveRoutes6 before = [] →
    lastRoute6 after = lastRoute6 before ∨ lastRoute6 after = lastRoute6At tick (lastRoute6 before)

/-- Native IP `prepare`, whether it returns a frame or not. -/
theorem ip_prepare_lastRoute6 {s next : StackDriven.IpState R MB} {tick : U64}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (admitted : s.host.now.val ≤ callTime tick)
    (run : (ipLayer R MB).prepare s tick = ok (header, next)) :
    LastRoute6Settled tick s next := by
  have clocked := ipNative_prepare_last6Fresh admitted run
  have later := ip_prepare_clock_le (bound := (callNow tick).val) (now := callNow tick)
    (ip_prepare_at_callNow run) (by rw [callNow_val]; exact admitted) (le_refl _)
  obtain ⟨_, base, start, same⟩ := ip_prepare_route6Part run
  have live : liveRoutes6 s = [] ↔ s.host.routes6_len = 0#usize := liveRoutes6_eq_nil_iff s
  have kept : base.routes6 = s.host.routes6 ∧ base.routes6_len = s.host.routes6_len ∧
      (s.host.routes6_len ≠ 0#usize → (base.last6, base.last6_until) = lastRoute6At tick (lastRoute6 s)) ∧
      ((base.last6, base.last6_until) = lastRoute6 s ∨
        (base.last6, base.last6_until) = lastRoute6At tick (lastRoute6 s)) := by
    split at start
    · rw [IpLayerHost.set_now_route_cache_eq] at start
      cases Library.ok_inj start
      have entry : (if s.host.last6_until ≤ callNow tick then (0#u128, 0#u128, none) else s.host.last6,
          if s.host.last6_until ≤ callNow tick then core.num.U64.MAX else s.host.last6_until) =
          lastRoute6At tick (lastRoute6 s) := by
        unfold lastRoute6At lastRoute6 noLastRoute6
        split <;> rfl
      exact ⟨rfl, rfl, fun _ => entry, .inr entry⟩
    · rename_i none
      cases Library.ok_inj start
      refine ⟨rfl, rfl, fun some => ?_, .inl rfl⟩
      exact (some (none_of_no_route none)).elim
  simp only [route6Part, Prod.mk.injEq] at same
  obtain ⟨routes, count, entry, until_⟩ := same
  have entryEq : lastRoute6 next = (base.last6, base.last6_until) := Prod.ext entry until_
  have sameLive : liveRoutes6 next = liveRoutes6 s := by
    rw [liveRoutes6, liveRoutes6, routes, count, kept.1, kept.2.1]
  exact {
    routes := routes.trans kept.1
    count := count.trans kept.2.1
    admitted := later.trans (callNow_val tick).le
    clock := fun installed => clocked.2.1 (sameLive ▸ installed)
    entry := fun installed => entryEq.trans (kept.2.2.1 fun zero => installed (live.mpr zero))
    idle := fun _ => entryEq ▸ kept.2.2.2 }

#print axioms liveRoutes6_eq_nil_iff
#print axioms ip_prepare_lastRoute6

end StackGlue.Poll
