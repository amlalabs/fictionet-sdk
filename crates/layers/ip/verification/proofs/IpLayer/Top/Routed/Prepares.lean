import IpLayer.Lemmas.Queue.Front
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.Readied
import IpLayer.Top.Routed.RoomFits
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Lemmas.Prepare
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.PathMtuClock

/-! # What `prepare` does, on a host with any static routes

`RoutedAt.prepares`: `prepare` returns, and by events of the rules at the time of the call the learned path MTUs age,
the first messages owed that no longer fit their paths are dropped, and the reassemblies whose time has come end. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerFrontFitting IpLayerReassemble IpLayerId4 Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `prepare` at the time `call` left when it answered `o`. -/
structure Prepared (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (call : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState)
    (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))) (es : List IpNativeRoutedEv)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st' : IpEvolvedState) : Prop
    extends Readied mem c₀ h call s st es s' st' where
  /-- No reassembly that is due stays. -/
  none_due : ∀ e ∈ st'.q.reasm, call.val < e.2.deadline
  /-- A message whose path still takes it stays owed. -/
  left : LeftOwed mem s.host call → st'.q.owed ≠ []
  /-- The first message owed fits its path. -/
  fits : ∀ f rest, st'.q.owed = f :: rest → FitsPath6 mem s'.host f ∨ f.bytes.length ≤ 1280
  /-- What was learned about IPv6 paths is as old as the call. -/
  aged : s'.host.has_pmtu6 = true → s'.host.now = call
  /-- It offers a packet only when one is owed, -/
  offers : IpEffect.OwesNone s'.host → o = none
  /-- and keeps one back only for what the layer below put off at this time, or until a later one. -/
  waits : o = none → ¬ IpEffect.OwesNone s'.host → (s'.deferred_at = s.deferred_at ∧ s'.retry = s.retry) ∧
    (s.retry = none ∧ s.deferred_at = call ∨
      ∃ hop retry, s.retry = some (hop, retry) ∧ ∀ until_, retry = .At until_ → call.val < until_.val)

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config} {h : Hosted} {now : U64}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

private theorem callNow_call : callNow (callNow now) = callNow now :=
  UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)

section Stages

variable {call : U64} (at_ : RoutedAt mem c₀ h s st) (is : call.val = max (callNow now).val s.host.now.val)
include at_ is

/-- With static routes the clock goes on, and the next hops whose time has come are forgotten. -/
private theorem RoutedAt.prepare_routes :
    ∃ host, (if (s.host.routes4_len ||| s.host.routes6_len) != 0#usize then Host.set_now mem s.host (callNow now)
        else ok s.host) = ok host ∧ Readied mem c₀ h call s st [] { s with host } st ∧
      (LeftOwed mem host (callNow now) ↔ LeftOwed mem s.host (callNow now)) := by
  split
  · have run := set_now_route_cache_eq mem s.host (callNow now)
    have value := (set_now_now_val _ _ _ _ run).trans (show _ = call.val by rw [callNow_call, is, Nat.max_comm])
    exact ⟨_, run, .still (at_.set_now run) (hostIds_idle rfl ((Nat.le_max_right ..).trans_eq (is.symm.trans value.symm))) rfl
      (.inr (UScalar.eq_of_val_eq value)),
      LeftOwed.same rfl (by omega)⟩
  · exact ⟨_, rfl, .still at_ (.refl _) rfl (.inl rfl), .rfl⟩

/-- With a learned path MTU the clock goes on, and those whose time has come are forgotten. -/
private theorem RoutedAt.prepare_paths :
    ∃ host es st1, Host.path_mtu_clock mem s.host (callNow now) = ok host ∧
      Readied mem c₀ h call s st es { s with host } st1 ∧
      (LeftOwed mem host (callNow now) ↔ LeftOwed mem s.host (callNow now)) ∧
      (host.has_pmtu6 = true → call.val ≤ host.now.val) := by
  rw [IpLayerPmtu.path_mtu_clock_eq]
  split
  · obtain ⟨eff, host, tick⟩ := host_tick_val mem s.host (callNow now)
    obtain ⟨at_, rfl, value⟩ := at_.ticked tick.run
    obtain rfl : eff = call := UScalar.eq_of_val_eq (by rw [value, callNow_call, is])
    obtain ⟨e, q, step, ids, between, at_, same⟩ := at_.ages
    exact ⟨{ s.host with now := eff }, [e], _, by rw [tick.run, bind_ok]; rfl, {
      run := (CountedRun.one step (ids _)).after (hostIds_idle rfl (show s.host.now.val ≤ eff.val by omega))
      between := by simpa using between
      at_, work := by rw [same]; exact le_rfl, rest := by rw [same], redirect := rfl, clock := .inr rfl, moved := fun _ => rfl },
      LeftOwed.same rfl (by dsimp only; omega), fun _ => le_rfl⟩
  · rename_i none_
    exact ⟨_, [], st, rfl, .still at_ (.refl _) rfl (.inl rfl), .rfl, fun some_ => by simp [some_] at none_⟩

/-- `settle_owed` drops the first messages owed that no longer fit their paths. -/
theorem RoutedAt.readies_owed (learned : s.host.has_pmtu6 = true → call.val ≤ s.host.now.val) :
    ∃ host es st1, Host.settle_owed mem s.host (callNow now) = ok host ∧
      Readied mem c₀ h call s st es { s with host } st1 ∧
      (LeftOwed mem s.host (callNow now) → st1.q.owed ≠ []) ∧
      (∀ f rest, st1.q.owed = f :: rest → FitsPath6 mem host f) ∧
      (host.has_pmtu6 = true → call.val ≤ host.now.val) := by
  obtain ⟨host, left, before, run, drops, between, suffix, settled, redirect, idle, -, still, same, clock, fits⟩ :=
    at_.settles (callNow now) call.val
  have kept (some_ : LeftOwed mem s.host (callNow now)) : left ≠ [] := fun none_ =>
    (still.mpr some_).ne' (settled.inv.owed.nil_iff.mp none_)
  rw [callNow_call, ← is] at clock
  exact ⟨host, before, _, run, {
    run := drops, between, at_ := settled, work := Nat.add_le_add_left suffix.length_le _, rest := rfl, redirect
    clock := clock.imp And.right fun late => UScalar.eq_of_val_eq late
    moved := fun some_ => clock.elim (fun same => (some_ same.1).elim) fun late => UScalar.eq_of_val_eq late }, kept,
    fits fun some_ => (by omega : (callNow now).val ≤ call.val).trans (learned some_),
    fun some_ => (learned (by rw [same] at some_; exact some_)).trans idle.now⟩

/-- `prepare` asks for it only while a message is owed. -/
private theorem RoutedAt.prepare_owed (learned : s.host.has_pmtu6 = true → call.val ≤ s.host.now.val) :
    ∃ host es st1, (if s.host.icmp.len != 0#usize then Host.settle_owed mem s.host (callNow now) else ok s.host) =
        ok host ∧
      Readied mem c₀ h call s st es { s with host } st1 ∧
      (LeftOwed mem s.host (callNow now) → st1.q.owed ≠ []) ∧
      (∀ f rest, st1.q.owed = f :: rest → FitsPath6 mem host f) ∧
      (host.has_pmtu6 = true → call.val ≤ host.now.val) := by
  have settled := at_.readies_owed is learned
  split
  · exact settled
  · rename_i none_
    have none_ : st.q.owed = [] := at_.inv.owed.nil_iff.mpr (by simpa using none_)
    obtain ⟨_, _, _, _, ready, kept, _⟩ := settled
    refine ⟨s.host, [], st, rfl, .still at_ (.refl _) rfl (.inl rfl), fun some_ => (kept some_ ?_).elim, by simp [none_], learned⟩
    have := ready.work
    rw [none_] at this
    exact List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_add_le_add_left this))

/-- The reassemblies whose time has come end. -/
private theorem RoutedAt.prepare_ends (learned : s.host.has_pmtu6 = true → call.val ≤ s.host.now.val)
    (fits : ∀ f rest, st.q.owed = f :: rest → FitsPath6 mem s.host f) :
    ∃ s1 es st1,
      (if s.reasm.earliest != core.num.U64.MAX then do
        let eff ← if callNow now > s.host.now then ok (callNow now) else ok s.host.now
        let wake ← reasm.Reassembly.wake mem s.reasm
        if wake <= eff then Ip.expire mem s eff else ok s
      else ok s) = ok s1 ∧
      Readied mem c₀ h call s st es s1 st1 ∧ s1.deferred_at = s.deferred_at ∧ s1.retry = s.retry ∧
      (∀ e ∈ st1.q.reasm, call.val < e.2.deadline) ∧ (st.q.owed ≠ [] → st1.q.owed ≠ []) ∧
      (s1.host.has_pmtu6 = true → call.val ≤ s1.host.now.val) ∧
      ∀ f rest, st1.q.owed = f :: rest → FitsPath6 mem s1.host f ∨ f.bytes.length ≤ 1280 := by
  have still (later : call.val < s.reasm.earliest.val) :
      ∃ s1 es st1, (ok s : Result (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) = ok s1 ∧
        Readied mem c₀ h call s st es s1 st1 ∧ s1.deferred_at = s.deferred_at ∧ s1.retry = s.retry ∧
        (∀ e ∈ st1.q.reasm, call.val < e.2.deadline) ∧ (st.q.owed ≠ [] → st1.q.owed ≠ []) ∧
        (s1.host.has_pmtu6 = true → call.val ≤ s1.host.now.val) ∧
        ∀ f rest, st1.q.owed = f :: rest → FitsPath6 mem s1.host f ∨ f.bytes.length ≤ 1280 := by
    obtain ⟨_, table⟩ := at_.inv.reasm
    exact ⟨s, [], st, rfl, .still at_ (.refl _) rfl (.inl rfl), rfl, rfl,
      fun e member => later.trans_le (table.earliest_le e member).1, id, fun some_ => learned some_,
      fun f rest first => .inl (fits f rest first)⟩
  have clock : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now : Result U64) =
      ok call := by
    split
    · rename_i later; exact congrArg ok (UScalar.eq_of_val_eq (by have : s.host.now.val < (callNow now).val := later; omega))
    · rename_i late; exact congrArg ok (UScalar.eq_of_val_eq (by have := Nat.le_of_not_lt late; omega))
  have below := at_.inv.nowBelowMax
  have same : callNow call = call := UScalar.eq_of_val_eq (by rw [callNow_val, is, callNow_val]; omega)
  split
  · rw [clock, bind_ok, show reasm.Reassembly.wake mem s.reasm = ok s.reasm.earliest from rfl, bind_ok]
    split
    · obtain ⟨s1, es, st1, run, ended⟩ := expire_routed (clock := call) at_ call (by rw [same]; omega)
      have ready := ended.readied
      obtain ⟨more, owed, short⟩ := ended.owed
      refine ⟨s1, es, st1, run, ready, ended.deferral.1, ended.deferral.2, ended.none_due,
        fun some_ none_ => some_ (List.append_eq_nil_iff.mp (owed ▸ none_)).1, ?_, fun f rest first => by
          rw [owed] at first
          cases kept : st.q.owed with
          | nil => exact .inr (short f (by simp [show more = f :: rest by simpa [kept] using first]))
          | cons f' _ =>
            obtain ⟨rfl, -⟩ : f' = f ∧ _ := by simpa [kept] using first
            exact .inl ((fits f' _ kept).same (congrArg paths6 ended.host :) fun some_ => ready.clock.elim id fun late =>
              late.trans (UScalar.eq_of_val_eq ((learned some_).antisymm (by omega))))⟩
      intro some_
      rcases ready.clock with same | late
      · rw [same]; exact learned (by rw [ended.host] at some_; exact some_)
      · rw [late]
    · rename_i later
      exact still (Nat.lt_of_not_le later)
  · rename_i never
    exact still (by
      have never : s.reasm.earliest = core.num.U64.MAX := by simpa only [bne_iff_ne, ne_eq, not_not] using never
      rw [never, u64_max_val, is, callNow_val]; omega)

end Stages

/-- **What `prepare` does** at `call`, the later of its time and IP's clock. -/
theorem RoutedAt.prepares (at_ : RoutedAt mem c₀ h s st) {call : U64} (is : call.val = max (callNow now).val s.host.now.val) :
    ∃ o s' es st', Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now = ok (o, s') ∧
      Prepared mem c₀ h call s st o es s' st' := by
  obtain ⟨want, woken⟩ := IpLayerExpire.prepare_want_wake_spec s.host.want_wake (callNow now) s.host.now
  have owes : LeftOwed mem s.host call ↔ LeftOwed mem s.host (callNow now) := by
    unfold LeftOwed
    rw [show core.cmp.impls.OrdU64.max call s.host.now = core.cmp.impls.OrdU64.max (callNow now) s.host.now from
      UScalar.eq_of_val_eq (by simp only [core.cmp.impls.OrdU64.max_val]; omega)]
  have asked : Readied mem c₀ h call s st [] { s with host := { s.host with want_wake := want } } st :=
    .still (at_.with_host (left := st.q.owed) (routedInv_frame at_.inv [.wantWake] [] (by ip_frame_same)
      (by ip_frame_same) (by routed_frame_rest)) rfl) (hostIds_idle rfl le_rfl) rfl (.inl rfl)
  obtain ⟨h0, run0, ready0, left0⟩ := asked.at_.prepare_routes (now := now) is
  have ready0 := asked.trans ready0
  obtain ⟨h1, es1, st1, run1, ready1, left1, learned⟩ := ready0.at_.prepare_paths (now := now) (ready0.later is)
  have ready1 := ready0.trans ready1
  obtain ⟨h2, es2, st2, run2, ready2, left2, fits, learned⟩ := ready1.at_.prepare_owed (now := now)
      (ready1.later is) learned
  have ready2 := ready1.trans ready2
  obtain ⟨s3, es3, st3, run3, ready3, deferred, retry, none_due, stay, aged, fits⟩ :=
    ready2.at_.prepare_ends (now := now) (ready2.later is) learned fits
  have ready := ready2.trans ready3
  obtain ⟨front, read, empty⟩ := ready.at_.inv.owed.front
  have leaves {o next} (same : next = s3 ∨ next = { s3 with deferred_at := core.num.U64.MAX, retry := none })
      (offers : front = none → o = none)
      (waits : o = none → front ≠ none → next = s3 ∧ (s3.retry = none ∧ s3.deferred_at = call ∨
        ∃ hop retry, s3.retry = some (hop, retry) ∧ ∀ until_, retry = .At until_ → call.val < until_.val)) :
      ∃ o' s' es st', (ok (o, next) : Result _) = ok (o', s') ∧ Prepared mem c₀ h call s st o' es s' st' :=
    ⟨o, next, _, st3, rfl, {
      toReadied := by
        rcases same with rfl | rfl
        · exact ready
        · have cleared := routedInv_frame (s' := { s3 with deferred_at := core.num.U64.MAX, retry := none }) ready.at_.inv
            [.deferredAt] [] (by ip_frame_same) (by ip_frame_same) (by routed_frame_rest)
          exact { ready with at_ := { ready.at_ with inv := cleared } }
      none_due
      left := fun some_ => stay (left2 (left1.mpr (left0.mpr ((LeftOwed.same rfl rfl).mpr (owes.mp some_)))))
      fits := by rcases same with rfl | rfl <;> exact fits
      aged := fun some_ => UScalar.eq_of_val_eq (by
        rcases same with rfl | rfl <;> exact (ready.by_call (is ▸ Nat.le_max_right ..)).antisymm (aged some_))
      offers := by rcases same with rfl | rfl <;> exact fun none_ => offers (empty.mpr none_)
      waits := fun none_ some_ => by
        obtain ⟨rfl, why⟩ := waits none_ (mt empty.mp (by rcases same with rfl | rfl <;> exact some_))
        exact ⟨⟨deferred, retry⟩, deferred ▸ retry ▸ why⟩ }⟩
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare
  simp only [call_time_eq, bind_ok, lift]
  rw [woken.run, bind_ok, run0, bind_ok, run1, bind_ok, run2, bind_ok, run3, bind_ok, read, bind_ok]
  have clock : core.cmp.impls.OrdU64.max (callNow now) s3.host.now = call :=
    UScalar.eq_of_val_eq (by rw [core.cmp.impls.OrdU64.max_val, ready.later is])
  cases front with
  | none => exact leaves (.inl rfl) id fun _ some_ => (some_ rfl).elim
  | some unit =>
    simp only [IpLayerDropTo.same_hop_spec, bind_ok, IpEffect.ip_unblocked_effect, clock]
    cases held : s3.retry with
    | none =>
      dsimp only
      split
      · rename_i blocked
        exact leaves (.inl rfl) (fun _ => rfl) fun _ _ => ⟨rfl, .inl ⟨held, blocked⟩⟩
      · exact leaves (.inl rfl) nofun nofun
    | some waiting =>
      obtain ⟨hop, retry⟩ := waiting
      simp only [Std.uncurry_apply_pair]
      repeat' split
      all_goals first
        | exact leaves (.inr rfl) nofun nofun
        | (rename_i early
           exact leaves (.inl rfl) (fun _ => rfl) fun _ _ =>
             ⟨rfl, .inr ⟨hop, _, held, fun _ same => by cases same; exact Nat.lt_of_not_le early⟩⟩)
        | exact leaves (.inl rfl) (fun _ => rfl) fun _ _ => ⟨rfl, .inr ⟨hop, _, held, nofun⟩⟩

/-- IP offers what it owes when none was put off. -/
theorem Prepared.goes {call : U64} {o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    {es : List IpNativeRoutedEv} {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st' : IpEvolvedState}
    (prepared : Prepared mem c₀ h call s st o es s' st') (early : call.val < U64.max)
    (open_ : s.deferred_at = core.num.U64.MAX) (free : s.retry = none) (some_ : st'.q.owed ≠ []) : o ≠ none := by
  intro none_
  have owes : ¬ IpEffect.OwesNone s'.host := fun empty =>
    some_ (prepared.at_.inv.owed.nil_iff.mpr (congrArg UScalar.val empty.2))
  obtain ⟨_, ⟨-, at_⟩ | ⟨_, _, held, -⟩⟩ := prepared.waits none_ owes
  · rw [← at_, open_, u64_max_val] at early
    exact early.false
  · cases free.symm.trans held

#print axioms RoutedAt.prepares

end IpLayerTop
