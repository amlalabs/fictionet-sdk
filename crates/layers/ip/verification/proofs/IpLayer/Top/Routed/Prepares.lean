import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Top.Runs.EvolvedStep
import IpLayer.Lemmas.Queue.Front
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.Readied
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Lemmas.Prepare
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.PathMtuClock

/-! # What `prepare` does, on a host with any static routes

`RoutedAt.prepares`: `prepare` returns, and by events of the rules at the time of the call the learned path MTUs age,
the first messages owed that no longer fit their paths are dropped, and the reassemblies whose time has come end. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerFrontFitting IpLayerReassemble IpLayerId4 Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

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
  /-- It offers a message only when one is owed, -/
  offers : st'.q.owed = [] → o = none
  /-- and it does when none was put off. -/
  goes : s.deferred_at = core.num.U64.MAX → s.retry = none → st'.q.owed ≠ [] → o ≠ none

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config} {h : Hosted} {now : U64}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

private theorem callNow_call : callNow (callNow now) = callNow now :=
  UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)

private theorem expiry_appends {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {t : Nat} {k : Key}
    (step : IpNativeRoutedStep c₀ st e st') (ended : e.reasmEnd = some (t, k)) :
    ∃ more, st'.q.owed = st.q.owed ++ more ∧ st'.q.paths = st.q.paths ∧
      st'.q.cfg6 (st'.hostConfig c₀) = st.q.cfg6 (st.hostConfig c₀) := by
  have four {cfg : HostConfig} {q : Whole.State} {t : Nat} {k : Key} {owe : List StackBoundary.Frame}
      (one : Whole.Step cfg ipChoices st.q (.expireReasm4 t k owe) q) :
      q.owed = st.q.owed ++ owe ∧ q.paths = st.q.paths ∧
        q.cfg6 (({ st with q } : IpEvolvedState).hostConfig c₀) = st.q.cfg6 (st.hostConfig c₀) := by
    obtain ⟨_, facts⟩ := step_expire_reasm4_facts one
    rw [facts.state_eq]
    exact ⟨rfl, rfl, rfl⟩
  have six {cfg : HostConfig} {q : Whole.State} {t : Nat} {k : Key} {owe : Option StackBoundary.Frame}
      (one : Whole.Step cfg ipChoices st.q (.expireReasm6 t k owe) q) :
      q.owed = st.q.owed ++ owe.toList ∧ q.paths = st.q.paths ∧
        q.cfg6 (({ st with q } : IpEvolvedState).hostConfig c₀) = st.q.cfg6 (st.hostConfig c₀) := by
    obtain ⟨_, facts⟩ := step_expire_reasm6_facts one
    rw [facts.state_eq]
    exact ⟨rfl, rfl, rfl⟩
  cases e with
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    exact ⟨_, rfl, rfl, rfl⟩
  | routedRedirect4 => cases ended
  | evolved ev =>
    obtain ⟨move, not4, _⟩ := step
    cases ev with
    | normal ev =>
      cases ev
      case expireReasm4 => cases not4
      case expireReasm6 =>
        obtain ⟨⟨_, _, one, rfl⟩, _⟩ := move
        exact ⟨_, six ((Whole.hostStep_iff (by not_reconfig)).mp (one.silentHost rfl))⟩
      all_goals cases ended
    | routed ev =>
      cases ev
      case expireReasm4 => cases not4
      case expireReasm6 =>
        obtain ⟨_, _, _, _, _, _, one, rfl⟩ := move
        exact ⟨_, six (one.silentStep (by not_reconfig) rfl)⟩
      all_goals cases ended
    | taken ev =>
      cases ev
      case expireReasm4 =>
        obtain ⟨_, _, _, _, _, _, _, one, rfl⟩ := move
        exact ⟨_, four ((one.plain rfl).silentStep (by not_reconfig) rfl)⟩
      case expireReasm6 =>
        obtain ⟨_, _, _, _, _, _, _, one, rfl⟩ := move
        exact ⟨_, six ((one.plain rfl).silentStep (by not_reconfig) rfl)⟩
      all_goals cases ended
    | configuredExpire4 => cases not4
    | _ => cases ended

private theorem expiry_keeps_head {st st' : IpEvolvedState} {es : List IpNativeRoutedEv} {t : Nat}
    {f : StackBoundary.Frame} {tail : List StackBoundary.Frame}
    (run : Rfc.Runs (· = st) (ReasonedStep c₀) es st')
    (events : ∀ e ∈ es, (∃ g, e = .evolved (.normal (.outTooBig t g))) ∨ ∃ k, e.reasmEnd = some (t, k))
    (first : st.q.owed = f :: tail) (fits : outgrown (st.q.cfg6 (st.hostConfig c₀)) st.q.paths f = false) :
    (∃ rest, st'.q.owed = f :: rest) ∧ outgrown (st'.q.cfg6 (st'.hostConfig c₀)) st'.q.paths f = false := by
  induction run with
  | nil same => cases same; exact ⟨⟨tail, first⟩, fits⟩
  | snoc _ step ih =>
    obtain ⟨⟨rest, head⟩, fits⟩ := ih (fun e member => events e (List.mem_append_left _ member))
    rcases events _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) with ⟨g, rfl⟩ | ⟨_, ended⟩
    · obtain ⟨⟨_, _, one, _⟩, _⟩ := step.1.1
      obtain ⟨_, drop⟩ := step_out_too_big_facts ((Whole.hostStep_iff (by not_reconfig)).mp (one.silentHost rfl))
      have same := (List.cons.inj (head.symm.trans drop.owed_head)).1
      subst g
      unfold outgrown at fits
      rw [drop.is_ipv6, Bool.true_and, decide_eq_false_iff_not] at fits
      exact (fits drop.too_big).elim
    · obtain ⟨more, appended, paths, cfg⟩ := expiry_appends step.1 ended
      exact ⟨⟨rest ++ more, by rw [appended, head]; rfl⟩, by rw [cfg, paths]; exact fits⟩

private theorem fits_in_record (at_ : RoutedAt mem c₀ h s st)
    (aged : s.host.has_pmtu6 = true → st.q.aged = s.host.now.val)
    {f : StackBoundary.Frame} (fits : FitsPath6 mem s.host f) :
    outgrown (st.q.cfg6 (st.hostConfig c₀)) st.q.paths f = false := by
  unfold outgrown
  by_cases six : 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6
  · rw [decide_eq_true six, Bool.true_and, decide_eq_false_iff_not]
    obtain ⟨destination, _, to_, read, within⟩ := fits six.1 six.2
    have least : 68 ≤ h.config.mtu.val := by
      have bound := at_.inv.cfgOk.mtu_ge
      split_ifs at bound <;> omega
    obtain ⟨_, again, limit⟩ := IpLayerSend.payload_max6_read mem _ _ _ _ _ s st.q at_.inv.pmtu at_.inv.pmax
      least s.host.now aged destination (source6 f.bytes) (trafficClass6 f.bytes)
    cases Library.ok_inj (read.symm.trans again)
    rw [← to_] at limit
    rw [at_.host]
    change ¬ min (st.q.cfg6 h.host).mtu6
      (st.q.paths.sendLimit (st.q.cfg6 h.host) (Whole.key6 f.bytes)) < f.bytes.length
    exact Nat.not_lt.mpr ((within.trans_eq limit).trans (Nat.min_le_right _ _))
  · simp [six]

section Stages

variable (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
include at_ forward

/-- With static routes the clock goes on, and the next hops whose time has come are forgotten. -/
private theorem RoutedAt.prepare_routes :
    ∃ host, (if (s.host.routes4_len ||| s.host.routes6_len) != 0#usize then Host.set_now mem s.host (callNow now)
        else ok s.host) = ok host ∧ Readied mem c₀ h (callNow now) s st [] { s with host } st ∧
      (LeftOwed mem host (callNow now) ↔ LeftOwed mem s.host (callNow now)) := by
  split
  · have run := set_now_route_cache_eq_of_le mem s.host (callNow now) (by rw [callNow_call]; exact forward)
    rw [callNow_call] at run
    exact ⟨_, run, .still (at_.set_now run) (hostIds_idle rfl forward) rfl (.inr rfl),
      LeftOwed.same rfl (by dsimp only; omega)⟩
  · exact ⟨_, rfl, .still at_ (.refl _) rfl (.inl rfl), .rfl⟩

/-- With a learned path MTU the clock goes on, and those whose time has come are forgotten. -/
private theorem RoutedAt.prepare_paths :
    ∃ host es st1, Host.path_mtu_clock mem s.host (callNow now) = ok host ∧
      Readied mem c₀ h (callNow now) s st es { s with host } st1 ∧
      (LeftOwed mem host (callNow now) ↔ LeftOwed mem s.host (callNow now)) ∧
      (host.has_pmtu6 = true → (callNow now).val ≤ host.now.val ∧ st1.q.aged = (callNow now).val) := by
  rw [IpLayerPmtu.path_mtu_clock_eq]
  split
  · obtain ⟨eff, host, tick⟩ := host_tick_val mem s.host (callNow now)
    obtain ⟨at_, rfl, value⟩ := at_.ticked tick.run
    obtain rfl : eff = callNow now := UScalar.eq_of_val_eq (by rw [value, callNow_call]; omega)
    obtain ⟨e, q, step, ids, between, at_, same⟩ := at_.ages
    exact ⟨{ s.host with now := callNow now }, [e], _, by rw [tick.run, bind_ok]; rfl, {
      run := (CountedRun.one step (ids _)).after (hostIds_idle rfl forward)
      between := by simpa using between
      at_, work := by rw [same]; exact le_rfl, rest := by rw [same], redirect := rfl, clock := .inr rfl, moved := fun _ => rfl },
      LeftOwed.same rfl (by dsimp only; omega), fun _ => ⟨le_rfl, by rw [same]⟩⟩
  · rename_i none_
    exact ⟨_, [], st, rfl, .still at_ (.refl _) rfl (.inl rfl), .rfl, fun some_ => by simp [some_] at none_⟩

/-- The first messages owed that no longer fit their paths are dropped. -/
private theorem RoutedAt.prepare_owed
    (learned : s.host.has_pmtu6 = true → (callNow now).val ≤ s.host.now.val ∧ st.q.aged = (callNow now).val) :
    ∃ host es st1, (if s.host.icmp.len != 0#usize then Host.settle_owed mem s.host (callNow now) else ok s.host) =
        ok host ∧
      Readied mem c₀ h (callNow now) s st es { s with host } st1 ∧
      (LeftOwed mem s.host (callNow now) → st1.q.owed ≠ []) ∧
      (∀ f rest, st1.q.owed = f :: rest → FitsPath6 mem host f) ∧
      (host.has_pmtu6 = true → (callNow now).val ≤ host.now.val ∧ st1.q.aged = (callNow now).val) := by
  obtain ⟨host, left, before, run, drops, between, suffix, settled, redirect, idle, -, still, same, clock, fits⟩ :=
    at_.settles (callNow now) (callNow now).val
  have kept (some_ : LeftOwed mem s.host (callNow now)) : left ≠ [] := fun none_ =>
    (still.mpr some_).ne' (settled.inv.owed.nil_iff.mp none_)
  rw [callNow_call] at clock
  split
  · exact ⟨host, before, _, run, {
      run := drops, between, at_ := settled, work := Nat.add_le_add_left suffix.length_le _, rest := rfl, redirect
      clock := clock.imp And.right fun late => UScalar.eq_of_val_eq (late.trans (max_eq_left forward))
      moved := fun some_ => clock.elim (fun same => (some_ same.1).elim) fun late =>
        UScalar.eq_of_val_eq (late.trans (max_eq_left forward)) }, kept, fits (fun some_ => (learned some_).1), fun some_ => by
      obtain ⟨later, aged⟩ := learned (by rw [same] at some_; exact some_)
      exact ⟨later.trans idle.now, aged⟩⟩
  · rename_i none_
    have none_ : st.q.owed = [] := at_.inv.owed.nil_iff.mpr (by simpa using none_)
    exact ⟨s.host, [], st, rfl, .still at_ (.refl _) rfl (.inl rfl),
      fun some_ => (kept some_ (List.suffix_nil.mp (none_ ▸ suffix))).elim, by simp [none_], learned⟩

/-- The reassemblies whose time has come end. -/
private theorem RoutedAt.prepare_ends
    (learned : s.host.has_pmtu6 = true → (callNow now).val ≤ s.host.now.val ∧ st.q.aged = (callNow now).val)
    (fits : ∀ f rest, st.q.owed = f :: rest → FitsPath6 mem s.host f) :
    ∃ s1 es st1,
      (if s.reasm.earliest != core.num.U64.MAX then do
        let eff ← if callNow now > s.host.now then ok (callNow now) else ok s.host.now
        let wake ← reasm.Reassembly.wake mem s.reasm
        if wake <= eff then Ip.expire mem s eff else ok s
      else ok s) = ok s1 ∧
      Readied mem c₀ h (callNow now) s st es s1 st1 ∧ s1.deferred_at = s.deferred_at ∧ s1.retry = s.retry ∧
      (∀ e ∈ st1.q.reasm, (callNow now).val < e.2.deadline) ∧ (st.q.owed ≠ [] → st1.q.owed ≠ []) ∧
      ∀ f rest, st1.q.owed = f :: rest → FitsPath6 mem s1.host f ∨ f.bytes.length ≤ 1280 := by
  have still (later : (callNow now).val < s.reasm.earliest.val) :
      ∃ s1 es st1, (ok s : Result (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) = ok s1 ∧
        Readied mem c₀ h (callNow now) s st es s1 st1 ∧ s1.deferred_at = s.deferred_at ∧ s1.retry = s.retry ∧
        (∀ e ∈ st1.q.reasm, (callNow now).val < e.2.deadline) ∧ (st.q.owed ≠ [] → st1.q.owed ≠ []) ∧
        ∀ f rest, st1.q.owed = f :: rest → FitsPath6 mem s1.host f ∨ f.bytes.length ≤ 1280 := by
    obtain ⟨_, table⟩ := at_.inv.reasm
    exact ⟨s, [], st, rfl, .still at_ (.refl _) rfl (.inl rfl), rfl, rfl,
      fun e member => later.trans_le (table.earliest_le e member).1, id, fun f rest first => .inl (fits f rest first)⟩
  have clock : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now : Result U64) =
      ok (callNow now) := by
    split
    · rfl
    · rename_i late
      exact congrArg ok (UScalar.eq_of_val_eq (forward.antisymm (Nat.le_of_not_lt late)))
  split
  · rw [clock, bind_ok, show reasm.Reassembly.wake mem s.reasm = ok s.reasm.earliest from rfl, bind_ok]
    split
    · obtain ⟨s1, es, st1, run, ended⟩ := expire_routed at_ (callNow now) (by rw [callNow_call]; exact forward)
      rw [callNow_call] at ended
      have ready := ended.readied
      have queue : (st.q.owed ≠ [] → st1.q.owed ≠ []) ∧
          ∀ f rest, st1.q.owed = f :: rest → FitsPath6 mem s1.host f ∨ f.bytes.length ≤ 1280 := by
        cases source : st.q.owed with
        | nil =>
          obtain ⟨more, suffix, short⟩ := ended.owed
          refine ⟨fun some_ => (some_ rfl).elim, fun f rest first => .inr (short f ?_)⟩
          rw [source, List.nil_append] at suffix
          exact suffix.subset (first ▸ List.mem_cons_self)
        | cons f tail =>
          have old := fits f tail source
          have aged (some_ : s.host.has_pmtu6 = true) : st.q.aged = s.host.now.val :=
            (learned some_).2.trans ((learned some_).1.antisymm forward)
          obtain ⟨⟨rest, first⟩, _⟩ := expiry_keeps_head ended.run.runs
            (fun e member => (ended.ends e member).imp_right fun ⟨k, _, named, _, _⟩ => ⟨k, named⟩)
            source (fits_in_record at_ aged old)
          refine ⟨fun _ => first ▸ List.cons_ne_nil _ _, fun g rest other => ?_⟩
          obtain rfl := (List.cons.inj (first.symm.trans other)).1
          exact .inl (old.same ended.host fun some_ => ready.clock.elim id fun late =>
            late.trans (UScalar.eq_of_val_eq ((learned some_).1.antisymm forward)))
      exact ⟨s1, es, st1, run, ready, ended.deferral.1, ended.deferral.2, ended.none_due, queue.1, queue.2⟩
    · rename_i later
      exact still (Nat.lt_of_not_le later)
  · rename_i never
    exact still (by
      have never : s.reasm.earliest = core.num.U64.MAX := by simpa only [bne_iff_ne, ne_eq, not_not] using never
      have most : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
      rw [never, most, callNow_val, U64.max_eq]; omega)

end Stages

/-- **What `prepare` does.** -/
theorem RoutedAt.prepares (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val) :
    ∃ o s' es st', Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s') ∧
      Prepared mem c₀ h (callNow now) s st o es s' st' := by
  obtain ⟨want, woken⟩ := IpLayerExpire.prepare_want_wake_spec s.host.want_wake (callNow now) s.host.now
  have asked : Readied mem c₀ h (callNow now) s st [] { s with host := { s.host with want_wake := want } } st :=
    .still (at_.with_host (left := st.q.owed) (routedInv_frame at_.inv [.wantWake] [] (by ip_frame_same)
      (by ip_frame_same) (by routed_frame_rest)) rfl) (hostIds_idle rfl le_rfl) rfl (.inl rfl)
  obtain ⟨h0, run0, ready0, left0⟩ := asked.at_.prepare_routes (now := now) forward
  have ready0 := asked.trans ready0
  obtain ⟨h1, es1, st1, run1, ready1, left1, learned⟩ := ready0.at_.prepare_paths (now := now) (ready0.by_call forward)
  have ready1 := ready0.trans ready1
  obtain ⟨h2, es2, st2, run2, ready2, left2, fits, learned⟩ := ready1.at_.prepare_owed (now := now)
      (ready1.by_call forward) learned
  have ready2 := ready1.trans ready2
  obtain ⟨s3, es3, st3, run3, ready3, deferred, retry, none_due, stay, fits⟩ :=
    ready2.at_.prepare_ends (now := now) (ready2.by_call forward) learned fits
  have ready := ready2.trans ready3
  obtain ⟨front, read, empty, first⟩ := front_spec mem _ _ ready.at_.inv.owed
  have leaves {o next} (same : next = s3 ∨ next = { s3 with deferred_at := core.num.U64.MAX, retry := none })
      (offers : front = none → o = none)
      (goes : s3.deferred_at = core.num.U64.MAX → s3.retry = none → front ≠ none → o ≠ none) :
      ∃ o' s' es st', (ok (o, next) : Result _) = ok (o', s') ∧ Prepared mem c₀ h (callNow now) s st o' es s' st' :=
    ⟨o, next, _, st3, rfl, {
      toReadied := by
        rcases same with rfl | rfl
        · exact ready
        · have cleared := routedInv_frame (s' := { s3 with deferred_at := core.num.U64.MAX, retry := none }) ready.at_.inv
            [.deferredAt] [] (by ip_frame_same) (by ip_frame_same) (by routed_frame_rest)
          exact { ready with at_ := { ready.at_ with inv := cleared } }
      none_due
      left := fun some_ => stay (left2 (left1.mpr (left0.mpr ((LeftOwed.same rfl rfl).mpr some_))))
      fits := by rcases same with rfl | rfl <;> exact fits
      offers := fun none_ => offers (empty none_)
      goes := fun open_ free some_ => goes (deferred.trans open_) (retry.trans free) (by
        obtain ⟨f, rest, owed⟩ := List.exists_cons_of_ne_nil some_
        obtain ⟨_, rfl, -⟩ := first f rest owed
        nofun) }⟩
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  simp only [call_time_eq, bind_ok, lift]
  rw [woken.run, bind_ok, run0, bind_ok, run1, bind_ok, run2, bind_ok, run3, bind_ok, read, bind_ok]
  cases front with
  | none => exact leaves (.inl rfl) id fun _ _ some_ => (some_ rfl).elim
  | some unit =>
    simp only [IpLayerDropTo.same_hop_spec, bind_ok, IpEffect.ip_unblocked_effect]
    cases held : s3.retry with
    | none =>
      dsimp only
      split
      · rename_i blocked
        exact leaves (.inl rfl) (fun _ => rfl) fun open_ => by
          have value := congrArg UScalar.val (open_.symm.trans blocked)
          have most : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
          have below := ready.at_.inv.nowBelowMax
          rw [most, core.cmp.impls.OrdU64.max_val, callNow_val] at value
          rw [U64.max_eq] at value below
          omega
      · exact leaves (.inl rfl) nofun fun _ _ _ => nofun
    | some waiting =>
      obtain ⟨hop, retry⟩ := waiting
      have offered {o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))} :
        s3.deferred_at = core.num.U64.MAX → s3.retry = none → some unit ≠ none → o ≠ none :=
        fun _ free => by cases held.symm.trans free
      simp only [Std.uncurry_apply_pair]
      repeat' split
      all_goals first | exact leaves (.inr rfl) nofun offered | exact leaves (.inl rfl) (fun _ => rfl) offered

#print axioms RoutedAt.prepares

end IpLayerTop
