import IpLayer.Top.Routed.ReportPrefixRun
import IpLayer.Lemmas.Expire
import IpLayer.Top.Routed.ReasonedRun

/-! # The reassemblies whose time has come end

`expire_routed`: what the public `Ip::expire` leaves, in the steps of the rules, on a host with any static routes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble IpLayerV4 IpLayerV6 IpLayerAcceptance.Runs IpLayerId4
open IpLayerExpire (activeSlots activeSlots_freed)
open IpLayerFrontFitting (WholeDrops outgrown)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines (callNow callNow_val)

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- From `s` and `st`, reassemblies ended at `clock` by the steps `es` of the rules, which left `s'` and `st'`. -/
structure Ended (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (clock : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (es : List IpNativeRoutedEv)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st' : IpEvolvedState) : Prop where
  /-- Each step has its reason: a Time Exceeded to the first hop of its own path, which draws its Identification, or why
  none is owed. -/
  run : ReasonedRun c₀ st (hostIds s.host) es st' (hostIds s'.host)
  at_ : RoutedAt mem c₀ h s' st'
  /-- Each event drops a head before a report or frees a reassembly whose deadline has come. -/
  ends : ∀ e ∈ es, (∃ f, e = .evolved (.normal (.outTooBig clock.val f))) ∨
    ∃ k r, e.reasmEnd = some (clock.val, k) ∧ (k, r) ∈ st.q.reasm ∧ r.deadline ≤ clock.val
  /-- Every other reassembly stays. -/
  left : st'.q.reasm = st.q.reasm.filter fun p => decide (∀ e ∈ es, e.reasmEnd ≠ some (clock.val, p.1))
  /-- New reports follow the frames left after any drops. -/
  owed : ∃ more, st'.q.owed <:+ st.q.owed ++ more ∧ ∀ f ∈ more, f.bytes.length ≤ 1280
  /-- Each end frees its slot, for one new message at most. -/
  work : 2 * activeSlots mem s' + st'.q.owed.length ≤ 2 * activeSlots mem s + st.q.owed.length
  /-- Nothing else changes in the rules, and in IP only the clock and what the host owes. -/
  rest : st' = { st with q := { st.q with reasm := st'.q.reasm, owed := st'.q.owed, errors6 := st'.q.errors6 } }
  host : s'.host = withOwed { s.host with now := s'.host.now } (hostOwed s'.host)
  count : s'.reasm.count = s.reasm.count
  data_max : s'.reasm.data_max = s.reasm.data_max
  holding : s'.reasm.holding = s.reasm.holding
  deferral : s'.deferred_at = s.deferred_at ∧ s'.retry = s.retry
  /-- Only the end of an IPv6 reassembly counts against the rate of ICMPv6 errors. -/
  limit : (∀ e ∈ es, ∀ source destination id, e.reasmEnd ≠ some (clock.val, .v6 source destination id)) →
    s'.host.limit = s.host.limit
  /-- Without a step the state is the same, and with one the clock is `clock`. -/
  idle : es = [] ∧ s' = s ∨ es ≠ [] ∧ s'.host.now = clock

/-- What `Ip::expire` leaves at `clock` of the states `s` and `st`. -/
structure Expired (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (clock : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (es : List IpNativeRoutedEv)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st' : IpEvolvedState) : Prop
    extends Ended mem c₀ h clock s st es s' st' where
  /-- None that is due stays. -/
  none_due : ∀ e ∈ st'.q.reasm, clock.val < e.2.deadline
  /-- IP asks for no wake that has already come. -/
  earliest : clock.val < U64.max - 1 → clock.val < s'.reasm.earliest.val

section Steps

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config} {h : Hosted} {clock : U64}
  {s s1 s2 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st st1 st2 : IpEvolvedState} {es es1 : List IpNativeRoutedEv}

theorem Ended.refl (at_ : RoutedAt mem c₀ h s st) : Ended mem c₀ h clock s st [] s st where
  run := .nil
  at_ := at_
  ends := fun _ none_ => by cases none_
  left := by simp
  owed := ⟨[], by simp, fun _ none_ => by cases none_⟩
  work := le_rfl
  rest := rfl
  host := rfl
  count := rfl
  data_max := rfl
  holding := rfl
  deferral := ⟨rfl, rfl⟩
  limit := fun _ => rfl
  idle := .inl ⟨rfl, rfl⟩

/-- The counters alone. -/
theorem Ended.ids (ended : Ended mem c₀ h clock s st es s1 st1) :
    RoutedIdsRun c₀ st (hostIds s.host) es st1 (hostIds s1.host) :=
  ended.run.mono And.left

theorem Ended.kept (ended : Ended mem c₀ h clock s st es s1 st1) : ∀ e ∈ st1.q.reasm, e ∈ st.q.reasm :=
  fun _ member => (List.mem_filter.mp (ended.left ▸ member)).1

/-- An event of the record that ends a reassembly at its deadline comes between two packets. -/
private theorem between_of_end {t : Nat} {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st1) {k : Key}
    (ends : e.reasmEnd = some (t, k)) : Between t e := by
  cases e with
  | orderedExpire4 => cases ends; rfl
  | routedRedirect4 | inHost => cases ends
  | evolved ev =>
    replace step : ev.byTimeout4 = false := step.2.1
    cases ev with
    | configuredExpire4 => cases step
    | normal ev | routed ev | taken ev => cases ev <;> cases ends <;> rfl
    | _ => cases ends

theorem Ended.between (ended : Ended mem c₀ h clock s st es s1 st1) : ∀ e ∈ es, Between clock.val e := by
  have ends := ended.ends
  have run := ended.run.runs
  clear ended
  generalize st1 = last at run
  induction run with
  | nil => exact fun _ none_ => by cases none_
  | snoc _ step ih =>
    intro e inside
    rcases List.mem_append.mp inside with old | new
    · exact ih (fun e old => ends e (List.mem_append_left _ old)) e old
    · rcases ends e inside with ⟨_, rfl⟩ | ⟨_, _, named, _, _⟩
      · rfl
      · cases List.mem_singleton.mp new
        exact between_of_end step.1 named

theorem Ended.redirect (ended : Ended mem c₀ h clock s st es s1 st1) : redirOf s1.host = redirOf s.host := by
  rw [ended.host]; rfl

theorem Ended.trans (first : Ended mem c₀ h clock s st es s1 st1) (second : Ended mem c₀ h clock s1 st1 es1 s2 st2) :
    Ended mem c₀ h clock s st (es ++ es1) s2 st2 where
  run := first.run.append second.run
  at_ := second.at_
  ends := fun e member => (List.mem_append.mp member).elim (first.ends e) fun member =>
    (second.ends e member).imp_right fun ⟨k, r, named, entry, due⟩ =>
      ⟨k, r, named, first.kept _ entry, due⟩
  left := by
    rw [second.left, first.left, List.filter_filter]
    exact List.filter_congr fun p _ => by simp [or_imp, forall_and, Bool.and_comm]
  owed := by
    obtain ⟨more, ⟨d1, one⟩, small⟩ := first.owed
    obtain ⟨more1, ⟨d2, two⟩, small1⟩ := second.owed
    refine ⟨more ++ more1, ⟨d1 ++ d2, ?_⟩, fun f member =>
      (List.mem_append.mp member).elim (small f) (small1 f)⟩
    rw [List.append_assoc d1, two, ← List.append_assoc d1, one, List.append_assoc]
  work := second.work.trans first.work
  rest := by have two := second.rest; rw [first.rest] at two; exact two
  host := by have two := second.host; rw [first.host] at two; exact two
  count := second.count.trans first.count
  data_max := second.data_max.trans first.data_max
  holding := second.holding.trans first.holding
  deferral := ⟨second.deferral.1.trans first.deferral.1, second.deferral.2.trans first.deferral.2⟩
  limit := fun four => (second.limit fun e member => four e (List.mem_append_right _ member)).trans
    (first.limit fun e member => four e (List.mem_append_left _ member))
  idle := by
    rcases second.idle with ⟨rfl, rfl⟩ | ⟨some_, now⟩
    · rw [List.append_nil]; exact first.idle
    · exact .inr ⟨fun none_ => some_ (List.append_eq_nil_iff.mp none_).2, now⟩

/-- One step that ends the reassembly of the slot `i`, when only what is owed changes in the host. -/
private theorem Ended.one (at_ : RoutedAt mem c₀ h s st) {i : Usize} {slots : Slice reasm.Slot} {inside : i.val < slots.val.length}
    {cfg : HostConfig} {table : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (freed : FreedSlot mem cfg s.reasm st.q.reasm i slots inside table) (below : i.val < s.reasm.count.val)
    (read : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok slots)
    (active : (slots.val[i.val]'inside).phase.isActive = true)
    {r : Reassembly} (entry : (keyOf (slots.val[i.val]'inside).key, r) ∈ st.q.reasm) (due : r.deadline ≤ clock.val)
    {e : IpNativeRoutedEv} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    {more drops : List StackBoundary.Frame} {errors6 : List Nat} {left : Whole.State}
    (prefix_ : ReasonedRun c₀ st (hostIds s.host)
      (drops.map fun f => .evolved (.normal (.outTooBig clock.val f))) { st with q := left } (hostIds s.host))
    (retained : left = { st.q with owed := left.owed })
    (went : WholeDrops (outgrown (st.q.cfg6 h.host) st.q.paths ·) st.q.owed drops left.owed)
    (after : q = { left with
      reasm := left.reasm.filter fun p => decide (p.1 ≠ keyOf (slots.val[i.val]'inside).key)
      owed := left.owed ++ more, errors6 })
    (step : ReasonedStep c₀ { st with q := left } e { st with q })
    (ids : RoutedIds c₀ { st with q := left } (hostIds s.host) e { st with q } (hostIds host))
    (named : e.reasmEnd = some (clock.val, keyOf (slots.val[i.val]'inside).key))
    (inv : RoutedInv mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6
      { s with host, reasm := table } q)
    (small : ∀ f ∈ more, f.bytes.length ≤ 1280) (one : more.length ≤ 1)
    (kept : host = withOwed { s.host with now := clock } (hostOwed host))
    (limit : (∀ source destination id, keyOf (slots.val[i.val]'inside).key ≠ .v6 source destination id) →
      host.limit = s.host.limit) :
    Ended mem c₀ h clock s st (((drops : List StackBoundary.Frame).map fun f => .evolved (.normal (.outTooBig clock.val f))) ++ [e])
      { s with host, reasm := table } { st with q } := by
  subst after
  have reassemblies := congrArg Whole.State.reasm retained
  change left.reasm = st.q.reasm at reassemblies
  have redirect : redirOf host = redirOf s.host := by rw [kept]; rfl
  obtain ⟨_, before⟩ := at_.inv.reasm
  have fewer := activeSlots_freed (s1 := { s with host, reasm := table }) read before.wf below active freed.count
    freed.table.wf freed.slots_freed
  have shorter := went.length
  obtain ⟨earlier, parts⟩ := went.suffix
  exact {
    run := prefix_.snoc step ids
    at_ := by
      rw [retained] at inv ⊢
      exact { at_ with
        inv
        stored := reasmV6Inv_filter at_.stored _
        unfinished := fun e member => at_.unfinished e (List.mem_filter.mp member).1
        entries4 := by rw [redirect]; exact at_.entries4 }
    ends := fun _ member => by
      rcases List.mem_append.mp member with drop | last
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp drop
        exact .inl ⟨f, rfl⟩
      · obtain rfl := List.mem_singleton.mp last
        exact .inr ⟨_, r, named, entry, due⟩
    left := by
      change left.reasm.filter _ = _
      rw [reassemblies]
      apply List.filter_congr
      intro p _
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      constructor
      · intro other ev member same
        rcases List.mem_append.mp member with drop | final
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp drop
          cases same
        · rw [List.mem_singleton.mp final, named, Option.some.injEq] at same
          exact other (congrArg Prod.snd same.symm)
      · intro remains same
        exact remains e (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by rw [named, same])
    owed := ⟨more, ⟨earlier, by change earlier ++ (left.owed ++ more) = _; rw [← parts, List.append_assoc]⟩, small⟩
    work := by simp only [List.length_append]; omega
    rest := by rw [retained]
    host := by show host = _; rw [kept]
    count := freed.count
    data_max := freed.data_max
    holding := freed.holding
    deferral := ⟨rfl, rfl⟩
    limit := fun four => limit fun source destination id same =>
      four e (List.mem_append_right _ (List.mem_singleton_self e)) source destination id (by rw [named, same])
    idle := .inr ⟨by simp, by show host.now = _; rw [kept]⟩ }

/-- `Ip::end_slot` on a slot that is due. -/
theorem RoutedAt.end_slot (at_ : RoutedAt mem c₀ h s st) (later : s.host.now.val ≤ clock.val)
    (small : clock.val < U64.max) {i : Usize} (below : i.val < s.reasm.count.val) {cfg : HostConfig}
    (table : ReasmInv mem cfg s.reasm st.q.reasm) {slots : Slice reasm.Slot} {octets : Slice U8}
    {inside : i.val < slots.val.length}
    (found : ExpiredPost mem cfg s.reasm st.q.reasm i clock slots octets true (slots.val[i.val]'inside)) :
    ∃ s' drops e st', Ip.end_slot mem s i clock = ok s' ∧
      Ended mem c₀ h clock s st (((drops : List StackBoundary.Frame).map fun f => .evolved (.normal (.outTooBig clock.val f))) ++ [e]) s' st' ∧
      e.reasmEnd = some (clock.val, keyOf (slots.val[i.val]'inside).key) ∧
      ∀ slots1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s'.reasm.slots = ok slots1 →
        slots1.val = slots.val.set i.val { slots.val[i.val]'inside with phase := .Free } := by
  obtain ⟨active, _⟩ := found.expired_iff.mp rfl
  obtain ⟨r, entry⟩ := found.on_expired rfl
  have unfinished := at_.unfinished _ entry.mem
  cases version : (slots.val[i.val]'inside).key.version with
  | V4 =>
    have fresh := Classical.or_iff_not_imp_left.mpr at_.entries4
    obtain ⟨host, r1, owe, left, drops, ended⟩ := end_slot4_routed at_.inv fresh table later small below found.slots_ref
      found.memory_ref inside active version entry.slot_matches
    obtain ⟨_, prefix_⟩ := ended.prefix_
    have logged := at_.report_prefix prefix_
    obtain ⟨e, step, named, ids⟩ := ended.routed_step at_.inv later small fresh version entry.mem unfinished
      entry.past_timeout (st := { st with q := left }) rfl (by rw [prefix_.state]; exact at_.host)
      at_.anyIp at_.addresses4 at_.routes4 at_.idKey
    exact ⟨_, _, e, _, ended.run, .one at_ ended.toFreedSlot below found.slots_ref active entry.mem entry.past_timeout logged
      prefix_.state prefix_.went rfl step (ids _) named (ended.routed_inv at_.inv later small)
      (fun f member => Nat.le_trans (ended.frame member).1 (by decide))
      (by rcases ended.outcome with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp)
      (by rw [ended.kept]) (fun _ => by rw [ended.kept]), named, ended.slots_freed⟩
  | V6 =>
    obtain ⟨host, r1, owe, left, drops, ended⟩ := end_slot6_routed mem _ _ _ _ _ _ _ s st.q at_.inv at_.entries6 table
      (reasmV6Inv_stored at_.stored) i clock later small below slots octets found.slots_ref found.memory_ref inside
      active version r entry.mem entry.slot_matches unfinished entry.past_timeout
    obtain ⟨_, prefix_⟩ := ended.prefix_
    have logged := at_.report_prefix prefix_
    have noneHeld : left.held = none := by rw [prefix_.state]; exact at_.inv.heldNone
    exact ⟨_, _, _, _, ended.run, .one at_ ended.toFreedSlot below found.slots_ref active entry.mem entry.past_timeout
      (more := owe.toList) (errors6 := left.errors6 ++ (owe.map (fun _ => clock.val)).toList)
      logged prefix_.state prefix_.went (by cases owe <;> simp [Whole.State.owe, noneHeld])
      (ended.routed_step at_.inv at_.entries6 entry.mem (st := { st with q := left }) rfl
        (by rw [prefix_.state]; exact at_.host) at_.routes4 at_.routes6)
      (IdsStep.six ended.step trivial (hostIds_idle ended.core.ident4 (later.trans_eq (congrArg _ ended.core.now.symm)))) rfl
      (ended.routed_inv at_.inv later small) (fun f member => (ended.sent f (by simpa using member)).1)
      (by cases owe <;> simp) ended.kept
      (fun four => absurd (by unfold keyOf; rw [version]) (four _ _ _)), rfl, ended.slots_freed⟩

/-- One slot of `Ip::expire`: its reassembly ends when it is due. -/
theorem RoutedAt.expire_slot (at_ : RoutedAt mem c₀ h s st) (later : s.host.now.val ≤ clock.val)
    (small : clock.val < U64.max) {i : Usize} (below : i.val < s.reasm.count.val) :
    ∃ s' es st',
      (do let due ← reasm.Reassembly.expired mem s.reasm i clock
          if due then Ip.end_slot mem s i clock else ok s) = ok s' ∧ Ended mem c₀ h clock s st es s' st' ∧
      (NoneDue mem s.reasm clock.val i.val → NoneDue mem s'.reasm clock.val (i.val + 1)) := by
  obtain ⟨cfg, table⟩ := at_.inv.reasm
  obtain ⟨slots, octets, due, inside, found⟩ := reasm_expired_at mem cfg s.reasm st.q.reasm i clock table below
  rw [found.ok_eq, bind_ok]
  cases due with
  | false =>
    exact ⟨s, [], st, rfl, .refl at_, fun none_ => none_.next found.slots_ref inside fun due =>
      by cases found.expired_iff.mpr due⟩
  | true =>
    obtain ⟨s', drops, e, st', run, ended, _, freed⟩ := at_.end_slot later small below table found
    exact ⟨s', drops.map (fun f => .evolved (.normal (.outTooBig clock.val f))) ++ [e], st', run, ended, fun none_ => none_.freed found.slots_ref inside freed⟩

end Steps

/-- **The reassemblies whose time has come end**, on a host with any static routes. -/
theorem expire_routed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config} {h : Hosted}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    (now : U64) (forward : s.host.now.val ≤ (callNow now).val) :
    ∃ s' es st', Ip.expire mem s now = ok s' ∧ Expired mem c₀ h (callNow now) s st es s' st' := by
  have small : (callNow now).val < U64.max := by rw [callNow_val, U64.max_eq]; omega
  obtain ⟨s', run, ⟨es, st', ended⟩, none_⟩ := expire_rule (mem := mem) (now := now) (s := s)
    (holds := fun n s' => (∃ es st', Ended mem c₀ h (callNow now) s st es s' st') ∧
      NoneDue mem s'.reasm (callNow now).val n) ⟨⟨[], st, .refl at_⟩, .zero⟩
    (fun i s1 below ⟨⟨es, st1, before⟩, none_⟩ => by
      have later : s1.host.now.val ≤ (callNow now).val := by
        rcases before.idle with ⟨_, rfl⟩ | ⟨_, now_⟩
        · exact forward
        · rw [now_]
      obtain ⟨s2, es1, st2, run, ended, next⟩ := before.at_.expire_slot later small below
      exact ⟨s2, run, ended.count, ⟨es ++ es1, st2, before.trans ended⟩, next none_⟩)
  obtain ⟨_, table⟩ := ended.at_.inv.reasm
  exact ⟨s', es, st', run, { ended with none_due := entries_not_due table none_, earliest := earliest_after table none_ }⟩

end IpLayerTop
