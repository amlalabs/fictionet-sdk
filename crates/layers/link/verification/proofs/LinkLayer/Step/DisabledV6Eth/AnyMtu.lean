import LinkLayer.Effect.EmitSteps
import LinkLayer.Effect.Unsent
import LinkLayer.Step.Driven.Plan.ArpRest
import LinkLayer.Step.DisabledV6Eth.Mtu

/-! # What a link without Neighbor Discovery sends does not depend on its MTU

While Neighbor Discovery has no timer and owes nothing (`NdStill`), `prepare`, `emit` and `unsent` go alike whatever the MTU of
the device is: only ARP asks, and only ARP replies are owed. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory} {s t : lm.State} {now : U64}

/-- Neighbor Discovery has no timer and owes nothing. -/
structure NdStill (s : lm.State) : Prop where
  due_max : s.due = core.num.U64.MAX
  now_lt_max : s.now.val < U64.max
  owed_start_lt : s.owed_start.val < 8
  owed_len_le : s.owed_len.val ≤ 8
  owed_no_nd : ∀ out, Owed.Nd out ∉ ringElems s.owed.val s.owed_start.val s.owed_len.val 8

/-- The notices queued for the host, the oldest first. -/
abbrev upRing (s : lm.State) : List OwedUp :=
  ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length

/-- `t` goes on from `s` at the same clock: Neighbor Discovery stays still, and only IPv4 neighbors that did not answer are
told about. -/
structure GoesOn (s t : lm.State) : Prop where
  still : NdStill t
  device_mtu : t.device_mtu = s.device_mtu
  nd : t.nd = s.nd
  clock : t.now = s.now
  told : ∃ failed : List U32, upRing t = upRing s ++ failed.map OwedUp.Unreachable4

theorem GoesOn.trans {u : lm.State} (first : GoesOn s t) (next : GoesOn t u) : GoesOn s u where
  still := next.still
  device_mtu := next.device_mtu.trans first.device_mtu
  nd := next.nd.trans first.nd
  clock := next.clock.trans first.clock
  told := by
    obtain ⟨before, first⟩ := first.told
    obtain ⟨after, next⟩ := next.told
    exact ⟨before ++ after, by rw [next, first, List.map_append, List.append_assoc]⟩

/-- `s` with what the ARP requests of a `prepare` may write, from `t`. -/
abbrev arpMoved (s t : lm.State) : lm.State :=
  { s with neighbours := t.neighbours, owed_up := t.owed_up, owed_up_len := t.owed_up_len, arp_due := t.arp_due }

namespace NdStill

theorem mtu (still : NdStill s) (mtu : U32) : NdStill (withMtu mtu s) := { still with }

theorem advanced (still : NdStill s) (now : U64) : NdStill (advancedLink s now) :=
  { still with
    now_lt_max := by
      have := still.now_lt_max
      have := u64_max_nat
      change (advancedNow s.now now).val < _
      rw [advancedNow_val]
      omega }

/-- Its deadline is the end of time, which no clock reaches. -/
theorem early (still : NdStill s) : ¬ s.now ≥ s.due := by
  rw [still.due_max]
  intro late
  have end_ : (core.num.U64.MAX).val ≤ s.now.val := late
  rw [u64_max_val] at end_
  exact absurd still.now_lt_max (Nat.not_lt.mpr end_)

theorem settles (still : NdStill s) (now : U64) :
    PrepareSettle lm.mem s now (advancedLink s now) (advancedLink s now) (advancedLink s now) := by
  have still := still.advanced now
  refine ⟨advance_eq lm.mem s now, .early still.early, ?_⟩
  by_cases some_ : (advancedLink s now).owed_len > 0#usize
  · exact .owed some_ (prune_owed_noop still.early still.owed_start_lt still.owed_len_le still.owed_no_nd)
  · exact .empty some_

theorem prepare_withMtu (still : NdStill s) (mtu : U32) {header} (run : lm.layer.prepare s now = ok (header, t)) :
    lm.layer.prepare (withMtu mtu s) now = ok (header, withMtu mtu t) ∧
      t = arpMoved (advancedLink s now) t := by
  have early := (still.advanced now).early
  have settles : PrepareSettle lm.mem (withMtu mtu s) now (withMtu mtu (advancedLink s now)) (withMtu mtu (advancedLink s now))
    (withMtu mtu (advancedLink s now)) := (still.mtu mtu).settles now
  have asks {header} {t : lm.State} (ask : PrepareAsk lm.mem (advancedLink s now) header t) :
      PrepareAsk lm.mem (withMtu mtu (advancedLink s now)) header (withMtu mtu t) ∧
        t = arpMoved (advancedLink s now) t := by
    cases ask with
    | nd due => exact absurd due early
    | due due => exact absurd due early
    | idle _ tail =>
      refine ⟨.idle early ?_, tail.frame⟩
      cases tail with
      | quiet ahead => exact .quiet ahead
      | request late run => exact .request late (request_header_withMtu mtu _ _ _ run).1
  suffices same : PrepareRun lm.mem (withMtu mtu s) now header (withMtu mtu t) ∧
      t = arpMoved (advancedLink s now) t from
    ⟨(prepare_effect lm.mem _ _ _ _).mpr same.1, same.2⟩
  cases (prepare_effect lm.mem _ _ _ _).mp run with
  | asks own free ask =>
    obtain ⟨-, -, rfl⟩ := (still.settles now).unique lm.mem own
    exact ⟨.asks settles free (asks ask).1, (asks ask).2⟩
  | owed own free ask owes slice item len =>
    obtain ⟨-, -, rfl⟩ := (still.settles now).unique lm.mem own
    exact ⟨.owed settles free (asks ask).1 owes slice item len, (asks ask).2⟩
  | rest own free ask none_ =>
    obtain ⟨-, -, rfl⟩ := (still.settles now).unique lm.mem own
    exact ⟨.rest settles free (asks ask).1 none_, (asks ask).2⟩
  | held own held is =>
    obtain ⟨-, -, rfl⟩ := (still.settles now).unique lm.mem own
    cases is with
    | nd due => exact absurd due early
    | due due => exact absurd due early
    | idle => exact ⟨.held settles held (.idle early), rfl⟩

theorem goesOn (still : NdStill s) : GoesOn s s := ⟨still, rfl, rfl, rfl, [], (List.append_nil _).symm⟩

private theorem ask_told (still : NdStill s) (start : s.owed_up_start.val < s.owed_up.val.length)
    (fits : s.owed_up_len.val ≤ s.owed_up.val.length) {header} (ask : PrepareAsk lm.mem s header t) :
    ∃ failed : List U32, upRing t = upRing s ++ failed.map OwedUp.Unreachable4 := by
  cases ask with
  | nd due => exact absurd due still.early
  | due due => exact absurd due still.early
  | idle _ tail =>
    cases tail with
    | quiet => exact still.goesOn.told
    | request _ run =>
      cases (request_header_effect lm.mem _ _ _).mp run with
      | early => exact still.goesOn.told
      | scanned _ fail scan =>
        obtain ⟨_, failed, read, failing⟩ := fail_due_arp_read s s.now start fits
        obtain rfl := Library.ok_inj (read.symm.trans fail)
        exact ⟨failed, by rw [scan.frame]; exact failing.ring⟩

theorem prepare_goesOn (still : NdStill s) (start : s.owed_up_start.val < s.owed_up.val.length)
    (fits : s.owed_up_len.val ≤ s.owed_up.val.length) {header} (run : lm.layer.prepare s now = ok (header, t)) :
    GoesOn (advancedLink s now) t := by
  have frame := (still.prepare_withMtu 0#u32 run).2
  have still' := still.advanced now
  refine ⟨by rw [frame]; exact { still' with }, congrArg (·.device_mtu) frame, congrArg (·.nd) frame, congrArg (·.now) frame, ?_⟩
  cases (prepare_effect lm.mem _ _ _ _).mp run with
  | asks own _ ask | owed own _ ask | rest own _ ask =>
    obtain ⟨-, -, rfl⟩ := (still.settles now).unique lm.mem own
    exact still'.ask_told start fits ask
  | held own _ is =>
    obtain ⟨-, -, rfl⟩ := (still.settles now).unique lm.mem own
    cases is with
    | nd due => exact absurd due still'.early
    | due due => exact absurd due still'.early
    | idle => exact still'.goesOn.told

theorem emit_goesOn (still : NdStill s) {out out' : Slice U8} (run : lm.layer.emit s now out = ok (t, out')) :
    GoesOn (advancedLink s now) t := by
  have still := still.advanced now
  cases emit_steps lm.mem run with
  | nd due => exact absurd due still.early
  | arp _ _ wrote =>
    obtain ⟨at_, count, -, -, same, other⟩ := write_request_effect lm.mem wrote
    by_cases none_ : at_ = count
    · rw [same none_]; exact still.goesOn
    · have keeps := (other none_).keeps
      exact ⟨⟨keeps.due.trans still.due_max, by rw [keeps.now]; exact still.now_lt_max,
          by rw [keeps.owed_start]; exact still.owed_start_lt, by rw [keeps.owed_len]; exact still.owed_len_le,
          by rw [keeps.owed, keeps.owed_start, keeps.owed_len]; exact still.owed_no_nd⟩,
        keeps.device_mtu, keeps.nd, keeps.now, [],
        by simp only [upRing, keeps.owed_up, keeps.owed_up_start, keeps.owed_up_len, List.map_nil, List.append_nil]⟩
  | owed _ _ some_ pop =>
    obtain ⟨_, _, popped⟩ := pop_owed_spec _ 0#usize still.owed_start_lt still.owed_len_le
      (Nat.pos_of_ne_zero fun none_ => some_ (UScalar.eq_of_val_eq none_))
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (popped.run.symm.trans pop)
    have keeps := pop_owed_keeps_parts lm.mem pop
    refine ⟨⟨keeps.due.trans still.due_max, by rw [keeps.now]; exact still.now_lt_max, popped.owed_start_lt,
        by have := popped.owed_len_dec; have := still.owed_len_le; omega, fun out there => still.owed_no_nd out ?_⟩,
      keeps.device_mtu, keeps.nd, keeps.now, [],
      by simp only [upRing, keeps.owed_up, keeps.owed_up_start, keeps.owed_up_len, List.map_nil, List.append_nil]⟩
    rw [popped.ring, show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append] at there
    exact List.mem_of_mem_drop there
  | nothing => exact still.goesOn

theorem unsent_goesOn (still : NdStill s) (start : s.owed_up_start.val < s.owed_up.val.length)
    (fits : s.owed_up_len.val ≤ s.owed_up.val.length) {why : fictionet_interface_datagrams.SendRefusal}
    (run : lm.layer.unsent s now why = ok t) : GoesOn (advancedLink s now) t := by
  have still := still.advanced now
  have again : advancedLink (advancedLink s now) (advancedLink s now).now = advancedLink s now :=
    advancedLink_at (Nat.min_le_left _ _)
  cases unsent_effect.mp run with
  | tested due => exact absurd due still.early
  | dropped _ run =>
    cases drop_unsent_run run with
    | kept prepared => have went := still.prepare_goesOn start fits prepared; rwa [again] at went
    | written prepared _ emitted =>
      have first := still.prepare_goesOn start fits prepared
      have next := first.still.emit_goesOn emitted
      rw [again] at first
      rw [advancedLink_at (by rw [first.clock]; exact Nat.min_le_left _ _)] at next
      exact first.trans next

theorem emit_withMtu (still : NdStill s) (mtu : U32) {out out' : Slice U8} (run : lm.layer.emit s now out = ok (t, out')) :
    lm.layer.emit (withMtu mtu s) now out = ok (withMtu mtu t, out') := by
  have early := (still.advanced now).early
  have idle (arp : ArpIdle lm.mem (advancedLink s now) out) : ArpIdle lm.mem (withMtu mtu (advancedLink s now)) out :=
    fun due => (write_request_withMtu mtu _ _ _ _ _ (arp due)).1
  suffices same : EmitSteps lm.mem (withMtu mtu (advancedLink s now)) out (withMtu mtu t) out' from emit_of_steps lm.mem same
  cases emit_steps lm.mem run with
  | nd due => exact absurd due early
  | arp _ due wrote => exact .arp (absurd · early) due (write_request_withMtu mtu _ _ _ _ _ wrote).1
  | @owed item _ _ _ arp some_ pop written =>
    exact .owed (absurd · early) (idle arp) some_ (pop_owed_withMtu mtu _ _ _ _ pop).1 (by cases item <;> exact written)
  | nothing _ arp none_ => exact .nothing (absurd · early) (idle arp) none_

theorem unsent_withMtu (still : NdStill s) (mtu : U32) {why : fictionet_interface_datagrams.SendRefusal}
    (run : lm.layer.unsent s now why = ok t) : lm.layer.unsent (withMtu mtu s) now why = ok (withMtu mtu t) := by
  have still := still.advanced now
  cases unsent_effect.mp run with
  | tested due => exact absurd due still.early
  | dropped _ run =>
    suffices same : Link.drop_unsent lm.mem (withMtu mtu (advancedLink s now)) (advancedLink s now).now = ok (withMtu mtu t) from
      unsent_effect.mpr (.dropped (absurd · still.early) same)
    obtain ⟨offered, ready, prepared⟩ := drop_unsent_prepares run
    obtain ⟨alike, frame⟩ := still.prepare_withMtu mtu prepared
    have readied : NdStill ready := by rw [frame]; exact { still.advanced _ with }
    by_cases long : ∀ header ∈ offered, 96 < header.len.val
    · cases Library.ok_inj ((drop_unsent_keeps prepared long).symm.trans run)
      exact drop_unsent_keeps alike long
    · push Not at long
      obtain ⟨header, rfl, fits⟩ := long
      obtain ⟨scratch, -, is⟩ := drop_unsent_writes (lm := lm) fits
      rw [is prepared] at run
      obtain ⟨⟨_, _⟩, emitted, rest⟩ := Library.bind_ok_inv run
      cases Library.ok_inj rest
      rw [is alike, readied.emit_withMtu mtu emitted, Std.bind_ok, Std.uncurry_apply_pair]

end NdStill

theorem DisabledV6EthInv.still {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) :
    NdStill s :=
  ⟨inv.nd_empty.due_max, inv.now_lt_max, inv.shadow.owed_start_lt, inv.shadow.owed_len_le, inv.nd_empty.owed_no_nd⟩

end LinkLayerDisabledV6Eth
