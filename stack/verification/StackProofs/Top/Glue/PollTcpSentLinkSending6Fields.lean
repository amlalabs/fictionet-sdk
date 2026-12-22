import StackProofs.Top.Glue.PollEgressNetworkQuiet
import StackProofs.Top.Glue.PollEgressFrameLower
import StackProofs.Top.Glue.PollEgressFrameSteps
import CoreProofs.Lemmas.Loop.Admissible
import LinkLayer.Effect.Header
import LinkLayer.Effect.Advance
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.WrapResolved
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.ArpKeptNd
import StackProofs.Effect.Time.MaxInstantMs

/-! Pure native Link-layer quietness and fixed-point transfer leaves across a
native TCP `.Sent` step (`InterfaceOf.tcp_step` on both BareIp and Ethernet).

Key findings:
- Bare IP (`isIp = true`): `stack.link` and `stack.link_due` are unchanged.
- Ethernet + IPv4: `Link.send_to` updates only `neighbour_hint` and
  `emit_tcp_eth` leaves `link` and `link_due` unchanged.
- Ethernet + IPv6: `Link.wrap_resolved` runs `Link.advance` and
  `discovery.Link.sending6`, which preserves all ARP/owed/deferral fields and
  keeps `now < due` whenever `(Machines.callNow tick).val < U64.max - 1`
  (discharged by `tick ≤ facade.MAX_INSTANT_MS`). At `tick ≥ U64.max - 1`,
  transitioning a `Stale` IPv6 neighbour to `Delay` clamps the deadline to
  `U64.max - 1 = now`, breaking `now < due` and flipping `needs_link_drain`
  to `true` (proved by `link_wrap_resolved_v6_stale_at_clock_end_breaks_nd_future`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link
open StackDriven.Prepare (linkTakes)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

/-! ## Section 1: Settled Link quietness predicate & clock bound -/

/-- Settled Link quietness fields matching `link_prepare_none_of_settled`. -/
structure LinkSettledQuietAt (link : StackDriven.LinkState) (tick : U64) : Prop where
  clock : link.now = Machines.callNow tick
  ndFuture : link.now < link.due
  empty : link.owed_len = 0#usize
  arpQuiet : link.now < link.arp_due ∨ Link.deferred_now linkMem link = ok true

/-- A settled quiet Link state is a fixed point of same-tick `Link.prepare`. -/
theorem LinkSettledQuietAt.prepare_none {link : StackDriven.LinkState} {tick : U64}
    (h : LinkSettledQuietAt link tick) :
    linkTakes.LayerInst.prepare link tick = ok (none, link) :=
  link_prepare_none_of_settled h.clock h.ndFuture h.empty h.arpQuiet

/-- Every poll tick within `facade.MAX_INSTANT_MS` stays strictly below
`U64.max - 1`, so `callNow tick = tick` and `saturating_add` + `active_at`
on positive ND delays stay strictly in the future. -/
theorem tick_lt_sub_one_of_le_max_instant_ms {tick : U64}
    (hle : tick ≤ facade.MAX_INSTANT_MS) :
    tick.val < U64.max - 1 ∧ (Machines.callNow tick).val < U64.max - 1 := by
  have hmax : facade.MAX_INSTANT_MS.val = 9223372036854775 := by simp [StackTime.max_instant_ms_eq]
  have hu : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have h1 : tick.val < U64.max - 1 := by
    have : tick.val ≤ facade.MAX_INSTANT_MS.val := hle
    omega
  refine ⟨h1, ?_⟩
  rw [Machines.callNow_val]
  omega

/-- From `LowerStackReady s`, `tx.Stack.needs_link_drain s = ok false`, and
`s.link.now = Machines.callNow s.last_now` with `s.last_now.val < U64.max`,
the Link is settled-quiet with both ND and ARP timers strictly in the future. -/
theorem linkSettledQuietAt_of_needs_link_drain_false {R MB : Usize} {s : Stack R MB}
    (hr : LowerStackReady s)
    (hidle : tx.Stack.needs_link_drain s = ok false)
    (hclk : s.link.now = Machines.callNow s.last_now)
    (hlt : s.last_now.val < U64.max) :
    LinkSettledQuietAt s.link s.last_now ∧
      s.link.now < s.link.due ∧ s.link.now < s.link.arp_due ∧ s.link.owed_len = 0#usize := by
  unfold tx.Stack.needs_link_drain at hidle
  have hcond := Library.ok_inj hidle
  have hEqNow : s.link.now = s.last_now := by
    rw [hclk, Machines.callNow_of_lt hlt]
  have hnotOwed : ¬ (0#usize < s.link.owed_len) := by
    intro hpos
    have : (decide (0#usize < s.link.owed_len) || decide (s.link_due ≤ s.last_now)) = true := by
      simp [hpos]
    rw [this] at hcond; cases hcond
  have hnotDue : ¬ (s.link_due ≤ s.last_now) := by
    intro hle
    have : (decide (0#usize < s.link.owed_len) || decide (s.link_due ≤ s.last_now)) = true := by
      simp [hle]
    rw [this] at hcond; cases hcond
  have hempty : s.link.owed_len = 0#usize := by
    apply UScalar.eq_of_val_eq
    change s.link.owed_len.val = 0
    have h0 : ¬ (0 < s.link.owed_len.val) := hnotOwed
    omega
  have hltDue : s.last_now.val < s.link_due.val := Nat.lt_of_not_ge hnotDue
  have hdueMin := hr.linkDue
  have hnd : s.link.now < s.link.due := by
    change s.link.now.val < s.link.due.val
    rw [hEqNow]; omega
  have harp : s.link.now < s.link.arp_due := by
    change s.link.now.val < s.link.arp_due.val
    rw [hEqNow]; omega
  exact ⟨⟨hclk, hnd, hempty, Or.inl harp⟩, hnd, harp, hempty⟩

/-! ## Section 2: Component Link field-preservation leaves -/

/-- `Link.send_to` changes at most `neighbour_hint`. -/
theorem link_send_to_only_neighbour_hint {l l' : StackDriven.LinkState}
    {req : fictionet_interface_packets.Frame U32} {st : SendTo}
    (h : Link.send_to linkMem l req = ok (st, l')) :
    l' = { l with neighbour_hint := l'.neighbour_hint } := by
  unfold Link.send_to at h
  obtain ⟨⟨s, l1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have h1 : l1 = l' := by cases s <;> exact (Library.ok_pair_inj h).2
  subst h1
  rcases LinkEffect.prepare_header_frame linkMem l l1 req s hprep with hEq | ⟨_, hrem⟩
  · subst hEq; cases l; rfl
  · exact hrem.frame

private theorem active_at_saturating_add_gt {now delta d : U64}
    (hnow : now.val < U64.max - 1) (hpos : 0 < delta.val)
    (h : discovery.active_at (core.num.U64.saturating_add now delta) = ok d) :
    now.val < d.val := by
  unfold discovery.active_at at h
  have hsat : (core.num.U64.saturating_add now delta).val = min U64.max (now.val + delta.val) := by
    simpa [U64.max, U64.numBits] using Library.u64_saturating_add_val now delta
  by_cases htop : core.num.U64.saturating_add now delta = core.num.U64.MAX
  · rw [ite_eq_left htop] at h
    rw [LinkEffect.max_sub_one] at h
    cases Library.ok_inj h
    rw [LinkEffect.beforeNever_val]
    exact hnow
  · rw [ite_eq_right htop] at h
    cases Library.ok_inj h
    have hne : (core.num.U64.saturating_add now delta).val ≠ U64.max := fun heq =>
      htop (UScalar.eq_of_val_eq (heq.trans LinkLayerState.u64_max_val.symm))
    omega

/-- Fields read by `Link.prepare` when `now < due` and `owed_len = 0` (including
every field read by `Link.request_header` / `Link.fail_due_arp`). -/
structure LinkQuietFields (a b : StackDriven.LinkState) : Prop where
  now : a.now = b.now
  arp_due : a.arp_due = b.arp_due
  owed_len : a.owed_len = b.owed_len
  deferred : a.deferred = b.deferred
  addresses_len : a.addresses_len = b.addresses_len
  neighbours : a.neighbours = b.neighbours
  neighbours_used : a.neighbours_used = b.neighbours_used
  keep_ms : a.keep_ms = b.keep_ms
  unreachable_ms : a.unreachable_ms = b.unreachable_ms
  owed_up : a.owed_up = b.owed_up
  owed_up_start : a.owed_up_start = b.owed_up_start
  owed_up_len : a.owed_up_len = b.owed_up_len

theorem LinkQuietFields.refl (a : StackDriven.LinkState) : LinkQuietFields a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem LinkQuietFields.trans {a b c : StackDriven.LinkState}
    (h1 : LinkQuietFields a b) (h2 : LinkQuietFields b c) : LinkQuietFields a c :=
  ⟨h1.now.trans h2.now, h1.arp_due.trans h2.arp_due, h1.owed_len.trans h2.owed_len,
   h1.deferred.trans h2.deferred, h1.addresses_len.trans h2.addresses_len,
   h1.neighbours.trans h2.neighbours, h1.neighbours_used.trans h2.neighbours_used,
   h1.keep_ms.trans h2.keep_ms, h1.unreachable_ms.trans h2.unreachable_ms,
   h1.owed_up.trans h2.owed_up, h1.owed_up_start.trans h2.owed_up_start,
   h1.owed_up_len.trans h2.owed_up_len⟩

private theorem LinkQuietFields.with_nd (a : StackDriven.LinkState) (n : LinkLayerState.ArrayNd) :
    LinkQuietFields a { a with nd := n } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem note_ns_evicted_quiet {l l' : StackDriven.LinkState} {w : When}
    (h : discovery.Link.note_ns_evicted linkMem l w = ok l') :
    LinkQuietFields l l' ∧ l'.due = l.due := by
  unfold discovery.Link.note_ns_evicted at h
  pop h; cases Library.ok_inj h; exact ⟨LinkQuietFields.with_nd _ _, rfl⟩

theorem resolve_owed_na_eq_self_of_empty {l l' : StackDriven.LinkState} {now : U64}
    {dst : U128} {en : nd.Entry}
    (hempty : l.owed_len = 0#usize)
    (h : discovery.Link.resolve_owed_na linkMem l now dst en = ok l') :
    l' = l := by
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
  simp only [hempty, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte] at h
  exact (Library.ok_inj h).symm

private theorem finish_apply6_no_solicit_quiet {l l' : StackDriven.LinkState} {now : U64}
    {at_ : Usize} {place : nd.Neighbour6}
    (hempty : l.owed_len = 0#usize)
    (hns : place.want_ns = .Nothing)
    (h : discovery.Link.finish_apply6 linkMem l now at_ place = ok l') :
    LinkQuietFields l l' ∧
      (l.now < l.due → l.now < place.deadline → l'.now < l'.due) := by
  unfold discovery.Link.finish_apply6 at h
  rw [hns] at h; dsimp only at h
  simp only [Std.bind_ok, Std.uncurry_apply_pair] at h
  pop h
  simp only [not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Std.bind_ok, Std.uncurry_apply_pair] at h
  pop2 h; pop h
  obtain ⟨s1, hsched, h⟩ := Library.bind_ok_inv h
  unfold Link.schedule at hsched
  split at hsched
  · cases Library.ok_inj hsched
    have heq := resolve_owed_na_eq_self_of_empty (l := _) (by dsimp only; exact hempty) h
    subst heq
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ hdl => hdl⟩
  · cases Library.ok_inj hsched
    have heq := resolve_owed_na_eq_self_of_empty (l := _) (by dsimp only; exact hempty) h
    subst heq
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun hnd _ => hnd⟩

private theorem slice_index_ok_val {α : Type} {sl : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize sl i = ok x) :
    i.val < sl.val.length ∧ sl.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  have hget : sl[i]? = sl.val[i.val]? := rfl
  rw [hget] at h
  cases heq : sl.val[i.val]? with
  | none => rw [heq] at h; simp at h
  | some y =>
    rw [heq] at h; cases Library.ok_inj h
    exact ⟨(List.getElem?_eq_some_iff.mp heq).1, rfl⟩

private theorem slice_index_of_getElem? {α : Type} {sl : Slice α} {i : Usize} {x : α}
    (h : sl.val[i.val]? = some x) : Slice.index_usize sl i = ok x := by
  unfold Slice.index_usize
  have hget : sl[i]? = sl.val[i.val]? := rfl
  rw [hget, h]

private theorem slice_update_ok_val {α : Type} {sl sl' : Slice α} {i : Usize} {x : α}
    (h : Slice.update sl i x = ok sl') :
    i.val < sl.val.length ∧ sl'.val = sl.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rename_i hnot
    cases Library.ok_inj h
    exact ⟨(List.getElem?_eq_some_iff.mp hnot).1, by simp⟩

private theorem nd_place_addr_eq {n : LinkLayerState.ArrayNd} {addr : U128}
    {at_ len : Usize} {sl : Slice nd.Neighbour6} {row : nd.Neighbour6}
    (hpl : nd.Nd.place linkMem n addr = ok at_)
    (hlen : nd.Nd.cache_len linkMem n = ok len)
    (hne : at_ ≠ len)
    (has : linkMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref n.cache = ok sl)
    (hrow : Slice.index_usize sl at_ = ok row) :
    addr ≠ 0#u128 ∧ row.address = addr := by
  have hLoop : ∀ (idx r : Usize),
      nd.Nd.place_loop addr sl idx = ok r →
      r ≠ Slice.len sl → ∃ row', Slice.index_usize sl r = ok row' ∧ row'.address = addr := by
    apply nd.Nd.place_loop.fixpoint_induct addr sl
      (motive := fun loop => ∀ idx r, loop idx = ok r →
        r ≠ Slice.len sl → ∃ row', Slice.index_usize sl r = ok row' ∧ row'.address = addr)
    · exact Loop.answers_admissible1 _
    · intro loop ih idx r hrun hne'
      dsimp +zetaHave only at hrun
      split at hrun
      · obtain ⟨cur, hcur, hrun⟩ := Library.bind_ok_inv hrun
        split at hrun
        · rename_i heq
          cases Library.ok_inj hrun
          exact ⟨cur, hcur, heq⟩
        · pop hrun; exact ih _ r hrun hne'
      · cases Library.ok_inj hrun; exact absurd rfl hne'
  unfold nd.Nd.cache_len at hlen
  rw [has, Std.bind_ok] at hlen; cases Library.ok_inj hlen
  unfold nd.Nd.place at hpl
  rw [has, Std.bind_ok] at hpl
  by_cases hz : addr = 0#u128
  · rw [ite_eq_left hz] at hpl; cases Library.ok_inj hpl; exact absurd rfl hne
  · rw [ite_eq_right hz] at hpl
    obtain ⟨row', hrow', haddr'⟩ := hLoop 0#usize at_ hpl hne
    rw [hrow] at hrow'; cases Library.ok_inj hrow'
    exact ⟨hz, haddr'⟩

private theorem nd_place_update_same_addr {n : LinkLayerState.ArrayNd} {addr : U128}
    {at_ len : Usize} {sl sl' : Slice nd.Neighbour6} {back : Slice nd.Neighbour6 → Std.Array nd.Neighbour6 8#usize}
    {row' : nd.Neighbour6}
    (hpl : nd.Nd.place linkMem n addr = ok at_)
    (hlen : nd.Nd.cache_len linkMem n = ok len)
    (hne : at_ ≠ len)
    (has : linkMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref n.cache = ok sl)
    (hmut : linkMem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut n.cache = ok (sl, back))
    (hupd : Slice.update sl at_ row' = ok sl')
    (haddr : row'.address = addr) :
    nd.Nd.place linkMem { n with cache := back sl' } addr = ok at_ := by
  obtain ⟨hatLt, hsl'Val⟩ := slice_update_ok_val hupd
  have hlenEq : Slice.len sl' = Slice.len sl ∧ sl'.val.length = sl.val.length := by
    have hv : sl'.val.length = sl.val.length := by rw [hsl'Val, List.length_set]
    exact ⟨UScalar.eq_of_val_eq (by simp [Slice.len, hv]), hv⟩
  have hnz : addr ≠ 0#u128 := by
    unfold nd.Nd.cache_len at hlen; rw [has, Std.bind_ok] at hlen; cases Library.ok_inj hlen
    unfold nd.Nd.place at hpl; rw [has, Std.bind_ok] at hpl
    intro hz; rw [ite_eq_left hz] at hpl; cases Library.ok_inj hpl; exact hne rfl
  have hLoop : ∀ (idx r : Usize),
      nd.Nd.place_loop addr sl idx = ok r → r = at_ →
      nd.Nd.place_loop addr sl' idx = ok at_ := by
    apply nd.Nd.place_loop.fixpoint_induct addr sl
      (motive := fun loop => ∀ idx r, loop idx = ok r → r = at_ → nd.Nd.place_loop addr sl' idx = ok at_)
    · exact Loop.answers_admissible1 _
    · intro loop ih idx r hrun hrEq
      subst r
      dsimp +zetaHave only at hrun
      rw [nd.Nd.place_loop]
      rw [hlenEq.1]
      split at hrun
      · rename_i hlt
        rw [ite_eq_left hlt]
        obtain ⟨cur, hcur, hrun⟩ := Library.bind_ok_inv hrun
        by_cases hsame : idx = at_
        · subst hsame
          have hcur' : Slice.index_usize sl' idx = ok row' := by
            apply slice_index_of_getElem?
            rw [hsl'Val, List.getElem?_set_self hatLt]
          rw [hcur', Std.bind_ok, ite_eq_left haddr]
        · have hcur' : Slice.index_usize sl' idx = ok cur := by
            have hget := (slice_index_ok_val hcur).2
            have hneVal : at_.val ≠ idx.val := fun he => hsame (UScalar.eq_of_val_eq he.symm)
            apply slice_index_of_getElem?
            rw [hsl'Val, List.getElem?_set_ne hneVal, hget]
          rw [hcur', Std.bind_ok]
          split at hrun
          · rename_i heq; rw [ite_eq_left heq]; exact hrun
          · rename_i hneA; rw [ite_eq_right hneA]
            obtain ⟨next, hnext, hrun⟩ := Library.bind_ok_inv hrun
            rw [hnext, Std.bind_ok]; exact ih next at_ hrun rfl
      · rename_i hnlt
        rw [ite_eq_right hnlt]
        exact hrun
  have has' : linkMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref (back sl') = ok sl' := by
    rw [LinkLayerState.mem_cache_mut, LinkLayerState.array_as_mut_eq] at hmut
    cases Library.ok_inj hmut
    rw [LinkLayerState.mem_cache_ref]
    congr 1; apply Slice.ext
    rw [Array.val_to_slice]
    exact LinkLayerState.arrayMutBack_val n.cache sl' (by
      rw [hlenEq.2, Array.val_to_slice]; exact n.cache.property)
  unfold nd.Nd.place
  rw [has', Std.bind_ok, ite_eq_right hnz]
  unfold nd.Nd.place at hpl; rw [has, Std.bind_ok, ite_eq_right hnz] at hpl
  exact hLoop 0#usize at_ hpl rfl

theorem apply6_update_no_actions_quiet {l l' : StackDriven.LinkState} {now : U64}
    {addr : U128} {after1 : Option nd.Entry} {at_ len : Usize}
    (hempty : l.owed_len = 0#usize)
    (hpl : nd.Nd.place linkMem l.nd addr = ok at_)
    (hlen : nd.Nd.cache_len linkMem l.nd = ok len)
    (hne : at_ ≠ len)
    (hreach : ∀ en, after1 = some en → en.reach = .Stale ∨ en.reach = .Delay)
    (hdiff : ∀ sl before en,
      linkMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref l.nd.cache = ok sl →
      Slice.index_usize sl at_ = ok before →
      after1 = some en → before.entry.reach ≠ en.reach)
    (h : discovery.Link.apply6 linkMem l now addr after1 nd.NO_ACTIONS discovery.Confirmed.No = ok l') :
    LinkQuietFields l l' ∧
      (l.now < l.due → now = l.now → l.now.val < U64.max - 1 → l'.now < l'.due) ∧
      (∀ en, after1 = some en → nd.Nd.place linkMem l'.nd addr = ok at_) := by
  cases (LinkEffect.apply6_effect linkMem l now addr after1 nd.NO_ACTIONS .No l').mp h with
  | unreachable _ hq _ => simp [nd.NO_ACTIONS] at hq
  | kept settle rest =>
    cases settle.routers with
    | remove hr _ => simp [nd.NO_ACTIONS] at hr
    | keep =>
      rw [settle.place] at hpl; cases Library.ok_inj hpl
      rw [settle.size] at hlen; cases Library.ok_inj hlen
      cases rest with
      | absent _ =>
        exact ⟨LinkQuietFields.refl _, fun hnd _ _ => hnd, fun _ he => by cases he⟩
      | forget _ _ _ hnote _ _ =>
        obtain ⟨hq, hdue⟩ := note_ns_evicted_quiet hnote
        refine ⟨hq.trans (LinkQuietFields.with_nd _ _), fun hnd _ _ => ?_, fun _ he => by cases he⟩
        rw [← hq.now, hdue]; exact hnd
      | full hmiss => exact absurd hmiss hne
      | exhaustedFresh hmiss => exact absurd hmiss hne
      | evictRefused hmiss => exact absurd hmiss hne
      | fresh hmiss => exact absurd hmiss hne
      | exhaustedUpdate =>
        exact ⟨LinkQuietFields.refl _, fun hnd _ _ => hnd, fun _ _ => settle.place⟩
      | @update en sl before s2 same since deadline sent token resolved _ _ place =>
        cases place.evict with
        | note hfr => cases hfr
        | keep =>
          have hneR : before.entry.reach ≠ en.reach := hdiff sl before en place.slice place.row rfl
          have hsameF : same = false := by
            have hs := place.sameReach
            unfold discovery.same_reach at hs
            cases h1 : before.entry.reach <;> cases h2 : en.reach <;>
              simp_all [ok.injEq]
          have hmoved : LinkEffect.apply6Moved false before same = true := by
            simp [LinkEffect.apply6Moved, hsameF]
          have hwant : LinkEffect.apply6WantNs nd.NO_ACTIONS.solicit
              (LinkEffect.apply6Moved false before same) before.want_ns = .Nothing := by
            simp [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, nd.NO_ACTIONS, hmoved]
          have hres := LinkEffect.resolution_for_state linkMem place.allocation
          have hfin := place.finish
          have hqRes : LinkQuietFields l resolved := by
            rw [hres]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hdueRes : resolved.due = l.due := by rw [hres]
          have hemptyRes : resolved.owed_len = 0#usize := hqRes.owed_len.symm.trans hempty
          obtain ⟨hqFin, hdueFin⟩ := finish_apply6_no_solicit_quiet hemptyRes hwant hfin
          have hqAll : LinkQuietFields l l' := hqRes.trans hqFin
          have hndPres : l.now < l.due → now = l.now → l.now.val < U64.max - 1 → l'.now < l'.due := by
            intro hnd hnowEq hlt
            have hrestamp : LinkEffect.apply6Restamp (LinkEffect.apply6Moved false before same)
                .No en.reach nd.NO_ACTIONS.solicit = true := by
              simp [LinkEffect.apply6Restamp, hmoved]
            cases place.stamp with
            | keep hk => rw [hrestamp] at hk; cases hk
            | stamp _ hdl =>
              have hltDl : resolved.now < deadline := by
                rcases hreach en rfl with hrS | hrD
                · cases hdl with
                  | stale =>
                    change resolved.now.val < core.num.U64.MAX.val
                    rw [← hqRes.now, LinkLayerState.u64_max_val]; omega
                  | incomplete hs | reachable hs | delay hs | probe hs => rw [hrS] at hs; cases hs
                · cases hdl with
                  | delay _ hact =>
                    change resolved.now.val < deadline.val
                    rw [← hqRes.now, ← hnowEq]
                    exact active_at_saturating_add_gt (by rw [hnowEq]; exact hlt)
                      (by simp [nd.DELAY_FIRST_PROBE_TIME_MS]) hact
                  | incomplete hs | reachable hs | stale hs | probe hs => rw [hrD] at hs; cases hs
              exact hdueFin (by rw [← hqRes.now, hdueRes]; exact hnd) hltDl
          have hpl' : nd.Nd.place linkMem l'.nd addr = ok at_ := by
            unfold discovery.Link.finish_apply6 at hfin
            rw [hwant] at hfin; dsimp only at hfin
            simp only [Std.bind_ok, Std.uncurry_apply_pair] at hfin
            pop hfin
            simp only [not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Std.bind_ok, Std.uncurry_apply_pair] at hfin
            obtain ⟨⟨sl2, back⟩, hmut, hfin⟩ := Library.bind_ok_inv hfin
            simp only [Std.uncurry_apply_pair] at hfin
            obtain ⟨sl3, hupd, hfin⟩ := Library.bind_ok_inv hfin
            obtain ⟨s1, hsched, hfin⟩ := Library.bind_ok_inv hfin
            have hs1Owed : s1.owed_len = 0#usize := by
              unfold Link.schedule at hsched; split at hsched <;> (cases Library.ok_inj hsched; exact hemptyRes)
            have hndEq : l'.nd = s1.nd := congrArg (·.nd) (resolve_owed_na_eq_self_of_empty hs1Owed hfin)
            have hs1nd : s1.nd = { resolved.nd with cache := back sl3 } := by
              unfold Link.schedule at hsched; split at hsched <;> (cases Library.ok_inj hsched; rfl)
            rw [hndEq, hs1nd]
            have hresNd : resolved.nd = l.nd := by rw [hres]
            have hslEq : sl2 = sl := by
              have h1 := place.slice
              rw [← hresNd, LinkLayerState.mem_cache_ref] at h1
              rw [LinkLayerState.array_as_mut_eq] at hmut
              exact (Library.ok_pair_inj hmut).1.symm.trans (Library.ok_inj h1)
            subst hslEq
            have hplR : nd.Nd.place linkMem resolved.nd addr = ok at_ := by rw [hresNd]; exact settle.place
            have hlenR : nd.Nd.cache_len linkMem resolved.nd = ok len := by rw [hresNd]; exact settle.size
            have hasR : linkMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref resolved.nd.cache = ok sl2 := by
              rw [hresNd]; exact place.slice
            have hmutR : linkMem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut resolved.nd.cache = ok (sl2, back) := by
              rw [LinkLayerState.mem_cache_mut]; exact hmut
            exact nd_place_update_same_addr hplR hlenR hne hasR hmutR hupd rfl
          exact ⟨hqAll, hndPres, fun _ _ => hpl'⟩

/-- `discovery.Link.sending6` on an empty owed queue (`l.owed_len = 0#usize`)
preserves all quiet-prepare fields (`now`, `arp_due`, `owed_len`, `deferred`,
ARP cache, and `owed_up`), and keeps `now < due` whenever `l.now.val < U64.max - 1`. -/
theorem link_sending6_preserves_quiet_fields {l l' : StackDriven.LinkState}
    {addr dst : U128}
    (hempty : l.owed_len = 0#usize)
    (h : discovery.Link.sending6 linkMem l l.now addr dst = ok l') :
    LinkQuietFields l l' ∧ (l.now < l.due → l.now.val < U64.max - 1 → l'.now < l'.due) := by
  unfold discovery.Link.sending6 at h
  pop h; split at h
  · cases Library.ok_inj h; exact ⟨LinkQuietFields.refl _, fun hnd _ => hnd⟩
  · pop h; pop h
    obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have hq1 : LinkQuietFields l s1 ∧ s1.due = l.due := by
      split at hs1
      · pop hs1; cases Library.ok_inj hs1; exact ⟨LinkQuietFields.with_nd _ _, rfl⟩
      · cases Library.ok_inj hs1; exact ⟨LinkQuietFields.refl _, rfl⟩
    have hempty1 : s1.owed_len = 0#usize := hq1.1.owed_len.symm.trans hempty
    obtain ⟨at_, hpl, h⟩ := Library.bind_ok_inv h
    obtain ⟨len, hlen, h⟩ := Library.bind_ok_inv h
    by_cases hmiss : at_ = len
    · rw [ite_eq_left hmiss] at h; cases Library.ok_inj h
      exact ⟨hq1.1, fun hnd _ => by rw [← hq1.1.now, hq1.2]; exact hnd⟩
    · rw [ite_eq_right hmiss] at h
      obtain ⟨sl, has, h⟩ := Library.bind_ok_inv h
      obtain ⟨n, hrow, h⟩ := Library.bind_ok_inv h
      have haddrEq : n.address = addr := (nd_place_addr_eq hpl hlen hmiss has hrow).2
      obtain ⟨⟨r, b3⟩, hb3, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨w, b4⟩, hb4, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
      have hStep2 : LinkQuietFields s1 s2 ∧
          (s1.now < s1.due → s1.now.val < U64.max - 1 → s2.now < s2.due) ∧
          (∀ sl2 n1,
            linkMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s2.nd.cache = ok sl2 →
            Slice.index_usize sl2 at_ = ok n1 →
            n1.entry.reach = .Stale → nd.Nd.place linkMem s2.nd addr = ok at_) := by
        by_cases hrun2 : (b3 && b4) = true
        · rw [ite_eq_left hrun2] at hs2
          have hb3t : b3 = true := (Bool.and_eq_true _ _).mp hrun2 |>.1
          have hrReach : n.entry.reach = .Reachable ∧ r = .Reachable := by
            cases hr0 : n.entry.reach <;> rw [hr0] at hb3 <;>
              (obtain ⟨hr1, hr2⟩ := Library.ok_pair_inj hb3
               first | (rw [hb3t] at hr2; exact absurd hr2 (by decide)) | exact ⟨rfl, hr1.symm⟩)
          unfold discovery.Link.neighbour_timer at hs2
          dsimp only at hs2
          rw [haddrEq] at hs2
          by_cases hfail : n.failed = true
          · rw [ite_eq_left hfail] at hs2
            obtain ⟨hq2, hnd2, _⟩ := apply6_update_no_actions_quiet hempty1 hpl hlen hmiss
              (fun _ he => by cases he) (fun _ _ _ _ _ he => by cases he) hs2
            refine ⟨hq2, fun hnd hlt => hnd2 hnd hq1.1.now hlt, ?_⟩
            intro sl2 n1 has2 hrow2 hStale
            cases (LinkEffect.apply6_effect linkMem s1 l.now addr none nd.NO_ACTIONS .No s2).mp hs2 with
            | unreachable _ hq _ => simp [nd.NO_ACTIONS] at hq
            | kept settle rest =>
              cases settle.routers with
              | remove hr _ => simp [nd.NO_ACTIONS] at hr
              | keep =>
                have hpl' := hpl; rw [settle.place] at hpl'; cases Library.ok_inj hpl'
                have hlen' := hlen; rw [settle.size] at hlen'; cases Library.ok_inj hlen'
                cases rest with
                | absent hna =>
                  have hlt_at : at_.val < sl.val.length := (slice_index_ok_val hrow).1
                  unfold nd.Nd.cache_len at hlen; rw [has, Std.bind_ok] at hlen; cases Library.ok_inj hlen
                  exact absurd hlt_at (by simpa [Slice.len] using hna)
                | @forget _ _ s2f _ sl3 _ _ _ _ hnote hmut hupd =>
                  have hrow_no : n1 = nd.NO_NEIGHBOUR6 := by
                    obtain ⟨hltU, hsl3Val⟩ := slice_update_ok_val hupd
                    rw [LinkLayerState.mem_cache_mut, LinkLayerState.array_as_mut_eq] at hmut
                    cases Library.ok_inj hmut
                    rw [LinkLayerState.mem_cache_ref] at has2
                    cases Library.ok_inj has2
                    have hvalEq : (LinkLayerState.arrayMutBack s2f.nd.cache sl3).val =
                        List.set s2f.nd.cache.val at_.val nd.NO_NEIGHBOUR6 := by
                      have hb := LinkLayerState.arrayMutBack_val s2f.nd.cache sl3
                        (by rw [hsl3Val, List.length_set, Array.val_to_slice]; exact s2f.nd.cache.property)
                      simpa [Array.val_to_slice] using hb.trans hsl3Val
                    have hget2 := (slice_index_ok_val hrow2).2
                    rw [Array.val_to_slice, hvalEq, List.getElem?_set_self (by simpa [Array.val_to_slice] using hltU)] at hget2
                    exact (Option.some.inj hget2).symm
                  rw [hrow_no] at hStale; simp [nd.NO_NEIGHBOUR6] at hStale
          · rw [ite_eq_right hfail, hrReach.2] at hs2
            pop hs2; split at hs2
            · unfold nd.nud_step at hs2
              dsimp only at hs2
              simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, nd.in_state] at hs2
              obtain ⟨hq2, hnd2, hpl2⟩ := apply6_update_no_actions_quiet hempty1 hpl hlen hmiss
                (fun en he => Or.inl (by cases he; rfl))
                (fun sl0 b0 en has0 hr0 he => by
                  rw [has] at has0; cases Library.ok_inj has0
                  rw [hrow] at hr0; cases Library.ok_inj hr0
                  cases he; rw [hrReach.1]; intro hcon; cases hcon)
                hs2
              exact ⟨hq2, fun hnd hlt => hnd2 hnd hq1.1.now hlt, fun _ _ _ _ _ => hpl2 _ rfl⟩
            · cases Library.ok_inj hs2
              exact ⟨LinkQuietFields.refl _, fun hnd _ => hnd, fun _ _ _ _ _ => hpl⟩
        · rw [ite_eq_right hrun2] at hs2; cases Library.ok_inj hs2
          exact ⟨LinkQuietFields.refl _, fun hnd _ => hnd, fun _ _ _ _ _ => hpl⟩
      have hempty2 : s2.owed_len = 0#usize := hStep2.1.owed_len.symm.trans hempty1
      obtain ⟨sl2, has2, h⟩ := Library.bind_ok_inv h
      obtain ⟨n1, hrow2, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨r1, b5⟩, hb5, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      by_cases hrun3 : b5 = true
      · rw [ite_eq_left hrun3] at h
        have hrStale : n1.entry.reach = .Stale ∧ r1 = .Stale := by
          cases hr0 : n1.entry.reach <;> rw [hr0] at hb5 <;>
            (obtain ⟨hr1, hr2⟩ := Library.ok_pair_inj hb5
             first | (rw [hrun3] at hr2; exact absurd hr2 (by decide)) | exact ⟨rfl, hr1.symm⟩)
        unfold nd.nud_step at h
        rw [hrStale.2] at h
        simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, nd.in_state] at h
        have has2' : linkMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s2.nd.cache = ok sl2 := by
          rw [LinkLayerState.mem_cache_ref, ← LinkLayerState.array_as_ref_eq]; exact has2
        have hpl2 := hStep2.2.2 sl2 n1 has2' hrow2 hrStale.1
        have hlen2 : nd.Nd.cache_len linkMem s2.nd = ok len := by
          unfold nd.Nd.cache_len at hlen ⊢
          rw [LinkLayerState.mem_cache_ref, Std.bind_ok] at hlen ⊢
          cases Library.ok_inj hlen
          simp [Array.to_slice, Slice.len]
        obtain ⟨hq3, hnd3, _⟩ := apply6_update_no_actions_quiet hempty2 hpl2 hlen2 hmiss
          (fun en he => Or.inr (by cases he; rfl))
          (fun sl0 b0 en has0 hr0 he => by
            rw [has2'] at has0; cases Library.ok_inj has0
            rw [hrow2] at hr0; cases Library.ok_inj hr0
            cases he; rw [hrStale.1]; intro hcon; cases hcon)
          h
        refine ⟨(hq1.1.trans hStep2.1).trans hq3, fun hnd hlt => ?_⟩
        have hnd1 : s1.now < s1.due := by rw [← hq1.1.now, hq1.2]; exact hnd
        have hnd2 := hStep2.2.1 hnd1 (by rw [← hq1.1.now]; exact hlt)
        exact hnd3 hnd2 (hq1.1.now.trans hStep2.1.now)
          (by rw [← hStep2.1.now, ← hq1.1.now]; exact hlt)
      · rw [ite_eq_right hrun3] at h; cases Library.ok_inj h
        refine ⟨hq1.1.trans hStep2.1, fun hnd hlt => ?_⟩
        have hnd1 : s1.now < s1.due := by rw [← hq1.1.now, hq1.2]; exact hnd
        exact hStep2.2.1 hnd1 (by rw [← hq1.1.now]; exact hlt)

/-- `Link.wrap_resolved` preserves `LinkSettledQuietAt` unconditionally on bare
IP or IPv4 hops, and under `(Machines.callNow tick).val < U64.max - 1` on
Ethernet IPv6 hops. -/
theorem link_wrap_resolved_keeps_settled_quiet {l l' : StackDriven.LinkState} {tick : U64}
    {req : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    {out out' : Slice U8}
    (h : Link.wrap_resolved linkMem l tick req mac out = ok (l', out'))
    (hq : LinkSettledQuietAt l tick)
    (hlt : (∀ a, req.next_hop = .V6 a → (Machines.callNow tick).val < U64.max - 1)) :
    LinkSettledQuietAt l' tick := by
  cases LinkEffect.wrap_resolved_to_run linkMem h with
  | bare _ => exact hq
  | v4 _ _ _ _ => exact hq
  | v6 _ hhop hwrap _ _ =>
    unfold Link.wrapping6 at hwrap
    obtain ⟨s1, hadv, hwrap1⟩ := Library.bind_ok_inv hwrap
    have hs1Eq : s1 = l := by
      rw [LinkEffect.advance_eq] at hadv
      cases Library.ok_inj hadv
      unfold LinkEffect.advancedLink LinkEffect.advancedNow
      have hcc : Machines.callNow (Machines.callNow tick) = Machines.callNow tick :=
        Machines.callNow_callNow tick
      rw [hcc, ← hq.clock]; simp
    subst hs1Eq
    obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hwrap1
    obtain ⟨hf, hnd⟩ := link_sending6_preserves_quiet_fields hq.empty hsend
    refine ⟨hf.now.symm.trans hq.clock,
      hnd hq.ndFuture (by rw [hq.clock]; exact hlt _ hhop),
      hf.owed_len.symm.trans hq.empty, ?_⟩
    rcases hq.arpQuiet with harp | hdef
    · left; rw [← hf.now, ← hf.arp_due]; exact harp
    · right
      unfold Link.deferred_now at hdef ⊢
      rw [← hf.deferred, ← hf.now]; exact hdef


#print axioms LinkSettledQuietAt.prepare_none
#print axioms tick_lt_sub_one_of_le_max_instant_ms
#print axioms linkSettledQuietAt_of_needs_link_drain_false
#print axioms link_send_to_only_neighbour_hint
#print axioms link_sending6_preserves_quiet_fields
#print axioms link_wrap_resolved_keeps_settled_quiet

end StackGlue.Poll
