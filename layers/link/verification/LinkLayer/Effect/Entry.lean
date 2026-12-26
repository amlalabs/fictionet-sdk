import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Effect.WriteRequest
import LinkLayer.Effect.RequestHeader
import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Effect.Entry.Sending
import LinkLayer.Effect.Medium
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.ArpFrame
import LinkLayer.Lemmas.Nd.NowRs
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.Apply6

/-! # The composite entry points keep what their steps keep

`wrap_resolved`, `wrap`, `call`, `want`, `prepare`, `emit`, `unsent`,
`pull` and `arrive` keep any property of the link that their steps keep
(`Keeper`): the steps that keep the ARP table, and the ones that write it
(`destination_for_send`, `resolve4`, `request_header`, `write_request`,
`fail_due_arp`, `arp`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerArp

/-- What a property of the link needs to be kept by the composite entry
points: kept by every step that writes neither the ARP table nor the clock (`StepKept`), and
by each step that writes the table. The clock's move to a time keeps it when `told` holds of the time. An ARP packet keeps it when `heard` holds of the packet; every packet, unless
said. A notice that IP takes keeps it when `taken` holds, and a step that gives or takes an IPv4 address when `moved`
does; they do, unless said. -/
structure Keeper (P : ArrayLink → Prop) (heard : Slice U8 → Prop := fun _ => True) (taken : Prop := True)
    (moved : Prop := True) (told : U64 → Prop := fun _ => True) : Prop where
  advance : ∀ {a : ArrayLink} {now : U64}, told now → P a → P (LinkEffect.advancedLink a now)
  unch : ∀ {a b : ArrayLink}, P a → ArpCacheUnchanged a b → StepKept a b moved → P b
  dfs : ∀ {a b : ArrayLink} {hop : fictionet_core.addresses.Address}
    {o : Option (Std.Array U8 6#usize)}, P a → Link.destination_for_send Mem a hop = ok (o, b) → P b
  resolve4 : ∀ {a b : ArrayLink} {now : U64} {address : U32}, P a → now.val ≤ a.now.val →
    Link.resolve4 Mem a now address = ok b → P b
  requestHeader : ∀ {a b : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}, P a →
    Link.request_header Mem a = ok (o, b) → P b
  writeRequest : ∀ {a b : ArrayLink} {out out' : Slice U8}, P a →
    Link.write_request Mem a out = ok (b, out') → P b
  failDueArp : ∀ {a b : ArrayLink} {now : U64}, P a → now.val ≤ a.now.val →
    Link.fail_due_arp Mem a now = ok b → P b
  arp : ∀ {a b : ArrayLink} {now : U64} {p : Slice U8}, heard p → P a → Link.arp Mem a now p = ok b → P b
  notice : ∀ {a : ArrayLink} {left : Usize}, taken → left.val ≤ a.owed_up_len.val → P a →
    P { a with owed_up_len := left }

/-- `unch`, from the step alone. -/
theorem Keeper.step {P : ArrayLink → Prop} {heard : Slice U8 → Prop} {taken moved : Prop} {told : U64 → Prop}
    (K : Keeper P heard taken moved told) {a b : ArrayLink} {own : Prop}
    (old : P a) (kept : StepKept a b own) (may : own → moved := by exact False.elim) : P b :=
  K.unch old kept.unchanged (kept.mono may)

/-- `advance`, from the call. -/
theorem Keeper.advanced {P : ArrayLink → Prop} {heard : Slice U8 → Prop} {taken moved : Prop} {told : U64 → Prop}
    (K : Keeper P heard taken moved told) {a b : ArrayLink} {now : U64} (old : P a)
    (run : Link.advance Mem a now = ok b) (time : told now := by trivial) : P b :=
  Library.ok_inj ((LinkEffect.advance_eq Mem a now).symm.trans run) ▸ K.advance time old

/-- The calls of the sending side keep it too. -/
theorem Keeper.sending {P : ArrayLink → Prop} {heard : Slice U8 → Prop} {taken moved : Prop} {told : U64 → Prop}
    (K : Keeper P heard taken moved told) {now : U64} (time : told now := by trivial) : SendKeeper now P where
  advance := K.advance time
  dfs := K.dfs
  step _ old step := by
    cases step with
    | quiet step => exact K.step old step.kept
    | resolve4 run => exact K.resolve4 old (Nat.le_refl _) run
    | requestHeader run => exact K.requestHeader old run
    | writeRequest run => exact K.writeRequest old run
    | failDueArp clock run => exact K.failDueArp old clock run

/-- Two properties that every step keeps are kept together. -/
theorem Keeper.both {P Q : ArrayLink → Prop} {heard : Slice U8 → Prop} {taken moved : Prop} {told : U64 → Prop}
    (p : Keeper P heard taken moved told) (q : Keeper Q heard taken moved told) :
    Keeper (fun s => P s ∧ Q s) heard taken moved told where
  advance time h := ⟨p.advance time h.1, q.advance time h.2⟩
  unch h same step := ⟨p.unch h.1 same step, q.unch h.2 same step⟩
  dfs h run := ⟨p.dfs h.1 run, q.dfs h.2 run⟩
  resolve4 h clock run := ⟨p.resolve4 h.1 clock run, q.resolve4 h.2 clock run⟩
  requestHeader h run := ⟨p.requestHeader h.1 run, q.requestHeader h.2 run⟩
  writeRequest h run := ⟨p.writeRequest h.1 run, q.writeRequest h.2 run⟩
  failDueArp h clock run := ⟨p.failDueArp h.1 clock run, q.failDueArp h.2 clock run⟩
  arp said h run := ⟨p.arp said h.1 run, q.arp said h.2 run⟩
  notice took fewer h := ⟨p.notice took fewer h.1, q.notice took fewer h.2⟩

private theorem wrapping6_arp_unchanged {s s' : ArrayLink} {now : U64} {hop : U128}
    {out : Slice U8} (h : Link.wrapping6 Mem s now hop out = ok s') : ArpCacheUnchanged s s' := by
  unfold Link.wrapping6 at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  exact (advance_arp_unchanged hs1).trans (sending6_step_kept h).unchanged

theorem wrap_resolved_arp_unchanged {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {to_ : Std.Array U8 6#usize}
    {out out' : Slice U8}
    (h : Link.wrap_resolved Mem s now req to_ out = ok (s', out')) : ArpCacheUnchanged s s' := by
  unfold Link.wrap_resolved at h
  obtain ⟨medium, _, read, h⟩ := bind_pair_ok_elim h
  rw [LinkEffect.medium_read read] at h
  split at h
  · exact (Library.ok_pair_inj h).1 ▸ .refl s
  · cases hop : req.next_hop with
    | V4 hop4 =>
      rw [hop] at h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      exact (Library.ok_pair_inj h).1 ▸ .refl s
    | V6 hop6 =>
      rw [hop] at h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨wrapped, wrap, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [← (Library.ok_pair_inj h).1]
      exact wrapping6_arp_unchanged wrap

theorem call_preserves {P : ArrayLink → Prop} {heard : Slice U8 → Prop} {taken : Prop} {told : U64 → Prop}
    (K : Keeper P heard taken (told := told)) {s s' : ArrayLink} {now : U64}
    {c : fictionet_interface_packets.LinkCall} {ans : fictionet_interface_packets.LinkAnswer}
    (coh : P s) (h : Link.call Mem s now c = ok (ans, s')) (time : told now := by trivial) : P s' := by
  unfold Link.call at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 := K.advanced coh hs1 time
  cases c with
  | Address4 _ =>
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact K.step coh1 (address4_step_kept hs2) id
  | Address _ =>
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact K.step coh1 (request_step_kept hs2)
  | Confirm _ =>
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact K.step coh1 (confirm6_step_kept hs2)
  | Report _ =>
    obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1)
  | Parameters =>
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1

/-- The rows an output may change, read at any common clock. A pair survives,
and a request stamp either has the same earlier owner or is in a pending row
whose native sent count is positive. -/
structure ArpOutputRows (before after : ArrayLink) : Prop where
  pairs : ∀ (at_ : U64) entry, ArpEntryHasRow { before with now := at_ } entry →
    ArpEntryHasRow { after with now := at_ } entry
  requests : ∀ row ∈ after.neighbours.val, ∀ at_ : U64, row.asked = .At at_ →
    (∃ old ∈ before.neighbours.val, old.address = row.address ∧ old.asked = .At at_) ∨
    (LinkEffect.isPending row.kept ∧ 0 < row.sent.val)

/-- An upper call may move the clock, but it never writes an ARP row. -/
theorem call_keeps_arp_rows {s next : ArrayLink} {now : U64}
    {q : fictionet_interface_packets.LinkCall} {answer : fictionet_interface_packets.LinkAnswer}
    (run : Link.call Mem s now q = ok (answer, next)) : next.neighbours = s.neighbours := by
  unfold Link.call at run
  obtain ⟨advanced, tick, run⟩ := bind_ok_elim run
  have rows := (advance_arp_unchanged tick).1
  cases q with
  | Address4 _ =>
    obtain ⟨other, write, run⟩ := bind_ok_elim run
    obtain rfl := (Library.ok_pair_inj run).2
    exact (address4_step_kept write).unchanged.1.trans rows
  | Address _ =>
    obtain ⟨other, write, run⟩ := bind_ok_elim run
    obtain rfl := (Library.ok_pair_inj run).2
    exact (request_step_kept write).unchanged.1.trans rows
  | Confirm _ =>
    obtain ⟨other, write, run⟩ := bind_ok_elim run
    obtain rfl := (Library.ok_pair_inj run).2
    exact (confirm6_step_kept write).unchanged.1.trans rows
  | Report _ =>
    obtain ⟨found, _, run⟩ := bind_ok_elim run
    cases found <;> (obtain rfl := (Library.ok_pair_inj run).2; exact rows)
  | Parameters =>
    obtain ⟨_, _, run⟩ := bind_ok_elim run
    obtain rfl := (Library.ok_pair_inj run).2
    exact rows

theorem ArpOutputRows.of_rows {before after : ArrayLink} (rows : after.neighbours = before.neighbours) :
    ArpOutputRows before after := by
  refine ⟨fun at_ entry held => by simpa only [ArpEntryHasRow, rows] using held, ?_⟩
  intro row member at_ stamp
  exact .inl ⟨row, rows ▸ member, rfl, stamp⟩

/-- Wrapping a transport frame reads a next-hop row but changes no ARP row. -/
theorem wrap_arp_rows {before after : ArrayLink} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {out octets : Slice U8}
    (native : linkLayer.wrap before now request out = ok (after, octets)) : ArpOutputRows before after := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem before now request out =
    ok (after, octets) at native
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at native
  obtain ⟨_, _, _, native⟩ := bind_pair_ok_elim native
  split at native
  · rw [ok.injEq, Prod.mk.injEq] at native
    exact .of_rows (native.1 ▸ rfl)
  · obtain ⟨link, selected, lookup, native⟩ := bind_pair_ok_elim native
    have rows : selected.neighbours = before.neighbours := by
      cases (LinkEffect.destination_for_send_to_run Mem lookup) with
      | kept => rfl
      | remembered _ _ remembered =>
        rw [((LinkEffect.remember_neighbour_effect Mem _ _ _).mp remembered).frame]
    cases link with
    | none =>
      rw [ok.injEq, Prod.mk.injEq] at native
      exact .of_rows (native.1 ▸ rows)
    | some _ =>
      exact .of_rows ((wrap_resolved_arp_unchanged native).1.trans rows)

private theorem write_request_arp_rows {a b : ArrayLink} {out octets : Slice U8}
    (native : Link.write_request Mem a out = ok (b, octets)) : ArpOutputRows a b := by
  obtain ⟨index, end_, wanted, size, same, changed⟩ := LinkEffect.write_request_effect Mem native
  by_cases submitted : index = end_
  · cases same submitted
    exact .of_rows rfl
  · obtain ⟨buffer, back, borrowed, old, put, sent, indexed, rows, count⟩ :=
      (changed submitted).counted_rows
    rw [mem_nb_mut] at borrowed
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj borrowed
    obtain ⟨_, found, stored⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours index old put indexed
    have wrote := (congrArg (·.val) rows).trans (stored _)
    obtain ⟨candidate, ready⟩ := wanted_spec a a.now
    have sameIndex := Library.ok_inj (ready.run.symm.trans wanted)
    subst candidate
    have n : end_ = 8#usize := Library.ok_inj (size.symm.trans (neighbours_len_eq a))
    have below : index.val < 8 := by
      have le := ready.idx_le
      have different : index.val ≠ 8 := fun same => submitted (UScalar.eq_of_val_eq (by rw [n]; exact same))
      omega
    obtain ⟨_, picked, pick, pending, _, _, _⟩ := ready.found below
    obtain rfl := Option.some.inj (pick.symm.trans found)
    constructor
    · intro at_ entry held
      obtain ⟨row, member, resolved, live, address⟩ := held
      obtain ⟨slot, inside, indexed⟩ := List.getElem_of_mem member
      have selected : a.neighbours.val[slot]? = some row :=
        (List.getElem?_eq_getElem inside).trans (congrArg some indexed)
      have different : index.val ≠ slot := by
        intro eq
        rw [← eq, found] at selected
        cases Option.some.inj selected
        exact LinkEffect.isPending_ne_resolved pending resolved
      refine ⟨row, List.mem_of_getElem? (i := slot) ?_, resolved, live, address⟩
      rw [wrote, List.getElem?_set_ne different]
      exact selected
    · intro row member at_ stamp
      rw [wrote] at member
      rcases List.mem_or_eq_of_mem_set member with prior | rfl
      · exact .inl ⟨row, prior, rfl, stamp⟩
      · exact .inr ⟨rfl, show 0 < sent.val from by rw [count]; exact Nat.zero_lt_succ _⟩

/-- The native emit either keeps the ARP rows or performs its actual request write. -/
theorem emit_arp_rows {before after : ArrayLink} {now : U64} {out octets : Slice U8}
    (native : linkLayer.emit before now out = ok (after, octets)) : ArpOutputRows before after := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem before now out =
    ok (after, octets) at native
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at native
  obtain ⟨advanced, clock, native⟩ := bind_ok_elim native
  have first := (advance_arp_unchanged clock).1
  split at native
  · obtain ⟨_, ready, native⟩ := bind_triple_ok_elim native
    obtain ⟨_, didNd, native⟩ := native
    have rows := (write_nd_ready_step_kept didNd).unchanged.1.trans first
    split at native
    · rw [ok.injEq, Prod.mk.injEq] at native
      exact .of_rows (native.1 ▸ rows)
    · obtain ⟨pairs, remembered⟩ := write_request_arp_rows native
      refine ⟨fun at_ entry held => pairs at_ entry (by simpa only [ArpEntryHasRow, rows] using held), ?_⟩
      intro row member at_ stamp
      rcases remembered row member at_ stamp with ⟨old, prior, same, asked⟩ | written
      · exact .inl ⟨old, rows ▸ prior, same, asked⟩
      · exact .inr written
  · obtain ⟨owed, ready, popped, native⟩ := bind_pair_ok_elim native
    have rows := (pop_owed_step_kept popped).unchanged.1.trans first
    cases owed with
    | Arp _ =>
      obtain ⟨_, _, done⟩ := bind_ok_elim native
      rw [ok.injEq, Prod.mk.injEq] at done
      exact .of_rows (done.1 ▸ rows)
    | Nd _ =>
      obtain ⟨_, _, native⟩ := bind_ok_elim native
      obtain ⟨_, _, _, native⟩ := bind_pair_ok_elim native
      obtain ⟨_, _, done⟩ := bind_ok_elim native
      rw [ok.injEq, Prod.mk.injEq] at done
      exact .of_rows (done.1 ▸ rows)

/-- The part of output that the ARP record must justify. A newly stamped
row is a pending request with a positive native attempt count. -/
structure ArpOutputRecord (before after : ArrayLink) : Prop where
  pairs : ∀ (at_ : U64) entry, ArpEntryHasRow { before with now := at_ } entry →
    ArpEntryHasRow { after with now := at_ } entry
  requests : ∀ q, ArpRequestsRecorded before q →
    ∀ row ∈ after.neighbours.val, ∀ at_ : U64, row.asked = .At at_ →
      (bytes4 row.address, at_.val) ∈ q.arp.asked ∨ (LinkEffect.isPending row.kept ∧ 0 < row.sent.val)

theorem ArpOutputRows.to_record {before after : ArrayLink} (rows : ArpOutputRows before after) :
    ArpOutputRecord before after := by
  refine ⟨rows.pairs, ?_⟩
  intro q record row member time stamp
  rcases rows.requests row member time stamp with ⟨old, inside, named, asked⟩ | changed
  · exact .inl (named ▸ record old inside time asked)
  · exact .inr changed

private theorem drop_unsent_arp_record {before after : ArrayLink} {now : U64}
    (native : Link.drop_unsent Mem before now = ok after) : ArpOutputRecord before after := by
  have unchanged : ArpOutputRecord before before := (ArpOutputRows.of_rows rfl).to_record
  have output {out octets : Slice U8} (emit : linkLayer.emit before now out = ok (after, octets)) :
      ArpOutputRecord before after := (emit_arp_rows emit).to_record
  unfold Link.drop_unsent at native
  split at native
  · obtain ⟨_, _, native⟩ := bind_ok_elim native
    split at native
    · obtain ⟨_, _, native⟩ := bind_ok_elim native
      dsimp only at native
      split at native
      · obtain ⟨_, _, _, native⟩ := bind_pair_ok_elim native
        obtain ⟨_, _, emitted, exactState⟩ := bind_pair_ok_elim native
        obtain rfl := Library.ok_inj exactState
        exact output emitted
      · obtain rfl := Library.ok_inj native
        exact unchanged
    · obtain ⟨_, ready, header, native⟩ := bind_pair_ok_elim native
      have pairs (at_ : U64) entry (member : ArpEntryHasRow { before with now := at_ } entry) :
          ArpEntryHasRow { ready with now := at_ } entry := by
        cases (LinkEffect.request_header_effect Mem _ _ _).mp header with
        | early => exact member
        | scanned _ fail scan =>
          have held := (LinkLayerArp.fail_due_arp_keeps_record_at fail).1 entry member
          rw [scan.frame]
          exact held
      have requests (q : _root_.Link.Calls.State) (prior : ArpRequestsRecorded before q) :
          ArpRequestsRecorded ready q := by
        cases (LinkEffect.request_header_effect Mem _ _ _).mp header with
        | early => exact prior
        | scanned _ fail scan =>
          rw [scan.frame]
          exact (LinkLayerArp.fail_due_arp_keeps_record (q := q) fail).2 prior
      dsimp only at native
      split at native
      · obtain ⟨_, _, native⟩ := bind_ok_elim native
        split at native
        · obtain ⟨_, _, _, native⟩ := bind_pair_ok_elim native
          obtain ⟨_, _, emitted, exactState⟩ := bind_pair_ok_elim native
          obtain rfl := Library.ok_inj exactState
          have wrote := (emit_arp_rows emitted).to_record
          exact ⟨fun at_ entry held => wrote.pairs at_ entry (pairs at_ entry held),
            fun q prior => wrote.requests q (requests q prior)⟩
        · obtain rfl := Library.ok_inj native
          exact ⟨pairs, fun q prior row inside time stamp => .inl (requests q prior row inside time stamp)⟩
      · obtain rfl := Library.ok_inj native
        exact ⟨pairs, fun q prior row inside time stamp => .inl (requests q prior row inside time stamp)⟩
  · obtain ⟨_, _, native⟩ := bind_ok_elim native
    obtain ⟨_, _, native⟩ := bind_ok_elim native
    obtain ⟨_, _, native⟩ := bind_ok_elim native
    obtain ⟨_, _, native⟩ := bind_ok_elim native
    dsimp only at native
    split at native
    · obtain ⟨_, _, _, native⟩ := bind_pair_ok_elim native
      obtain ⟨_, _, emitted, exactState⟩ := bind_pair_ok_elim native
      obtain rfl := Library.ok_inj exactState
      exact output emitted
    · obtain rfl := Library.ok_inj native
      exact unchanged

/-- A discarded prepared frame follows the native unsent path, including
the internal ARP attempt and the case where only DAD reacted. -/
theorem unsent_arp_record {before after : ArrayLink} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (native : linkLayer.unsent before now why = ok after) : ArpOutputRecord before after := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem before now why = ok after at native
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at native
  obtain ⟨advanced, stepped, native⟩ := bind_ok_elim native
  have start := (ArpOutputRows.of_rows (advance_arp_unchanged stepped).1).to_record
  have finish (out : ArpOutputRecord advanced after) : ArpOutputRecord before after := by
    refine ⟨fun at_ entry held => out.pairs at_ entry (start.pairs at_ entry held), ?_⟩
    intro q prior
    have known := prior.same (congrArg (·.val) (advance_arp_unchanged stepped).1)
    exact out.requests q known
  split at native
  · obtain ⟨_, _, native⟩ := bind_ok_elim native
    split at native
    · exact finish ((ArpOutputRows.of_rows (dad_refused_step_kept native).unchanged.1).to_record)
    · exact finish (drop_unsent_arp_record native)
  · exact finish (drop_unsent_arp_record native)

#print axioms unsent_arp_record

theorem pull_owed_preserves {P : ArrayLink → Prop} {heard : Slice U8 → Prop} {moved : Prop} {told : U64 → Prop}
    (K : Keeper P heard (moved := moved) (told := told)) {s s' : ArrayLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (coh : P s) (h : Link.pull_owed Mem s now = ok (p, s')) (time : told now := by trivial) : P s' := by
  cases (LinkEffect.pull_owed_effect Mem _ _ _ _).mp h with
  | nothing passes => exact (swept_advanced (K.sending time) coh passes).holds
  | up passes _ _ places next count retry =>
    exact K.step (K.notice trivial (by omega) (swept_advanced (K.sending time) coh passes).holds) (pop_owed_up_step_kept places next retry)

theorem pull_preserves {P : ArrayLink → Prop} {heard : Slice U8 → Prop} {moved : Prop} {told : U64 → Prop}
    (K : Keeper P heard (moved := moved) (told := told)) {s s' : ArrayLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (coh : P s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Mem s now = ok (p, s')) (time : told now := by trivial) : P s' := by
  by_cases quiet : LinkEffect.Quiet s now
  · rw [LinkEffect.pull_quiet Mem quiet, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
  · rw [LinkEffect.pull_busy Mem quiet] at h; exact pull_owed_preserves K coh h time

theorem arp_frame_preserves {P : ArrayLink → Prop} {heard : Slice U8 → Prop} {taken moved : Prop} {told : U64 → Prop}
    (K : Keeper P heard taken moved told) {s s' : ArrayLink} {p : Slice U8}
    (said : heard p) (coh : P s) (h : Link.arp_frame Mem s p = ok s') : P s' := by
  exact LinkEffect.arp_frame_preserves coh (fun c run => K.step c (timers_step_kept run))
    (fun c run => K.step c (prune_owed_step_kept run)) (K.arp said) h

theorem client_preserves {P : ArrayLink → Prop} {heard : Slice U8 → Prop} {taken moved : Prop} {told : U64 → Prop}
    (K : Keeper P heard taken moved told) {s s' : ArrayLink} {from_ : Std.Array U8 6#usize}
    {kind : U16} {cast : fictionet_interface_packets.LinkCast} {data : Slice U8}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (coh : P s) (said : kind = ARP → heard data) (h : Link.client Mem s from_ kind cast data = ok (a, s')) :
    P s' := by
  unfold Link.client at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
  · obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o with
    | none =>
      dsimp only at h
      split at h
      · rename_i arp
        obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact arp_frame_preserves K (said arp) coh hs1
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
    | some _ =>
      dsimp only at h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
        · obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
          have coh1 := K.step coh (discovery_step_kept hs1)
          split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1)
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh

theorem arrive_preserves {P : ArrayLink → Prop} {moved : Prop} {told : U64 → Prop}
    (K : Keeper P (moved := moved) (told := told)) {s s' : ArrayLink} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (coh : P s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Mem s now below = ok (a, s')) (time : told now := by trivial) : P s' := by
  have moved {now1 : U64} {s1 : ArrayLink} (read : fictionet_core.layer.call_time now = ok now1)
      (med : s.medium = .Ethernet) (run : Link.advance Mem { s with medium := .Ethernet } now1 = ok s1) : P s1 := by
    rw [LinkEffect.medium_same med] at run
    rw [Machines.call_time_eq, ok.injEq] at read
    rw [← read, LinkEffect.advance_eq, LinkEffect.advancedLink_callNow, ← LinkEffect.advance_eq Mem] at run
    exact K.advanced coh run time
  cases (LinkEffect.arrive_effect Mem s now below (a, s')).mp h with
  | overLimitIp _ med _ | ip _ med _ _ => exact (LinkEffect.medium_same med).symm ▸ coh
  | overLimitEth read med advance _ | fast4 read med advance _ _ _ => exact moved read med advance
  | @short _ afterState _ read med advance _ _ _ run =>
    have after := moved read med advance
    rcases LinkEffect.arrive_short_client_or_drop run with same | ⟨_, _, _, _, client⟩
    · have sameState : s' = afterState := congrArg Prod.snd same
      rw [sameState]
      exact after
    · exact client_preserves K after (fun _ => trivial) client
  | eth read med advance _ eth _ _ =>
    have after := moved read med advance
    cases eth with
    | decodeErr => exact after
    | tagged => exact after
    | otherUnicast => exact after
    | llc => exact after
    | client _ _ _ _ _ _ _ client => exact client_preserves K after (fun _ => trivial) client

end LinkLayerArp
