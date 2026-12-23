import StackProofs.Top.Glue.PollPublicInterfaceSettersNeighbour
import CoreProofs.Lemmas.Loop.Admissible
import LinkLayer.Lemmas.Arp.Hint.Entry
import LinkLayer.Lemmas.Arp.Hint.Broadcasts
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Top.Constants

/-! # Every step of the Link layer keeps the ARP table ready

`NeighbourTableReady` is what the public neighbour call needs: the used prefix
and the hint agree with the rows, and no address has two rows. The first two are
`LinkCoherent`, which `coherentKeeper` already keeps. Here the third is kept too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

/-- No address has two rows. -/
private def Distinct (l : ArrayLink) : Prop :=
  ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ m n, l.neighbours.val[i]? = some m → l.neighbours.val[j]? = some n →
    m.kept ≠ .Empty → n.kept ≠ .Empty → m.address ≠ n.address

private theorem Distinct.same {l out : ArrayLink} (apart : Distinct l) (rows : out.neighbours = l.neighbours) :
    Distinct out := by
  unfold Distinct
  rw [rows]
  exact apart

/-- One row written, with an address no other row has. -/
private theorem Distinct.written {l out : ArrayLink} {i : Usize} {row : Neighbour} (apart : Distinct l)
    (low : i.val < 8) (rows : out.neighbours.val = l.neighbours.val.set i.val row)
    (fresh : row.kept ≠ .Empty → ∀ j, j < 8 → j ≠ i.val → ∀ n, l.neighbours.val[j]? = some n → n.kept ≠ .Empty →
      n.address ≠ row.address) : Distinct out := by
  intro j k jLow kLow differ m n atJ atK mKept nKept
  rw [rows] at atJ atK
  have inside : i.val < l.neighbours.val.length := by rw [nb_len_8]; exact low
  by_cases here : j = i.val
  · subst here
    rw [List.getElem?_set_self inside, Option.some.injEq] at atJ
    subst atJ
    rw [List.getElem?_set_ne differ] at atK
    exact (fresh mKept k kLow (Ne.symm differ) n atK nKept).symm
  · rw [List.getElem?_set_ne (Ne.symm here)] at atJ
    by_cases here' : k = i.val
    · subst here'
      rw [List.getElem?_set_self inside, Option.some.injEq] at atK
      subst atK
      exact fresh nKept j jLow here m atJ mKept
    · rw [List.getElem?_set_ne (Ne.symm here')] at atK
      exact apart j k jLow kLow differ m n atJ atK mKept nKept

/-- One row written that names what the old one named. -/
private theorem Distinct.renamed {l out : ArrayLink} {i : Usize} {old row : Neighbour} (apart : Distinct l)
    (here : l.neighbours.val[i.val]? = some old) (rows : out.neighbours.val = l.neighbours.val.set i.val row)
    (address : row.address = old.address) (kept : row.kept ≠ .Empty → old.kept ≠ .Empty) : Distinct out := by
  have low : i.val < 8 := by
    have := (List.getElem?_eq_some_iff.mp here).1
    rwa [nb_len_8] at this
  refine apart.written low rows fun some_ j jLow differ n atJ nKept => ?_
  rw [address]
  exact apart j i.val jLow low differ n old atJ here nKept (kept some_)

/-- No row but the address's own has the address. -/
private theorem others_differ {l : ArrayLink} (ready : NeighbourTableReady l) {address : U32} {at_ : Usize}
    (place : Link.place_of Mem l address = ok at_) {p : Usize} (own : at_ ≠ 8#usize → p = at_) :
    ∀ j, j < 8 → j ≠ p.val → ∀ n, l.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ address := by
  obtain ⟨found, post⟩ := neighbour_place ready address
  obtain rfl := Library.ok_inj (post.run.symm.trans place)
  intro j low differ n atJ kept
  by_cases none_ : found = 8#usize
  · exact post.none_before j (by rw [none_]; exact low) n atJ kept
  · have inside : found.val < 8 := by
      have := post.idx_le
      have : found.val ≠ 8 := fun eq => none_ (UScalar.eq_of_val_eq eq)
      omega
    obtain ⟨m, atP, mKept, named⟩ := post.found inside
    rw [own none_] at differ
    rw [← named]
    exact ready.distinct j found.val low inside differ n m atJ atP kept mKept

private theorem remember_rows {l out : ArrayLink} {i : Usize} (ran : Link.remember_neighbour Mem l i = ok out) :
    out.neighbours = l.neighbours := by
  cases (remember_neighbour_effect Mem l out i).mp ran
  rfl

/-- Learning, with every choice a caller of `Link.learn` has. -/
private theorem learn_distinct {l out : ArrayLink} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (ready : NeighbourTableReady l)
    (ran : Link.learn Mem l address mac now insert announced = ok (merged, out)) : Distinct out := by
  have apart : Distinct l := ready.distinct
  cases (learn_effect Mem l address mac now insert announced merged out).mp ran with
  | group _ | refused _ _ _ _ _ | full _ _ _ _ _ _ _ => exact apart
  | @locked count i rows back n put _ _ _ _ asMut write _ =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds l.neighbours i n put write
    exact apart.renamed here (written n) rfl id
  | @merged count i rows back n put _ _ _ _ _ asMut write _ remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds l.neighbours i n put write
    exact apart.renamed (row := { n with link := mac, «until» := learnUntil now l.keep_ms, updated := now }) here
      (by rw [remember_rows remember]; exact written _) rfl id
  | @added count i at1 used1 before rows rows' back _ _ len place _ _ _ taken _ _ asMut write remember =>
    obtain rfl := Library.ok_inj (len.symm.trans (neighbours_len_eq l))
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, written⟩ := LinkLayerResCap.slice_update_ok_bounds l.neighbours at1 _ rows' write
    rw [nb_len_8] at inside
    refine apart.written inside (by rw [remember_rows remember]; exact written) fun _ => ?_
    refine others_differ ready place fun has => ?_
    cases taken with
    | own _ => rfl
    | other lacks _ => exact absurd lacks has

private theorem resolve4_distinct {l out : ArrayLink} {now : U64} {address : U32} (ready : NeighbourTableReady l)
    (ran : Link.resolve4 Mem l now address = ok out) : Distinct out := by
  have apart : Distinct l := ready.distinct
  cases (resolve4_effect Mem l now address out).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => exact apart
  | full _ _ _ _ _ _ _ _ _ ask => exact apart.same (ask_at_arp_unchanged ask).1
  | @taken count at_ p _ _ _ _ len place spot tail =>
    obtain rfl := Library.ok_inj (len.symm.trans (neighbours_len_eq l))
    cases tail with
    | noCredit _ _ _ _ => exact apart
    | @write rows rowsMut before n back put used1 due s1 _ _ _ _ _ forget asMut write _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut l.neighbours = ok (rowsMut, back) at asMut
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨inside, here, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds l.neighbours p n put write
      rw [nb_len_8] at inside
      refine apart.written inside (by rw [(ask_at_arp_unchanged ask).1]; exact written _) fun _ => ?_
      have own : at_ ≠ 8#usize → p = at_ := fun has => by
        cases spot with
        | fresh lacks _ _ => exact absurd lacks has
        | own _ _ => rfl
      have named : (lookupRow at_ 8#usize (pendingAt at_ 8#usize before) address n).address = address := by
        unfold lookupRow startRow
        by_cases none_ : at_ = 8#usize
        · rw [ite_eq_left none_]
        · rw [ite_eq_right none_]
          obtain ⟨found, post⟩ := neighbour_place ready address
          obtain rfl := Library.ok_inj (post.run.symm.trans place)
          obtain rfl := own none_
          obtain ⟨m, atP, _, is⟩ := post.found inside
          obtain rfl := Option.some.inj (here.symm.trans atP)
          split <;> exact is
      rw [named]
      exact others_differ ready place own

private theorem arp_distinct {l out : ArrayLink} {now : U64} {p : Slice U8} (ready : NeighbourTableReady l)
    (ran : Link.arp Mem l now p = ok out) : Distinct out := by
  have learned {a b : ArrayLink} {address mac now insert announced merged} (start : NeighbourTableReady a)
      (ran : Link.learn Mem a address mac now insert announced = ok (merged, b)) : NeighbourTableReady b :=
    ⟨learn_preserves_coherent start.coherent ran, learn_distinct start ran⟩
  cases (arp_effect Mem l now p out).mp ran with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _ | groupSender _ _ _ _ _
  | groupTarget _ _ _ _ _ _ => exact ready.distinct
  | elsewhere _ _ _ _ _ _ merge _ => exact learn_distinct ready merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have first := learned ready merge
    have second : NeighbourTableReady s2 := by
      cases add with
      | merged => exact first
      | added more => exact learned first more
    cases answer with
    | other _ _ => exact second.distinct
    | request _ owe => exact second.distinct |> fun d => Distinct.same d (owe_arp_unchanged owe).1

/-- A failed lookup leaves its row empty, under its address. -/
private theorem fail_due_arp_distinct {l out : ArrayLink} {now : U64} (apart : Distinct l)
    (ran : Link.fail_due_arp Mem l now = ok out) : Distinct out := by
  have loop : ∀ (a : ArrayLink) (at_ : Usize) b, Link.fail_due_arp_loop Mem a now at_ = ok b → Distinct a →
      Distinct b := by
    apply Link.fail_due_arp_loop.fixpoint_induct Mem now
      (motive := fun loop => ∀ a at_ b, loop a at_ = ok b → Distinct a → Distinct b)
    · exact Loop.answers_admissible2 _
    · intro loop ih a at_ b run apart
      dsimp only at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨due, kept, run⟩ := Library.bind_ok_inv run
        obtain ⟨mid, step, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        refine ih _ _ _ run ?_
        split at step
        · split at step
          · obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
            split at step
            · obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
              obtain ⟨⟨_, queued⟩, queue, step⟩ := Library.bind_ok_inv step
              have kept := apart.same (queue_up_arp_unchanged queue).1
              simp only [Std.uncurry_apply_pair] at step
              split at step
              · obtain ⟨⟨_, _⟩, asMut, step⟩ := Library.bind_ok_inv step
                rw [array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
                obtain ⟨rfl, rfl⟩ := asMut
                simp only [Std.uncurry_apply_pair] at step
                obtain ⟨⟨old, put⟩, write, step⟩ := Library.bind_ok_inv step
                simp only [Std.uncurry_apply_pair] at step
                obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
                obtain ⟨_, here, written⟩ :=
                  LinkLayerResCap.slice_index_mut_ok_bounds queued.neighbours at_ old put write
                cases Library.ok_inj step
                exact kept.renamed here (written _) rfl fun some_ => absurd rfl some_
              · cases Library.ok_inj step; exact kept
            · cases Library.ok_inj step; exact apart
          · cases Library.ok_inj step; exact apart
        · cases Library.ok_inj step; exact apart
      · cases Library.ok_inj run; exact apart
  unfold Link.fail_due_arp at ran
  exact loop _ _ _ ran apart

/-- Every step of the Link layer's entry points keeps the ARP table ready. -/
theorem neighbourReadyKeeper : Keeper NeighbourTableReady where
  unch ready same := ⟨ready.coherent.of_unchanged same, Distinct.same ready.distinct same.1⟩
  dfs {a b hop o} ready ran := ⟨destination_for_send_preserves_coherent ready.coherent ran, by
    cases hop with
    | V4 address =>
      obtain ⟨_, next, native, facts⟩ :=
        LinkStationSend.destination_for_send_v4_spec Mem a a.neighbours.to_slice
          (by simp [array_as_ref_eq]) a.ipv4_broadcasts.to_slice rfl ready.coherent.used_le ready.coherent.hint_ok address
      obtain ⟨_, frame, _, _⟩ := facts
      rw [native, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact Distinct.same ready.distinct (by rw [frame])
    | V6 _ =>
      cases destination_for_send_to_run Mem ran with
      | kept _ _ => exact ready.distinct
      | remembered slotted place _ => exact absurd (destination_slot_v6_slot Mem slotted) place⟩
  resolve4 ready ran := ⟨resolve4_preserves_coherent ready.coherent ran, resolve4_distinct ready ran⟩
  requestHeader {a b o} ready ran := ⟨request_header_preserves_coherent ready.coherent ran, by
    cases (request_header_effect Mem a o b).mp ran with
    | early _ => exact ready.distinct
    | scanned _ failed scan => exact (fail_due_arp_distinct ready.distinct failed).same (by rw [scan.frame])⟩
  writeRequest {a b out out'} ready ran := ⟨write_request_preserves_coherent ready.coherent ran, by
    obtain ⟨at_, count, _, _, same, other⟩ := write_request_effect Mem ran
    by_cases last : at_ = count
    · rw [same last]; exact ready.distinct
    · obtain ⟨_, _, asMut, n, put, sent, index, rows⟩ := (other last).rows
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨_, here, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put index
      exact Distinct.renamed (row := { n with sent := sent, asked := .At a.now }) ready.distinct here
        (by rw [rows]; exact written _) rfl id⟩
  failDueArp ready ran := ⟨fail_due_arp_preserves_coherent ready.coherent ran, fail_due_arp_distinct ready.distinct ran⟩
  arp ready ran := ⟨arp_preserves_coherent ready.coherent ran, arp_distinct ready ran⟩

namespace NeighbourTableReady

theorem unchanged {a b : ArrayLink} (ready : NeighbourTableReady a) (same : ArpCacheUnchanged a b) :
    NeighbourTableReady b := neighbourReadyKeeper.unch ready same

/-- Learning as any caller of `Link.learn` asks for it. -/
theorem learn {a b : ArrayLink} {address mac now insert announced merged} (ready : NeighbourTableReady a)
    (ran : Link.learn Mem a address mac now insert announced = ok (merged, b)) : NeighbourTableReady b :=
  ⟨learn_preserves_coherent ready.coherent ran, learn_distinct ready ran⟩

/-- The header of a frame writes the hint only. -/
private theorem prepare_header {a b : ArrayLink} {request answer} (ready : NeighbourTableReady a)
    (ran : Link.prepare_header Mem a request = ok (answer, b)) : NeighbourTableReady b := by
  have header : ∃ answer, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem a request =
      ok (answer, b) := by
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    rw [ran, Std.bind_ok]
    cases answer <;> exact ⟨_, rfl⟩
  obtain ⟨_, header⟩ := header
  obtain ⟨_, native, _, frame, coherent⟩ := header_from_run_stable a request ready.coherent _
    ((header_effect Mem a request _).mp (header_answer_of_ok Mem a b request _ header))
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (native.symm.trans header)
  exact ⟨coherent, Distinct.same ready.distinct (by rw [frame])⟩

theorem header {a b : ArrayLink} {request answer} (ready : NeighbourTableReady a)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem a request = ok (answer, b)) :
    NeighbourTableReady b := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at ran
  obtain ⟨⟨decided, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  cases decided <;> (cases (Library.ok_pair_inj ran).2; exact ready.prepare_header prepared)

theorem send_to {a b : ArrayLink} {request answer} (ready : NeighbourTableReady a)
    (ran : Link.send_to Mem a request = ok (answer, b)) : NeighbourTableReady b := by
  unfold Link.send_to at ran
  obtain ⟨⟨decided, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  cases decided <;> (cases (Library.ok_pair_inj ran).2; exact ready.prepare_header prepared)

theorem want_retry {a b : ArrayLink} {now request answer} (ready : NeighbourTableReady a)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem a now request =
      ok (answer, b)) : NeighbourTableReady b := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at ran
  obtain ⟨_, want, ran⟩ := Library.bind_ok_inv ran
  have kept := want_preserves neighbourReadyKeeper ready want
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · split at ran <;> (cases (Library.ok_pair_inj ran).2; exact kept)
  · cases (Library.ok_pair_inj ran).2; exact kept

/-- The broadcast addresses of a configuration. A row under one of them is emptied. -/
theorem set_ipv4_broadcasts {a b : ArrayLink} {broadcasts : Slice U32} (ready : NeighbourTableReady a)
    (ran : Link.set_ipv4_broadcasts Mem a broadcasts = ok b) : NeighbourTableReady b := by
  refine ⟨set_ipv4_broadcasts_preserves_coherent ready.coherent ran, ?_⟩
  have loop : ∀ {cur final : ArrayLink} {at_ : Usize}, SetIpv4BroadcastsLoopRun Mem cur at_ final →
      Distinct cur → Distinct final := by
    intro cur final at_ run
    induction run with
    | done _ => exact id
    | keep _ _ _ _ _ _ ih => exact ih
    | @clear cur mid final at_ atNext s sMut sUpd back entry _ asRef read _ forget asMut write _ _ ih =>
      intro apart
      apply ih
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      rw [mem_nb_ref, ok.injEq] at asRef
      subst asRef
      change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut cur.neighbours = ok (sMut, back) at asMut
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨inside, written⟩ := LinkLayerResCap.slice_update_ok_bounds cur.neighbours at_ _ sUpd write
      rw [nb_len_8] at inside
      exact apart.written inside written fun some_ => absurd LinkConstants.no_neighbour_kept some_
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect Mem a broadcasts b).mp ran
  have looped := loop run.loopRun (Distinct.same (l := a) ready.distinct rfl)
  have trimmed := (trim_neighbours_effect Mem w.afterLoop w.afterTrim).mp run.trimCall
  rw [run.outEq]
  generalize w.afterTrim = afterTrim at trimmed
  cases trimmed
  exact looped

/-- A new Link has no row in use. -/
theorem of_new {config : memory.Config} {arenas : ArrayArenas} {medium : Medium} {address : Std.Array U8 6#usize}
    {sources : Sources} {deviceMtu : U32} {link : ArrayLink}
    (ran : Link.new Mem config arenas medium address sources deviceMtu = ok (some link)) :
    NeighbourTableReady link := by
  have coherent := link_new_coherent config arenas medium address sources deviceMtu link ran
  have unused : link.neighbours_used = 0#usize := by
    cases (link_new_effect Mem config arenas medium address sources deviceMtu (some link)).mp ran with
    | created => rename_i fields; exact fields.neighboursUsedEq
  refine ⟨coherent, fun i j low _ _ m _ atI _ kept _ => ?_⟩
  exact absurd (coherent.tail_empty i (by rw [unused]; exact Nat.zero_le _) (by rw [slice_len_8]; exact low) m
    (by rw [slice_getElem_eq_array]; exact atI)).1 kept

end NeighbourTableReady

#print axioms neighbourReadyKeeper
#print axioms NeighbourTableReady.set_ipv4_broadcasts
#print axioms NeighbourTableReady.of_new

end StackGlue.Poll
