import LinkLayer.Lemmas.Arp.EmptyClearedCalls
import LinkLayer.Lemmas.Arp.Hint.Calls
import LinkLayer.Lemmas.Arp.Hint.Entry
import LinkLayer.Lemmas.Arp.Place
import LinkLayer.Lemmas.Arp.Hint.Coherent

/-! # The ARP table between calls

The used prefix and the hint agree with the rows, and no address has two rows
(`LinkCoherent`, `Distinct`). Every step of the link keeps this (`neighbourReadyKeeper`), and so does
teaching the link a pair. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

/-- No address has two rows. -/
def Distinct (l : ArrayLink) : Prop :=
  ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ m n, l.neighbours.val[i]? = some m → l.neighbours.val[j]? = some n →
    m.kept ≠ .Empty → n.kept ≠ .Empty → m.address ≠ n.address

theorem Distinct.same {l out : ArrayLink} (apart : Distinct l) (rows : out.neighbours = l.neighbours) :
    Distinct out := by
  unfold Distinct
  rw [rows]
  exact apart

/-- Every row in use names what a row in use at its place named before. -/
theorem Distinct.traced {l out : ArrayLink} (apart : Distinct l)
    (before : ∀ (i : Nat) (row : Neighbour), out.neighbours.val[i]? = some row → row.kept ≠ .Empty →
      ∃ old, l.neighbours.val[i]? = some old ∧ old.kept ≠ .Empty ∧ row.address = old.address) : Distinct out := by
  intro i j iLow jLow differ m n atI atJ mKept nKept
  obtain ⟨_, oldI, oldKeptI, sameI⟩ := before i m atI mKept
  obtain ⟨_, oldJ, oldKeptJ, sameJ⟩ := before j n atJ nKept
  rw [sameI, sameJ]
  exact apart i j iLow jLow differ _ _ oldI oldJ oldKeptI oldKeptJ

/-- One row written, with an address no other row has. -/
theorem Distinct.written {l out : ArrayLink} {i : Usize} {row : Neighbour} (apart : Distinct l)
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
theorem Distinct.renamed {l out : ArrayLink} {i : Usize} {old row : Neighbour} (apart : Distinct l)
    (here : l.neighbours.val[i.val]? = some old) (rows : out.neighbours.val = l.neighbours.val.set i.val row)
    (address : row.address = old.address) (kept : row.kept ≠ .Empty → old.kept ≠ .Empty) : Distinct out := by
  have low : i.val < 8 := by
    have := (List.getElem?_eq_some_iff.mp here).1
    rwa [nb_len_8] at this
  refine apart.written low rows fun some_ j jLow differ n atJ nKept => ?_
  rw [address]
  exact apart j i.val jLow low differ n old atJ here nKept (kept some_)

/-- Where the table keeps `address`. -/
theorem neighbour_place {l : ArrayLink} (ready : LinkCoherent l ∧ Distinct l) (address : U32) :
    ∃ found, PlaceOfSpecPost l address found := by
  have used := ready.1.used_le
  rw [slice_len_8] at used
  have hint : l.neighbour_hint.until ≠ 0#u64 →
      l.neighbour_hint.at.val < l.neighbours_used.val ∧
      ∃ n, l.neighbours.val[l.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = l.neighbour_hint.address ∧
        n.link = l.neighbour_hint.link ∧ n.until = l.neighbour_hint.until := fun set => by
    obtain ⟨low, n, at_, rest⟩ := ready.1.hint_valid set
    exact ⟨low, n, by rwa [slice_getElem_eq_array] at at_, rest⟩
  exact place_of_spec l address ready.2 ⟨used, fun j low high n at_ =>
    ready.1.tail_empty j low (by rw [slice_len_8]; exact high) n (by rw [slice_getElem_eq_array]; exact at_)⟩ hint

/-- No row but the address's own has the address. -/
private theorem others_differ {l : ArrayLink} (ready : LinkCoherent l ∧ Distinct l) {address : U32} {at_ : Usize}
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
    exact ready.2 j found.val low inside differ n m atJ atP kept mKept

private theorem remember_rows {l out : ArrayLink} {i : Usize} (ran : Link.remember_neighbour Mem l i = ok out) :
    out.neighbours = l.neighbours := by
  cases (remember_neighbour_effect Mem l out i).mp ran
  rfl

/-- A place that forgets a failure keeps its address. -/
theorem Distinct.forgotten {l out : ArrayLink} {address : U32} (apart : Distinct l)
    (forgotten : FailureForgotten l address out) : Distinct out := by
  refine apart.traced fun i m at_ kept => ?_
  rw [forgotten.read] at at_
  obtain ⟨n, there, rfl⟩ := Option.map_eq_some_iff.mp at_
  exact ⟨n, there, kept, rfl⟩

private theorem learn_distinct {l out : ArrayLink} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (ready : LinkCoherent l ∧ Distinct l)
    (ran : Link.learn Mem l address mac now insert announced = ok (merged, out)) : Distinct out := by
  have apart : Distinct l := ready.2
  cases (learn_effect Mem l address mac now insert announced merged out).mp ran with
  | group _ | refused _ _ _ _ _ => exact apart
  | full _ _ _ _ _ forget _ _ => exact apart.forgotten (.of_run forget)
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
  | @added count i at1 used1 before rows back n put s₁ _ _ len place _ _ forget _ taken _ _ asMut write remember =>
    obtain rfl := Library.ok_inj (len.symm.trans (neighbours_len_eq l))
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, _, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s₁.neighbours at1 n put write
    rw [nb_len_8] at inside
    have forgotten := FailureForgotten.of_run forget
    refine (apart.forgotten forgotten).written inside (by rw [remember_rows remember]; exact written _) fun _ j low differ => ?_
    intro m atJ kept
    rw [forgotten.read] at atJ
    obtain ⟨old, there, rfl⟩ := Option.map_eq_some_iff.mp atJ
    refine others_differ ready place (fun has => ?_) j low differ old there kept
    cases taken with
    | own _ => rfl
    | peer lacks _ _ | taught lacks _ _ => exact absurd lacks has

theorem learn_table {l out : ArrayLink} {address mac now insert announced merged} (ready : LinkCoherent l ∧ Distinct l)
    (ran : Link.learn Mem l address mac now insert announced = ok (merged, out)) : LinkCoherent out ∧ Distinct out :=
  ⟨learn_preserves_coherent ready.1 ran, learn_distinct ready ran⟩

private theorem resolve4_distinct {l out : ArrayLink} {now : U64} {address : U32} (ready : LinkCoherent l ∧ Distinct l)
    (ran : Link.resolve4 Mem l now address = ok out) : Distinct out := by
  have apart : Distinct l := ready.2
  cases (resolve4_effect Mem l now address out).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => exact apart
  | full _ _ _ _ _ _ _ _ _ ask => exact apart.same (ask_at_step_kept ask).unchanged.1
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
      refine apart.written inside (by rw [(ask_at_step_kept ask).unchanged.1]; exact written _) fun _ => ?_
      have own : at_ ≠ 8#usize → p = at_ := fun has => by
        cases spot with
        | fresh lacks _ _ => exact absurd lacks has
        | own _ _ => rfl
      have named : (lookupRow at_ 8#usize (pendingAt at_ 8#usize before) address n).address = address := by
        change (roundRow _ (startRow _ _ _ _)).address = address
        rw [roundRow_address]
        unfold startRow
        by_cases none_ : at_ = 8#usize
        · rw [ite_eq_left none_]
        · rw [ite_eq_right none_]
          obtain ⟨found, post⟩ := neighbour_place ready address
          obtain rfl := Library.ok_inj (post.run.symm.trans place)
          obtain rfl := own none_
          obtain ⟨m, atP, _, is⟩ := post.found inside
          obtain rfl := Option.some.inj (here.symm.trans atP)
          exact is
      rw [named]
      exact others_differ ready place own

private theorem arp_distinct {l out : ArrayLink} {now : U64} {p : Slice U8} (ready : LinkCoherent l ∧ Distinct l)
    (ran : Link.arp Mem l now p = ok out) : Distinct out := by
  cases (arp_effect Mem l now p out).mp ran with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _ | groupSender _ _ _ _ _
  | groupTarget _ _ _ _ _ _ => exact ready.2
  | elsewhere _ _ _ _ _ _ merge _ => exact learn_distinct ready merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have first := learn_table ready merge
    have second : LinkCoherent s2 ∧ Distinct s2 := by
      cases add with
      | merged => exact first
      | added more => exact learn_table first more
    cases answer with
    | other _ _ => exact second.2
    | request _ owe => exact second.2 |> fun d => Distinct.same d (owe_step_kept owe).unchanged.1

/-- A failed lookup leaves its row empty. -/
private theorem fail_due_arp_distinct {l out : ArrayLink} {now : U64} (apart : Distinct l)
    (ran : Link.fail_due_arp Mem l now = ok out) : Distinct out :=
  fail_due_arp_preserves (P := Distinct) (fun old queue => old.same (queue_up_arp_unchanged queue).1)
    (fun {a at_ n put _ _} old here _ write =>
      have low := (List.getElem?_eq_some_iff.mp here).1
      old.written (by rwa [nb_len_8] at low)
        ((LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put write).2.2 _) fun some_ => absurd rfl some_)
    apart ran

/-- Every step a call is made of keeps the ARP table ready. -/
theorem neighbourReadyKeeper : Keeper fun l => LinkCoherent l ∧ Distinct l where
  advance time ready := ⟨coherentKeeper.advance time ready.1, ready.2.same rfl⟩
  unch ready same step := ⟨coherentKeeper.unch ready.1 same step, ready.2.same same.1⟩
  dfs {a b hop o} ready ran := ⟨coherentKeeper.dfs ready.1 ran, by
    cases (destination_for_send_effect Mem _ _ _).mp ran with
    | kept => exact ready.2
    | remembered _ _ remember => exact ready.2.same (remember_rows remember)⟩
  resolve4 ready clock ran := ⟨coherentKeeper.resolve4 ready.1 clock ran, resolve4_distinct ready ran⟩
  requestHeader {a b o} ready ran := ⟨coherentKeeper.requestHeader ready.1 ran, by
    cases (request_header_effect Mem a o b).mp ran with
    | early _ => exact ready.2
    | scanned _ failed scan => exact (fail_due_arp_distinct ready.2 failed).same (by rw [scan.frame])⟩
  writeRequest {a b out out'} ready ran := ⟨coherentKeeper.writeRequest ready.1 ran, by
    obtain ⟨at_, count, wanted, len, same, other⟩ := write_request_effect Mem ran
    obtain rfl := Library.ok_inj (len.symm.trans (neighbours_len_eq a))
    by_cases last : at_ = 8#usize
    · rw [same last]; exact ready.2
    · obtain ⟨_, _, asMut, n, put, sent, index, rows⟩ := (other last).rows
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨_, here, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put index
      obtain ⟨_, post⟩ := wanted_spec a a.now
      obtain rfl := Library.ok_inj (post.run.symm.trans wanted)
      obtain ⟨_, m, atPlace, pending, _⟩ :=
        post.found (Nat.lt_of_le_of_ne post.idx_le fun e => last (UScalar.eq_of_val_eq e))
      obtain rfl := Option.some.inj (here.symm.trans atPlace)
      exact Distinct.renamed (row := { n with kept := .Unresolved, sent := sent, asked := .At a.now }) ready.2 here
        (by rw [rows]; exact written _) rfl fun _ => isPending_ne_empty pending⟩
  failDueArp ready clock ran := ⟨coherentKeeper.failDueArp ready.1 clock ran,
    fail_due_arp_distinct ready.2 ran⟩
  arp heard ready ran := ⟨coherentKeeper.arp heard ready.1 ran, arp_distinct ready ran⟩
  notice took fewer ready := ⟨coherentKeeper.notice took fewer ready.1, ready.2.same rfl⟩

/-- An unresolved row has already counted its first request. -/
def UnresolvedRequestsSent (link : ArrayLink) : Prop :=
  ∀ row ∈ link.neighbours.val, row.kept = .Unresolved → 0 < row.sent.val

theorem UnresolvedRequestsSent.same {link next : ArrayLink} (sent : UnresolvedRequestsSent link)
    (rows : next.neighbours = link.neighbours) : UnresolvedRequestsSent next := by
  unfold UnresolvedRequestsSent
  rw [rows]
  exact sent

private theorem UnresolvedRequestsSent.written {link next : ArrayLink} {i : Nat} {row : Neighbour}
    (sent : UnresolvedRequestsSent link) (rows : next.neighbours.val = link.neighbours.val.set i row)
    (made : row.kept = .Unresolved → 0 < row.sent.val) : UnresolvedRequestsSent next := by
  intro n member state
  rw [rows] at member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact sent n old state
  · exact made state

theorem UnresolvedRequestsSent.forgotten {link next : ArrayLink} {address : U32} (sent : UnresolvedRequestsSent link)
    (forgotten : FailureForgotten link address next) : UnresolvedRequestsSent next := by
  intro m member state
  rw [forgotten.rows] at member
  obtain ⟨n, there, rfl⟩ := List.mem_map.mp member
  exact sent n there state

theorem UnresolvedRequestsSent.learn {l out : ArrayLink} {address mac now insert announced merged}
    (sent : UnresolvedRequestsSent l)
    (ran : Link.learn Mem l address mac now insert announced = ok (merged, out)) : UnresolvedRequestsSent out := by
  cases (learn_effect Mem l address mac now insert announced merged out).mp ran with
  | group _ | refused _ _ _ _ _ => exact sent
  | full _ _ _ _ _ forget _ _ => exact sent.forgotten (.of_run forget)
  | @locked count i rows back n put _ _ _ _ asMut write _ =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here, rows⟩ := LinkLayerResCap.slice_index_mut_ok_bounds l.neighbours i n put write
    exact sent.written (rows n) (sent n (List.mem_of_getElem? here))
  | @merged count i rows back n put _ _ _ _ _ asMut write _ remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here, rows⟩ := LinkLayerResCap.slice_index_mut_ok_bounds l.neighbours i n put write
    refine sent.written (row := { n with link := mac, «until» := learnUntil now l.keep_ms, updated := now })
      (by rw [remember_rows remember]; exact rows _) (sent n (List.mem_of_getElem? here))
  | @added count i at1 used1 before rows back n put s₁ _ _ _ _ _ _ forget _ _ _ _ asMut write remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s₁.neighbours at1 n put write
    exact (sent.forgotten (.of_run forget)).written (by rw [remember_rows remember]; exact written _) (fun h => by cases h)

private theorem UnresolvedRequestsSent.resolve4 {l out : ArrayLink} {now : U64} {address : U32}
    (sent : UnresolvedRequestsSent l) (ran : Link.resolve4 Mem l now address = ok out) :
    UnresolvedRequestsSent out := by
  cases (resolve4_effect Mem l now address out).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => exact sent
  | full _ _ _ _ _ _ _ _ _ ask => exact sent.same (ask_at_step_kept ask).unchanged.1
  | @taken count at_ p _ _ _ _ len place spot tail =>
    cases tail with
    | noCredit _ _ _ _ => exact sent
    | @write rows rowsMut before n back put used1 due s1 _ _ _ _ _ forget asMut write _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut l.neighbours = ok (rowsMut, back) at asMut
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨_, here, rows⟩ := LinkLayerResCap.slice_index_mut_ok_bounds l.neighbours p n put write
      refine sent.written (by rw [(ask_at_step_kept ask).unchanged.1]; exact rows _) ?_
      by_cases own : at_ = count
      · simp [lookupRow, pendingAt, startRow, roundRow, own]
      · simp only [lookupRow, startRow, own, ↓reduceIte, roundRow]
        split
        · exact sent n (List.mem_of_getElem? here)
        · nofun

private theorem UnresolvedRequestsSent.failDue {l out : ArrayLink} {now : U64} (sent : UnresolvedRequestsSent l)
    (ran : Link.fail_due_arp Mem l now = ok out) : UnresolvedRequestsSent out :=
  fail_due_arp_preserves (P := UnresolvedRequestsSent) (fun old queue => old.same (queue_up_arp_unchanged queue).1)
    (fun {a at_ n put _ _} old _ _ write =>
      old.written ((LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put write).2.2 _) (fun h => by cases h))
    sent ran

private theorem UnresolvedRequestsSent.arp {l out : ArrayLink} {now : U64} {p : Slice U8}
    (sent : UnresolvedRequestsSent l) (ran : Link.arp Mem l now p = ok out) : UnresolvedRequestsSent out := by
  cases (arp_effect Mem l now p out).mp ran with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _ | groupSender _ _ _ _ _
  | groupTarget _ _ _ _ _ _ => exact sent
  | elsewhere _ _ _ _ _ _ merge _ => exact sent.learn merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have second : UnresolvedRequestsSent s2 := by
      cases add with
      | merged => exact sent.learn merge
      | added more => exact (sent.learn merge).learn more
    cases answer with
    | other _ _ => exact second
    | request _ owe => exact second.same (owe_step_kept owe).unchanged.1

theorem unresolvedRequestsKeeper : Keeper UnresolvedRequestsSent where
  advance _ sent := sent.same rfl
  unch sent same _ := sent.same same.1
  dfs {a b hop o} sent ran := by
    cases (destination_for_send_effect Mem _ _ _).mp ran with
    | kept => exact sent
    | remembered _ _ remember => exact sent.same (remember_rows remember)
  resolve4 sent _ ran := sent.resolve4 ran
  requestHeader sent ran := by
    cases (request_header_effect Mem _ _ _).mp ran with
    | early _ => exact sent
    | scanned _ failed scan => exact (sent.failDue failed).same (by rw [scan.frame])
  writeRequest {a b out out'} sent ran := by
    obtain ⟨at_, count, _, len, same, other⟩ := write_request_effect Mem ran
    obtain rfl := Library.ok_inj (len.symm.trans (neighbours_len_eq a))
    by_cases last : at_ = 8#usize
    · rw [same last]; exact sent
    · obtain ⟨_, _, asMut, n, put, count, index, rows, added⟩ := (other last).counted_rows
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨_, _, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put index
      refine sent.written (row := { n with kept := .Unresolved, sent := count, asked := .At a.now })
        (by rw [rows]; exact written _) fun _ => ?_
      change 0 < count.val
      omega
  failDueArp sent _ ran := sent.failDue ran
  arp _ sent ran := sent.arp ran
  notice _ _ sent := sent

/-- A new link has not counted any unresolved requests. -/
theorem unresolvedRequests_new {config : memory.Config} {arenas : ArrayArenas} {medium : Medium}
    {address : Std.Array U8 6#usize} {sources : Sources} {deviceMtu : U32} {link : ArrayLink}
    (ran : Link.new Mem config arenas medium address sources deviceMtu = ok (some link)) :
    UnresolvedRequestsSent link := by
  intro row found pending
  rw [link_new_rows config arenas medium address sources deviceMtu link ran] at found
  rw [List.eq_of_mem_replicate found, LinkEffect.no_neighbour_eq] at pending
  cases pending

/-- A new link has no row in use. -/
theorem new_table {config : memory.Config} {arenas : ArrayArenas} {medium : Medium} {address : Std.Array U8 6#usize}
    {sources : Sources} {deviceMtu : U32} {link : ArrayLink}
    (ran : Link.new Mem config arenas medium address sources deviceMtu = ok (some link)) :
    LinkCoherent link ∧ Distinct link := by
  refine ⟨link_new_coherent config arenas medium address sources deviceMtu link ran,
    fun i j _ _ _ m _ atI _ kept _ => ?_⟩
  have member := List.mem_of_getElem? atI
  rw [link_new_rows config arenas medium address sources deviceMtu link ran] at member
  rw [List.eq_of_mem_replicate member] at kept
  exact (kept (by rw [LinkEffect.no_neighbour_eq])).elim

end LinkLayerArp
