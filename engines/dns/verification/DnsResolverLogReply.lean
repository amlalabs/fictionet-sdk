import DnsResolverLogInv

/-! # `Inv2` through the reply step

`take_reply_inv2`: with nothing queued (the driver took every output before
handing the reply in) and the reply in the lookup's record, `take_reply`
keeps `Inv2` and leaves no query queued: the reply step queues no query, and
the one row it writes keeps what `Inv2` reads, but for `replied`, which ends
the replying server's wait after a reply from it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The queue holds some list. -/
def QHolds {L S A C Q P X : Usize} (s : Dns L S A C Q P X) : Prop :=
  ∃ xs, QueueProofs.Holds s.output xs

/-- What the reply step keeps: `Inv2`, nothing queued but outputs that are not
queries, and a queue that holds a list. -/
def J {L S A C Q P X : Usize} (m : Nat) (tr : List (LEv S)) (s : Dns L S A C Q P X) : Prop :=
  Inv2 m tr s ∧ NoQ s ∧ QHolds s

/-- A write of the row in a live slot that keeps what `Inv2` reads. -/
theorem J.write {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : J m tr s) (at_ slot : Usize)
    (hat : at_.val < s.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
    (hsL : slot.val < L.val) (p' : Pending S A)
    (hsame : SameRow (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) p')
    (hl : s'.lookups = { s.lookups with rows := Aeneas.Std.Array.set s.lookups.rows slot p' })
    (hnow : s'.now = s.now) (hq : s'.output = s.output)
    (hcfg : s'.config = s.config := by rfl) : J m tr s' := by
  obtain ⟨hi, hn, hh⟩ := h
  obtain ⟨o, ho, hso, -, hrowAt⟩ := rowAt_slot _ _ hi.slots at_ slot hat hslot
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hi.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
      List.getElem?_eq_getElem]
  refine ⟨Inv2.setRow hi (by rw [hl]; exact hi.slots) at_.val p' (fun p hp => ?_) ?_ hnow hq hcfg,
    fun xs hxs => hn xs (hq ▸ hxs), by rw [QHolds, hq]; exact hh⟩
  · rw [hpl] at hp; cases hp; exact hsame
  · rw [hl]
    have := set_live s.lookups hi.slots slot p' at_.val o ho hso
    simp only [hat, ↓reduceIte] at this
    exact this

/-- A write of the slot's row through `index_mut_usize`. -/
theorem J.mut {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : J m tr s) (at_ slot : Usize)
    (hat : at_.val < s.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
    (row : Pending S A) (back : Pending S A → Array (Pending S A) L)
    (hmut : Array.index_mut_usize s.lookups.rows slot = ok (row, back))
    (p' : Pending S A) (hsame : SameRow row p') :
    J m tr { s with lookups := { s.lookups with rows := back p' } } := by
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  exact h.write at_ slot hat hslot hsL p' hsame rfl rfl rfl

theorem spend_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : J m tr s)
    (hat : at_.val < s.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot) :
    Ok (retry.Dns.spend s slot) (J m tr) := by
  intro s' h'
  unfold retry.Dns.spend at h'
  ok_simp h'
  obtain ⟨row, back, hmut, h'⟩ := h'
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  split at h'
  · ok_simp h'
    obtain ⟨i, hi, i1, -, rfl⟩ := h'
    refine h.write at_ slot hat hslot hsL _ ?_ rfl rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, by have := DnsResolverInv.u32_pred hi; simp only; omega⟩
  · rw [ok_eq_ok] at h'; subst h'
    exact h.write at_ slot hat hslot hsL _ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      (by rw [DnsEngineTakeReplyServer.set_same _ slot _ (List.getElem?_eq_getElem _)]) rfl rfl

/-- Every query in the new queue was in the old one. -/
def QueriesFrom {L S A C Q P X : Usize} (s s' : Dns L S A C Q P X) : Prop :=
  ∀ ys, QueueProofs.Holds s'.output ys → ∃ xs, QueueProofs.Holds s.output xs ∧
    ∀ y ∈ ys, isQuery y = true → y ∈ xs

theorem QueriesFrom.noq {L S A C Q P X : Usize} {s s' : Dns L S A C Q P X} (h : QueriesFrom s s')
    (hn : NoQ s) : NoQ s' := by
  intro ys hys y hy
  obtain ⟨xs, hxs, hin⟩ := h ys hys
  cases hq : isQuery y
  · rfl
  · exact absurd (hn xs hxs y (hin y hy hq)) (by rw [hq]; decide)

/-- `finish`'s queue: the old one without the lookup's queries, then its
result. -/
theorem finish_queue {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure)
    (hQ : QHolds s) :
    Ok (tick.Dns.finish s at_ why) (fun s' => s'.now = s.now ∧ QHolds s' ∧ QueriesFrom s s') := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := hQ
  unfold tick.Dns.finish at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨p, -, i, -, i1, -, credits, -, sl, -, i2, -, q, hq, h'⟩ := h'
    obtain ⟨q', hq', hh'⟩ := DnsEngineCancel.drop_where_spec
      table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued p.request.handle
      (fun x => queryOf x p.request.handle) (DnsEngineCancel.queryOf_test p.request.handle)
      s.output xs hxs
    rw [hq, ok_eq_ok] at hq'
    subst hq'
    unfold Dns.enqueue at h'
    ok_simp h'
    obtain ⟨res, q2, hpush, rfl⟩ := h'
    obtain ⟨b, q3, hpush', hcase⟩ := QueueProofs.push_spec q _ hh'
      (Queued.Failed p.request.handle why)
    rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
    obtain ⟨-, rfl⟩ := hpush'
    rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
    · refine ⟨rfl, ⟨_, h3⟩, fun ys hys => ⟨xs, hxs, fun y hy hq => ?_⟩⟩
      rw [QueueProofs.holds_unique _ _ _ hys h3] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (List.mem_filter.mp hy).1
      · simp at hy; subst hy; cases hq
    · subst h3
      refine ⟨rfl, ⟨_, hh'⟩, fun ys hys => ⟨xs, hxs, fun y hy _ => ?_⟩⟩
      rw [QueueProofs.holds_unique _ _ _ hys hh'] at hy
      exact (List.mem_filter.mp hy).1
  · rw [ok_eq_ok] at h'; subst h'
    exact ⟨rfl, ⟨xs, hxs⟩, fun ys hys => ⟨xs, hxs, fun y hy _ => by
      rw [QueueProofs.holds_unique _ _ _ hys hxs] at hy; exact hy⟩⟩

theorem finish_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : J m tr s)
    (hat : at_.val < s.lookups.count.val) :
    Ok (tick.Dns.finish s at_ why) (J m tr) := by
  intro s' h'
  obtain ⟨-, hq, hfrom⟩ := finish_queue s at_ why h.2.2 s' h'
  exact ⟨finish_inv2 s at_ why h.1 hat h.2.2 s' h', hfrom.noq h.2.1, hq⟩

/-- The queue holds a list whose items all meet `P`. -/
def HoldsP {Q : Usize} (P : Queued → Prop) (q : fictionet_core.queue.Queue Queued Q) : Prop :=
  ∃ xs, QueueProofs.Holds q xs ∧ ∀ x ∈ xs, P x

theorem holdsP_pop {Q : Usize} {P : Queued → Prop} {q : fictionet_core.queue.Queue Queued Q}
    (h : HoldsP P q) :
    Ok (fictionet_core.queue.Queue.pop q) fun r => HoldsP P r.2 ∧ ∀ x, r.1 = some x → P x := by
  obtain ⟨xs, hxs, hall⟩ := h
  intro r hr
  obtain ⟨q', hpop, hh⟩ := QueueProofs.pop_spec q xs hxs
  rw [hpop, ok_eq_ok] at hr
  subst hr
  exact ⟨⟨xs.tail, hh, fun x hx => hall x (List.mem_of_mem_tail hx)⟩,
    fun x hx => hall x (List.mem_of_mem_head? hx)⟩

theorem holdsP_push {Q : Usize} {P : Queued → Prop} {q : fictionet_core.queue.Queue Queued Q}
    (h : HoldsP P q) {x : Queued} (hx : P x) :
    Ok (fictionet_core.queue.Queue.push q x) fun r => HoldsP P r.2 := by
  obtain ⟨xs, hxs, hall⟩ := h
  intro r hr
  obtain ⟨b, q', hpush, hcase⟩ := QueueProofs.push_spec q xs hxs x
  rw [hpush, ok_eq_ok] at hr
  subst hr
  rcases hcase with ⟨-, -, h'⟩ | ⟨-, -, h'⟩
  · refine ⟨xs ++ [x], h', fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact hall y hy
    · rw [List.mem_singleton] at hy; subst hy; exact hx
  · subst h'; exact ⟨xs, hxs, hall⟩

theorem drop_where_loop_P {K : Type} {Q : Usize} (P : Queued → Prop) (inst : table.Test K Queued)
    (test : K) :
    ∀ (q : fictionet_core.queue.Queue Queued Q) (left : Usize),
      Ok (table.drop_where_loop inst q test left) (fun r => HoldsP P q → HoldsP P r) := by
  apply table.drop_where_loop.fixpoint_induct inst test
    (motive := fun f => ∀ q left, Ok (f q left) (fun r => HoldsP P q → HoldsP P r))
  · exact Ok.admissible2 (fun q _ r => HoldsP P q → HoldsP P r)
  · intro f ih q left r h hq
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨o, q1, hpop, q2, h1, left1, -, h⟩ := h
      obtain ⟨hq1, ho⟩ := holdsP_pop hq _ hpop
      refine ih _ _ r h ?_
      split at h1
      · rw [ok_eq_ok] at h1; subst h1; exact hq1
      · ok_simp h1
        obtain ⟨b, -, h1⟩ := h1
        split at h1
        · rw [ok_eq_ok] at h1; subst h1; exact hq1
        · ok_simp h1
          obtain ⟨res, q3, hpush, rfl⟩ := h1
          exact holdsP_push hq1 (ho _ rfl) _ hpush
    · rw [ok_eq_ok] at h; subst h; exact hq

theorem drop_where_P {K : Type} {Q : Usize} (P : Queued → Prop) (inst : table.Test K Queued)
    (q : fictionet_core.queue.Queue Queued Q) (test : K) (hq : HoldsP P q) :
    Ok (table.drop_where inst q test) (HoldsP P) := by
  intro r h
  unfold table.drop_where at h
  ok_simp h
  obtain ⟨left, -, h⟩ := h
  exact drop_where_loop_P P inst test q left r h hq

theorem noq_holdsP {L S A C Q P X : Usize} {s : Dns L S A C Q P X} (h : NoQ s) (hq : QHolds s) :
    HoldsP (fun x => isQuery x = false) s.output := by
  obtain ⟨xs, hxs⟩ := hq
  exact ⟨xs, hxs, h xs hxs⟩

theorem holdsP_noq {L S A C Q P X : Usize} {s : Dns L S A C Q P X}
    (h : HoldsP (fun x => isQuery x = false) s.output) : NoQ s ∧ QHolds s := by
  obtain ⟨xs, hxs, hall⟩ := h
  exact ⟨fun ys hys => by rw [QueueProofs.holds_unique _ _ _ hys hxs]; exact hall, xs, hxs⟩

/-- A state with no query queued, the same live rows and the same clock keeps
`J`. -/
theorem J.noq_frame {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : J m tr s) (hl : s'.lookups = s.lookups) (hnow : s'.now = s.now)
    (hq : HoldsP (fun x => isQuery x = false) s'.output)
    (hcfg : s'.config = s.config := by rfl) : J m tr s' := by
  obtain ⟨hn', hq'⟩ := holdsP_noq hq
  refine ⟨Inv2.frame h.1 (by rw [hl]; exact h.1.slots) (by rw [hl]) hnow (fun ys hys => ?_) hcfg,
    hn', hq'⟩
  obtain ⟨xs, hxs⟩ := h.2.2
  refine ⟨xs, hxs, ?_⟩
  rw [List.filter_eq_nil_iff.mpr (fun y hy => by simp [hn' ys hys y hy]),
    List.filter_eq_nil_iff.mpr (fun y hy => by simp [h.2.1 xs hxs y hy])]

/-- `clear_queries` with no query queued. -/
theorem clear_queries_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : J m tr s) :
    Ok (tick.Dns.clear_queries s slot) (fun s' => J m tr s' ∧ s'.lookups = s.lookups ∧
      s'.now = s.now) := by
  intro s' h'
  unfold tick.Dns.clear_queries at h'
  ok_simp h'
  obtain ⟨p, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨q, hq, rfl⟩ := h'
    have := drop_where_P (fun x => isQuery x = false) _ s.output p (noq_holdsP h.2.1 h.2.2) q hq
    exact ⟨h.noq_frame rfl rfl this, rfl, rfl⟩
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl, rfl⟩

theorem restart_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : J m tr s)
    (hat : at_.val < s.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot) :
    Ok (retry.Dns.restart s slot) (fun s' => J m tr s' ∧ s'.lookups.order = s.lookups.order ∧
      s'.lookups.count = s.lookups.count ∧ s'.now = s.now) := by
  intro s' h'
  unfold retry.Dns.restart at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, rfl⟩ := h'
  obtain ⟨h1, hl1, hn1⟩ := clear_queries_J s slot h s1 hs1
  rw [← hl1] at hat hslot
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine ⟨?_, by simp only; rw [hl1], by simp only; rw [hl1], hn1⟩
  refine h1.write at_ slot hat hslot hsL _ ?_ rfl rfl rfl
  exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- `Slots::slot` reads only the order. -/
theorem slot_congr {T : Type} {N : Usize} (inst : core.marker.Copy T) (sl sl' : slots.Slots T N)
    (h : sl'.order = sl.order) (at_ : Usize) :
    slots.Slots.slot inst sl' at_ = slots.Slots.slot inst sl at_ := by
  unfold slots.Slots.slot; rw [h]

/-- The facts a live position keeps through row writes. -/
def LivePos {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (at_ slot : Usize) : Prop :=
  at_.val < s.lookups.count.val ∧
    slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot

theorem LivePos.congr {L S A C Q P X : Usize} {s s' : Dns L S A C Q P X} {at_ slot : Usize}
    (h : LivePos s at_ slot) (ho : s'.lookups.order = s.lookups.order)
    (hc : s'.lookups.count = s.lookups.count) : LivePos s' at_ slot :=
  ⟨by rw [hc]; exact h.1, by rw [slot_congr _ _ _ ho]; exact h.2⟩

theorem spend_J' {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : J m tr s) (hp : LivePos s at_ slot) :
    Ok (retry.Dns.spend s slot) (fun s' => J m tr s' ∧ s'.lookups.order = s.lookups.order ∧
      s'.lookups.count = s.lookups.count) := by
  intro s' h'
  refine ⟨spend_J s at_ slot h hp.1 hp.2 s' h', ?_⟩
  unfold retry.Dns.spend at h'
  ok_simp h'
  obtain ⟨row, back, hmut, h'⟩ := h'
  split at h'
  · ok_simp h'; obtain ⟨i, -, i1, -, rfl⟩ := h'; exact ⟨rfl, rfl⟩
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨rfl, rfl⟩

/-- `finish` of a live position: one lookup fewer. -/
theorem finish_count {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure)
    (hat : at_.val < s.lookups.count.val) (hsl : SlotsOk s.lookups) :
    Ok (tick.Dns.finish s at_ why) (fun s' => s'.lookups.count.val + 1 = s.lookups.count.val) := by
  intro s' h'
  unfold tick.Dns.finish at h'
  ok_simp h'
  obtain ⟨slot, hslot, h'⟩ := h'
  obtain ⟨o, -, -, hsL, -⟩ := rowAt_slot _ _ hsl at_ slot hat hslot
  split at h'
  · ok_simp h'
    obtain ⟨p, -, i, -, i1, -, credits, -, sl, hrem, i2, -, q, -, h'⟩ := h'
    obtain ⟨-, hc, -⟩ := remove_at_order _ _ _ at_ hat hsl.1 hrem
    unfold Dns.enqueue at h'
    ok_simp h'
    obtain ⟨res, q2, -, rfl⟩ := h'
    exact hc
  · exfalso; scalar_tac

theorem retry_tcp_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (h : J m tr s) (hp : LivePos s at_ slot) :
    Ok (retry.Dns.retry_tcp s slot server) (J m tr) := by
  intro s' h'
  unfold retry.Dns.retry_tcp at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, i, -, h'⟩ := h'
  obtain ⟨o, -, h'⟩ := h'
  obtain ⟨h1, ho1, hc1, hn1⟩ := restart_J s at_ slot h hp.1 hp.2 s1 hs1
  have hp1 := hp.congr ho1 hc1
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine (spend_J' _ at_ slot ?_ ?_ s' h').1
  · refine h1.write at_ slot hp1.1 hp1.2 hsL _ ?_ rfl rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · exact hp1.congr rfl rfl

/-- A row `leave_round` returns keeps the request, the current name and the
next-send times. -/
theorem leave_round_keeps {S A : Usize} (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (SameRow p) := by
  intro p' h
  unfold lookup.leave_round at h
  ok_simp h
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, -, i, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem remove_server_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (h : J m tr s) (hp : LivePos s at_ slot) :
    Ok (retry.Dns.remove_server s at_ slot server) (fun s' => J m tr s' ∧
      (s'.lookups.count = s.lookups.count → s'.lookups.order = s.lookups.order)) := by
  intro s' h'
  unfold retry.Dns.remove_server at h'
  ok_simp h'
  obtain ⟨p, -, b, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨tried, -, row, back, hmut, i, -, i1, -, row1, hrow1, row2, hrow2, h'⟩ := h'
    obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    have hk1 := leave_round_keeps _ server row1 hrow1
    have hk2 : SameRow row1 row2 := by
      split at hrow2 <;> (rw [ok_eq_ok] at hrow2; subst hrow2; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩)
    refine (fun hh => ⟨hh.1, fun _ => hh.2.1⟩) (spend_J' _ at_ slot ?_ ?_ s' h')
    · refine h.write at_ slot hp.1 hp.2 hsL _ ?_ rfl rfl rfl
      exact ⟨hk2.1.trans hk1.1, hk2.2.1.trans hk1.2.1, hk2.2.2.1.trans hk1.2.2.1,
        hk2.2.2.2.1.trans hk1.2.2.2.1, Nat.le_trans hk2.2.2.2.2 hk1.2.2.2.2⟩
    · exact hp.congr rfl rfl
  · refine ⟨finish_J s at_ _ h hp.1 s' h', fun hc => ?_⟩
    exfalso
    have := finish_count s at_ _ hp.1 h.1.slots s' h'
    simp only at this
    rw [hc] at this
    omega

theorem consume_attempt_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (route : Route) (id : U16) (h : J m tr s)
    (hp : LivePos s at_ slot) :
    Ok (retry.Dns.consume_attempt s slot route id) (J m tr) := by
  intro s' h'
  unfold retry.Dns.consume_attempt at h'
  ok_simp h'
  obtain ⟨row, back, hmut, i, a, -, rfl⟩ := h'
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine h.write at_ slot hp.1 hp.2 hsL _ ?_ rfl rfl rfl
  exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem server_fault_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (route : Route) (id : U16) (h : J m tr s)
    (hp : LivePos s at_ slot) :
    Ok (retry.Dns.server_fault s at_ slot server route id) (J m tr) := by
  intro s' h'
  unfold retry.Dns.server_fault at h'
  ok_simp h'
  obtain ⟨s1, hs1, h'⟩ := h'
  obtain ⟨h1, ho1⟩ := remove_server_J s at_ slot server h hp s1 hs1
  split at h'
  · rename_i hc
    exact consume_attempt_J s1 at_ slot route id h1 (hp.congr (ho1 hc) hc) s' h'
  · rw [ok_eq_ok] at h'; subst h'; exact h1

theorem record_rtt_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (h : J m tr s) :
    Ok (rtt.Dns.record_rtt s slot route) (J m tr) := by
  intro s' h'
  unfold rtt.Dns.record_rtt at h'
  split at h'
  · ok_simp h'
    obtain ⟨o, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · unfold rtt.Dns.remember at h'
      ok_simp h'
      obtain ⟨sl, -, sl1, -, sl2, -, rfl⟩ := h'
      exact ⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨ys, hys, rfl⟩), h.2.1, h.2.2⟩
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-- The live row at list position `at_` has request `r`. -/
def ReqAt {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (at_ : Usize) (r : Lookup S) : Prop :=
  ∃ p, (live s.lookups)[at_.val]? = some p ∧ p.request = r

/-- A row write at a live position keeps that position's request. -/
theorem write_req {L S A C Q P X : Usize} {s s' : Dns L S A C Q P X} (hsl : SlotsOk s.lookups)
    (at_ slot : Usize) (hp : LivePos s at_ slot) (hsL : slot.val < L.val) (p' : Pending S A)
    (hsame : SameRow (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) p')
    (hl : s'.lookups = { s.lookups with rows := Aeneas.Std.Array.set s.lookups.rows slot p' })
    (r : Lookup S) (hr : ReqAt s at_ r) : ReqAt s' at_ r := by
  obtain ⟨o, ho, hso, -, hrowAt⟩ := rowAt_slot _ _ hsl at_ slot hp.1 hp.2
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
      List.getElem?_eq_getElem]
  obtain ⟨p, hp', hpr⟩ := hr
  rw [hpl] at hp'; cases hp'
  refine ⟨p', ?_, hsame.1.trans hpr⟩
  rw [hl]
  have := set_live s.lookups hsl slot p' at_.val o ho hso
  simp only [hp.1, ↓reduceIte] at this
  rw [this, List.getElem?_set_self (by rw [live_length _ hsl]; exact hp.1)]

theorem spend_req {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (at_ slot : Usize)
    (hsl : SlotsOk s.lookups) (hp : LivePos s at_ slot) (r : Lookup S) (hr : ReqAt s at_ r) :
    Ok (retry.Dns.spend s slot) (fun s' => ReqAt s' at_ r ∧ s'.now = s.now) := by
  intro s' h'
  unfold retry.Dns.spend at h'
  ok_simp h'
  obtain ⟨row, back, hmut, h'⟩ := h'
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  split at h'
  · ok_simp h'
    obtain ⟨i, hi, i1, -, rfl⟩ := h'
    refine ⟨write_req hsl at_ slot hp hsL _ ?_ rfl r hr, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, by have := DnsResolverInv.u32_pred hi; simp only; omega⟩
  · rw [ok_eq_ok] at h'; subst h'
    exact ⟨write_req hsl at_ slot hp hsL _ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩ rfl r hr, rfl⟩

theorem restart_req {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (at_ slot : Usize)
    (hsl : SlotsOk s.lookups) (hp : LivePos s at_ slot) (r : Lookup S) (hr : ReqAt s at_ r) :
    Ok (retry.Dns.restart s slot) (fun s' => ReqAt s' at_ r) := by
  intro s' h'
  unfold retry.Dns.restart at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, rfl⟩ := h'
  have hl1 : s1.lookups = s.lookups := by
    unfold tick.Dns.clear_queries at hs1
    ok_simp hs1
    obtain ⟨p, -, hs1⟩ := hs1
    split at hs1
    · ok_simp hs1; obtain ⟨q, -, rfl⟩ := hs1; rfl
    · rw [ok_eq_ok] at hs1; subst hs1; rfl
  have hr1 : ReqAt s1 at_ r := by unfold ReqAt; rw [hl1]; exact hr
  have hp1 : LivePos s1 at_ slot := hp.congr (by rw [hl1]) (by rw [hl1])
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine write_req (by rw [hl1]; exact hsl) at_ slot hp1 hsL _ ?_ rfl r hr1
  exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- `retry_classic` keeps `J`, the live position and its request. -/
theorem retry_classic_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : J m tr s) (hp : LivePos s at_ slot)
    (r : Lookup S) (hr : ReqAt s at_ r) :
    Ok (retry.Dns.retry_classic s slot) (fun s' => J m tr s' ∧ LivePos s' at_ slot ∧
      s'.now = s.now ∧ ReqAt s' at_ r) := by
  intro s' h'
  unfold retry.Dns.retry_classic at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, h'⟩ := h'
  obtain ⟨h1, ho1, hc1, hn1⟩ := restart_J s at_ slot h hp.1 hp.2 s1 hs1
  have hr1 := restart_req s at_ slot h.1.slots hp r hr s1 hs1
  have hp1 := hp.congr ho1 hc1
  have hsL := (rows_index_mut _ _ _ _ hmut).1
  set w : Dns L S A C Q P X := { s1 with
    lookups := { s1.lookups with
      rows := back ({ row with
        round_count := 0#usize, edns := false, preferred := none } : Pending S A) } } with hwdef
  have hpw : LivePos w at_ slot := hp1.congr rfl rfl
  have hw : J m tr w := by
    obtain ⟨-, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    refine h1.write at_ slot hp1.1 hp1.2 hsL _ ?_ rfl rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  have hrw : ReqAt w at_ r := by
    obtain ⟨-, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    refine write_req h1.1.slots at_ slot hp1 hsL _ ?_ rfl r hr1
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  obtain ⟨h3, ho3, hc3⟩ := spend_J' w at_ slot hw hpw s' h'
  obtain ⟨hr3, hn3⟩ := spend_req w at_ slot hw.1.slots hpw r hrw s' h'
  exact ⟨h3, hpw.congr ho3 hc3, by rw [hn3]; exact hn1, hr3⟩

/-- What the reply step needs of the record: for the lookup the reply is for
and the server the engine finds it came from, a reply from that server is
the last event of that server's record. -/
def ReplyLast {L S A C Q P X : Usize} (tr : List (LEv S)) (s : Dns L S A C Q P X) (at_ : Usize)
    (route : Route) : Prop :=
  ∀ p, (live s.lookups)[at_.val]? = some p → ∀ slot k,
    slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot →
    reply.Dns.route_server s slot route = ok k →
    ∀ hk : k.val < S.val, k.val < cntOf p.request →
      lastSend ((lifeOf tr p.request.handle).filterMap
        (bevOf p.request.handle (serverOf p.request k.val hk))) = none

/-- `take_reply` at a live position, with nothing queued and the reply last in
its lookup's record, keeps `J`. -/
theorem take_reply_J {B : Type} {L S A C Q P X R : Usize} {m : Nat} {tr : List (LEv S)}
    (inst : message.Octets B) (s : Dns L S A C Q P X) (at_ : Usize) (route : Route)
    (msg : message.Message B R) (h : J m tr s) (hrep : ReplyLast tr s at_ route) :
    Ok (reply.Dns.take_reply inst s at_ route msg) (fun r => J m tr r.2) := by
  intro r h'
  unfold reply.Dns.take_reply at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · rename_i hge
    have hat : at_.val < s.lookups.count.val := by scalar_tac
    ok_simp h'
    obtain ⟨slot, hslot, h'⟩ := h'
    have hp : LivePos s at_ slot := ⟨hat, hslot⟩
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨server, hserver, p, hp0, ha, -, h'⟩ := h'
      obtain ⟨o, -, -, hsL, hrowAt⟩ := rowAt_slot _ _ h.1.slots at_ slot hat hslot
      obtain ⟨-, rfl⟩ := rows_index _ _ _ hp0
      have hpl : (live s.lookups)[at_.val]? = some
          (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
        rw [live_getElem? _ h.1.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
          List.getElem?_eq_getElem]
      split at h'
      · ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        exact finish_J s at_ _ h hat s1 hs1
      · unfold reply.Dns.again_over_tcp at h'
        ok_simp h'
        obtain ⟨p1, -, i, -, h'⟩ := h'
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_J s at_ _ h hat s1 hs1
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact retry_tcp_J s at_ slot server h hp s1 hs1
      · unfold reply.Dns.again_classic at h'
        ok_simp h'
        obtain ⟨p1, -, b, -, h'⟩ := h'
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, s2, hs2, rfl⟩ := h'
          have hr0 : ReqAt s at_ (s.lookups.rows.val[slot.val]'(by
              rw [s.lookups.rows.property]; exact hsL)).request := ⟨_, hpl, rfl⟩
          obtain ⟨h1, hp1, hn1, hr1⟩ := retry_classic_J s at_ slot h hp _ hr0 s1 hs1
          obtain ⟨hi2, hn2⟩ := replied_inv2 s1 at_ slot server h1.1 h1.2.1 hp1.1 hp1.2 (by
            intro p2 hp2 hk hkc
            obtain ⟨p3, hp3, hp3r⟩ := hr1
            rw [hp2] at hp3; cases hp3
            rw [hp3r] at hkc ⊢
            exact hrep _ hpl slot server hslot hserver hk hkc) s2 hs2
          refine ⟨hi2, hn2, ?_⟩
          obtain ⟨sn, hrs, -, -⟩ := DnsEngineTakeReplyServer.replied_spec s1 slot server _
            (List.getElem?_eq_getElem (by rw [s1.lookups.rows.property]; scalar_tac))
          rw [hrs, ok_eq_ok] at hs2
          subst hs2
          exact h1.2.2
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_J s at_ _ h hat s1 hs1
      · ok_simp h'
        obtain ⟨i, -, s1, hs1, h'⟩ := h'
        have h1 := server_fault_J s at_ slot server route i h hp s1 hs1
        split at h' <;> (rw [ok_eq_ok] at h'; subst h'; exact h1)
      · ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        exact record_rtt_J s slot route h s1 hs1

end DnsResolverLog
