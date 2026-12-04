import DnsEngine.Lemmas.Resolver.LogInv
import DnsEngine.Effect.Reply.Lookup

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
    (hcfg : s'.config = s.config := by rfl)
    (hg : RowGood s.config (lifeOf tr (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request.handle)
        (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) →
      RowGood s.config (lifeOf tr (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request.handle) p' :=
      by exact fun g => RowGood.keep Keep.of g)
    (htcps : p'.tcp_sends = (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).tcp_sends := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) : J m tr s' := by
  obtain ⟨hi, hn, hh⟩ := h
  obtain ⟨o, ho, hso, -, hrowAt⟩ := rowAt_slot _ _ hi.slots at_ slot hat hslot
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hi.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
      List.getElem?_eq_getElem]
  refine ⟨Inv2.setRow hi (by rw [hl]; exact hi.slots) at_.val p' (fun p hp => ?_) ?_ hnow hq hcfg
      hconn, fun xs hxs => hn xs (hq ▸ hxs), by rw [QHolds, hq]; exact hh⟩
  · rw [hpl] at hp; cases hp; exact ⟨hsame, hg, htcps⟩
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
    (p' : Pending S A) (hsame : SameRow row p')
    (hg : RowGood s.config (lifeOf tr row.request.handle) row →
      RowGood s.config (lifeOf tr row.request.handle) p' := by exact fun g => RowGood.keep Keep.of g)
    (htcps : p'.tcp_sends = row.tcp_sends := by rfl) :
    J m tr { s with lookups := { s.lookups with rows := back p' } } := by
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  exact h.write at_ slot hat hslot hsL p' hsame rfl rfl rfl (hg := hg) (htcps := htcps)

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
    (hat : at_.val < s.lookups.count.val)
    (hwhy : ∀ p, (live s.lookups)[at_.val]? = some p →
      FailReason s.config tr p.request.handle why s.now.val) :
    Ok (tick.Dns.finish s at_ why) (J m tr) := by
  intro s' h'
  obtain ⟨-, hq, hfrom⟩ := finish_queue s at_ why h.2.2 s' h'
  exact ⟨finish_inv2 s at_ why h.1 hat h.2.2 hwhy s' h', hfrom.noq h.2.1, hq⟩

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

/-- A queued output with no query: a failure with an allowed reason, or no
failure. -/
def FP {L S A C Q P X : Usize} (tr : List (LEv S)) (s : Dns L S A C Q P X) (x : Queued) : Prop :=
  isQuery x = false ∧ ∀ hh why, x = .Failed hh why → FailReason s.config tr hh why s.now.val

theorem noq_holdsFP {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)} {s : Dns L S A C Q P X}
    (h : J m tr s) : HoldsP (FP tr s) s.output := by
  obtain ⟨xs, hxs⟩ := h.2.2
  exact ⟨xs, hxs, fun x hx => ⟨h.2.1 xs hxs x hx, fun hh why he => by
    subst he; exact h.1.fails xs hxs hh why hx⟩⟩

/-- A state with no query queued, the same live rows and the same clock keeps
`J`. -/
theorem J.noq_frame {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : J m tr s) (hl : s'.lookups = s.lookups) (hnow : s'.now = s.now)
    (hq : HoldsP (FP tr s) s'.output)
    (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) : J m tr s' := by
  have hq0 : HoldsP (fun x => isQuery x = false) s'.output := by
    obtain ⟨ys, hys, hall⟩ := hq; exact ⟨ys, hys, fun x hx => (hall x hx).1⟩
  obtain ⟨hn', hq'⟩ := holdsP_noq hq0
  refine ⟨Inv2.frame h.1 (by rw [hl]; exact h.1.slots) (by rw [hl]) hnow (fun ys hys => ?_) hcfg
      hconn, hn', hq'⟩
  obtain ⟨xs, hxs⟩ := h.2.2
  obtain ⟨ys0, hys0, hall⟩ := hq
  have hyy := QueueProofs.holds_unique _ _ _ hys hys0
  subst hyy
  refine ⟨xs, hxs, ?_, fun hh why hm => Or.inr ?_⟩
  · rw [List.filter_eq_nil_iff.mpr (fun y hy => by simp [hn' ys hys y hy]),
      List.filter_eq_nil_iff.mpr (fun y hy => by simp [h.2.1 xs hxs y hy])]
  · rw [hcfg, hnow]; exact (hall _ hm).2 hh why rfl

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
    have := drop_where_P (FP tr s) _ s.output p (noq_holdsFP h) q hq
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
    (hg := fun g => RowGood.keep (Keep.of (h7 := fun a ha => by simp [attList] at ha)) g)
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

/-- The live row at a live position. -/
theorem livePos_row {L S A C Q P X : Usize} {s : Dns L S A C Q P X} (hsl : SlotsOk s.lookups)
    {at_ slot : Usize} (hp : LivePos s at_ slot) :
    ∃ hsL : slot.val < L.val, (live s.lookups)[at_.val]? =
      some (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
  obtain ⟨o, -, -, hsL, hrowAt⟩ := rowAt_slot _ _ hsl at_ slot hp.1 hp.2
  refine ⟨hsL, ?_⟩
  rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
    List.getElem?_eq_getElem]

/-- `1 << k` on 64 bits: below 64 it is `2 ^ k`, and nothing else. -/
theorem shl_one (k : Usize) (i : U64) (h : (1#u64 <<< k) = ok i) :
    k.val < 64 ∧ i.val = 2 ^ k.val := by
  by_cases hk : k.val < 64
  · obtain ⟨z, hz, hzv, -⟩ := spec_ok
      (UScalar.ShiftLeft_spec (x := 1#u64) (y := k) (UScalar.size .U64) (by scalar_tac) rfl)
    rw [hz, ok_eq_ok] at h
    subst h
    refine ⟨hk, ?_⟩
    rw [hzv, show (1#u64).val = 1 from rfl, Nat.one_shiftLeft]
    have hsz : UScalar.size .U64 = 2 ^ 64 := by rw [UScalar.size_def]; rfl
    rw [hsz]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)
  · exfalso
    have hk' : ¬ (k.val < UScalarTy.U64.numBits) := by simpa using hk
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hk',
      ↓reduceIte] at h
    exact fail_not_ok h

/-- Bit `j` of `a ||| 2 ^ k`: bit `j` of `a`, or `j = k`. -/
theorem bit_or_pow (a k j : Nat) :
    (a ||| 2 ^ k) / 2 ^ j % 2 = 1 ↔ a / 2 ^ j % 2 = 1 ∨ j = k := by
  have h1 : ∀ x, x / 2 ^ j % 2 = 1 ↔ x.testBit j = true := fun x => by
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  rw [h1, h1, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff]
  exact or_congr Iff.rfl eq_comm

theorem retry_tcp_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (h : J m tr s) (hp : LivePos s at_ slot)
    (hS : S.val ≤ 64)
    (hsc : ∀ p, (live s.lookups)[at_.val]? = some p → server.val < cntOf p.request) :
    Ok (retry.Dns.retry_tcp s slot server) (J m tr) := by
  intro s' h'
  unfold retry.Dns.retry_tcp at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, i, hi, h'⟩ := h'
  obtain ⟨o, ho, h'⟩ := h'
  obtain ⟨h1, ho1, hc1, hn1⟩ := restart_J s at_ slot h hp.1 hp.2 s1 hs1
  have hp1 := hp.congr ho1 hc1
  obtain ⟨hsL0, hpl0⟩ := livePos_row h.1.slots hp
  have hr1 := restart_req s at_ slot h.1.slots hp _ ⟨_, hpl0, rfl⟩ s1 hs1
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  obtain ⟨hsL1, hpl1⟩ := livePos_row h1.1.slots hp1
  have hreq1 : (s1.lookups.rows.val[slot.val]'(by rw [s1.lookups.rows.property]; exact hsL)).request =
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL0)).request := by
    obtain ⟨q, hq, hqr⟩ := hr1
    rw [hpl1] at hq; cases hq; exact hqr
  have hsc1 := hsc _ hpl0
  rw [← hreq1] at hsc1
  refine (spend_J' _ at_ slot ?_ ?_ s' h').1
  · refine h1.write at_ slot hp1.1 hp1.2 hsL _ ?_ rfl rfl rfl (hg := fun g => ?_)
    · exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    · refine ⟨g.removedOk, g.unreach, fun k hk => ?_, (fun ht => by cases ht), g.attServers,
        g.required, g.asked, g.cntPos⟩
      rw [DnsEngineRetry.eligible_spec, ok_eq_ok] at hi
      subst hi
      split at ho
      · rename_i hc
        simp only [lift, bind_ok, ok_eq_ok] at ho
        subst ho
        simp only [Option.some.injEq] at hk
        subst hk
        have hcast : (UScalar.cast .U8 server).val = server.val := by
          have : server.val < 256 := by
            have := Nat.lt_of_lt_of_le hsc1 (by unfold cntOf; omega : cntOf _ ≤ S.val); omega
          scalar_tac
        have hc' := of_decide_eq_true hc
        refine ⟨by rw [hcast]; exact hsc1, fun hb => hc'.1 (by rw [hcast] at hb; exact hb), ?_⟩
        rw [hcast]
        exact hc'.2
      · rw [ok_eq_ok] at ho; subst ho; cases hk
  · exact hp1.congr rfl rfl

/-- A row `leave_round` returns keeps the request, the current name and the
next-send times. -/
theorem leave_round_keeps {S A : Usize} (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (fun p' => SameRow p p' ∧ Keep p p' ∧ p'.next = p.next) := by
  intro p' h
  unfold lookup.leave_round at h
  ok_simp h
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, -, i, -, rfl⟩ := h
    exact ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, Keep.of, rfl⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, Keep.of, rfl⟩

theorem remove_server_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (h : J m tr s) (hp : LivePos s at_ slot)
    (hErr : ∀ p, (live s.lookups)[at_.val]? = some p → ∀ hk : server.val < S.val,
      server.val < cntOf p.request →
        ErrFrom (lifeOf tr p.request.handle) p.request.handle (serverOf p.request server.val hk)) :
    Ok (retry.Dns.remove_server s at_ slot server) (fun s' => J m tr s' ∧
      (s'.lookups.count = s.lookups.count → s'.lookups.order = s.lookups.order)) := by
  intro s' h'
  obtain ⟨hsL0, hpl0⟩ := livePos_row h.1.slots hp
  unfold retry.Dns.remove_server at h'
  ok_simp h'
  obtain ⟨p, hp0, b, hb, h'⟩ := h'
  obtain ⟨hsL', rfl⟩ := rows_index _ _ _ hp0
  set p := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL0)
  have hg := h.1.rowsGood p (List.mem_of_getElem? hpl0)
  obtain ⟨b', hb', hbiff⟩ := DnsEngineTakeReplyFault.others_live_spec p server
  rw [hb, ok_eq_ok] at hb'
  subst hb'
  have hcnt : (if p.request.server_count < S then p.request.server_count else S).val = cntOf p.request := by
    unfold cntOf; split <;> scalar_tac
  split at h'
  · ok_simp h'
    obtain ⟨tried, -, row, back, hmut, i, hi, i1, hi1, row1, hrow1, row2, hrow2, h'⟩ := h'
    obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    obtain ⟨hk64, hiv⟩ := shl_one server i hi
    simp only [lift, ok_eq_ok] at hi1
    subst hi1
    obtain ⟨hk1, hkk1, hn1⟩ := leave_round_keeps _ server row1 hrow1
    have hk2 : SameRow row1 row2 ∧ Keep row1 row2 := by
      split at hrow2 <;> (rw [ok_eq_ok] at hrow2; subst hrow2; exact ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, Keep.of⟩)
    obtain ⟨hk2, hkk2⟩ := hk2
    obtain ⟨r1, m1, -, t1, ts1, us1, e1, a1⟩ := hkk1
    obtain ⟨r2, m2, -, t2, ts2, us2, e2, a2⟩ := hkk2
    simp only at r1 m1 t1 ts1 us1 e1 a1
    refine (fun hh => ⟨hh.1, fun _ => hh.2.1⟩) (spend_J' _ at_ slot ?_ ?_ s' h')
    · refine h.write at_ slot hp.1 hp.2 hsL _ ?_ rfl rfl rfl (hg := fun _ => ?_)
        (htcps := by simp only; rw [ts2, ts1])
      · exact ⟨hk2.1.trans hk1.1, hk2.2.1.trans hk1.2.1, hk2.2.2.1.trans hk1.2.2.1,
          hk2.2.2.2.1.trans hk1.2.2.2.1, Nat.le_trans hk2.2.2.2.2 hk1.2.2.2.2⟩
      · -- the row with server `server` removed
        have hmask : ∀ j, RemovedBit { row2 with next := s.now, preferred := none } j ↔
            RemovedBit p j ∨ (j < 64 ∧ j = server.val) := by
          intro j
          unfold RemovedBit
          simp only [m2, m1, UScalar.val_or, hiv]
          constructor
          · rintro ⟨hj, hb⟩
            rcases (bit_or_pow _ _ _).mp hb with hb | hb
            · exact Or.inl ⟨hj, hb⟩
            · exact Or.inr ⟨hj, hb⟩
          · rintro (⟨hj, hb⟩ | ⟨hj, hb⟩)
            · exact ⟨hj, (bit_or_pow _ _ _).mpr (Or.inl hb)⟩
            · exact ⟨hj, (bit_or_pow _ _ _).mpr (Or.inr hb)⟩
        have hreq : ({ row2 with next := s.now, preferred := none } : Pending S A).request = p.request := by
          simp only; rw [r2, r1]
        refine ⟨fun j hj hjc hr => ?_, fun j hj hjc hu => ?_, (fun k hk => by cases hk),
          fun ht a ha => ?_, fun a ha loc rem hr => ?_, fun hr => ?_, fun he => ?_, ?_⟩
        · rw [hreq] at hjc ⊢
          rcases (hmask j).mp hr with hr | ⟨-, rfl⟩
          · exact hg.removedOk j hj hjc hr
          · exact Or.inr (hErr p hpl0 hj hjc)
        · rw [hreq] at hjc hu
          exact (hmask j).mpr (Or.inl (hg.unreach j hj hjc hu))
        · simp only at ht a ha
          rw [t2, t1] at ht
          exact hg.udpOnly ht a (a1 a (a2 a ha))
        · rw [hreq]; exact hg.attServers a (a1 a (a2 a ha)) loc rem hr
        · simp only; rw [e2, e1]; exact hg.required (by rw [← hreq]; exact hr)
        · rw [hreq]; simp only at he; rw [e2, e1] at he; exact hg.asked he
        · rw [hreq]; exact hg.cntPos
    · exact hp.congr rfl rfl
  · rename_i hbf
    refine ⟨finish_J s at_ _ h hp.1 (fun p' hp' => ?_) s' h', fun hc => ?_⟩
    · rw [hpl0] at hp'; cases hp'
      refine Or.inr ⟨tr, List.prefix_refl tr, p.request, (h.1.begun p (List.mem_of_getElem? hpl0)).1,
        hg.cntPos, fun j hj hjc => ?_⟩
      by_cases hjs : j = server.val
      · subst hjs
        exact Or.inr (Or.inl (hErr p hpl0 hj hjc))
      · have hrj : RemovedBit p j := by
          by_contra hn
          exact hbf (hbiff.mpr ⟨j, by rw [hcnt]; exact hjc, hjs, hn⟩)
        rcases hg.removedOk j hj hjc hrj with hu | he
        · exact Or.inl hu
        · exact Or.inr (Or.inl he)
    · exfalso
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
  obtain ⟨row, back, hmut, i, a, hrl, rfl⟩ := h'
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  unfold table.remove at hrl
  have hsub := remove_loop_sub _ _ (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).attempts
    (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).attempt_count
    (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).attempt_count.val
    _ 0#usize 0#usize (by simp) (le_refl _) (fun _ _ _ => rfl) (fun x hx => by simp at hx) _ hrl
  refine h.write at_ slot hp.1 hp.2 hsL _ ?_ rfl rfl rfl
    (hg := fun g => RowGood.keep (Keep.of (h7 := fun x hx => hsub x hx)) g)
  exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem server_fault_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (route : Route) (id : U16) (h : J m tr s)
    (hp : LivePos s at_ slot)
    (hErr : ∀ p, (live s.lookups)[at_.val]? = some p → ∀ hk : server.val < S.val,
      server.val < cntOf p.request →
        ErrFrom (lifeOf tr p.request.handle) p.request.handle (serverOf p.request server.val hk)) :
    Ok (retry.Dns.server_fault s at_ slot server route id) (J m tr) := by
  intro s' h'
  unfold retry.Dns.server_fault at h'
  ok_simp h'
  obtain ⟨s1, hs1, h'⟩ := h'
  obtain ⟨h1, ho1⟩ := remove_server_J s at_ slot server h hp hErr s1 hs1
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
      exact ⟨Inv2.frame h.1 h.1.slots rfl rfl (QKeep.same rfl), h.2.1, h.2.2⟩
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-- `retry_classic` keeps `J`, the live position and its request. -/
theorem retry_classic_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : J m tr s) (hp : LivePos s at_ slot)
    (r : Lookup S) (hr : ReqAt s at_ r) (hopt : r.edns ≠ .Required) :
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
    obtain ⟨hsL1, hpl1⟩ := livePos_row h1.1.slots hp1
    have hreq1 : (s1.lookups.rows.val[slot.val]'(by rw [s1.lookups.rows.property]; exact hsL)).request
        = r := by
      obtain ⟨q, hq, hqr⟩ := hr1
      rw [hpl1] at hq; cases hq; exact hqr
    refine h1.write at_ slot hp1.1 hp1.2 hsL _ ?_ rfl rfl rfl (hg := fun g => ?_)
    · exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    · refine ⟨g.removedOk, g.unreach, (fun k hk => by cases hk), g.udpOnly, g.attServers,
        (fun hrq => absurd (hreq1 ▸ hrq) hopt), (fun he => by cases he), g.cntPos⟩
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

/-- What the header decides, as the run's reply facts show it: TC over TCP;
an error RCODE other than NXDOMAIN; BADVERS, or no OPT with FORMERR, NOTIMP or
EDNS required, to a lookup with EDNS on. -/
theorem classify_facts {B : Type} {R S A : Usize} (inst : message.Octets B) (p : Pending S A)
    (route : Route) (msg : message.Message B R) (act : reply.HeaderAction)
    (h : reply.classify_header inst p route msg = ok act) :
    (act = .Truncated → (factsOf inst route msg).tc = true ∧ (factsOf inst route msg).tcp = true) ∧
    (act = .ServerFault → (factsOf inst route msg).rcode ≠ 0 ∧ (factsOf inst route msg).rcode ≠ 3) ∧
    (act = .EdnsFailure → p.edns = true ∧ ((factsOf inst route msg).rcode = 16 ∨
      ((factsOf inst route msg).opt = false ∧ ((factsOf inst route msg).rcode = 1 ∨
        (factsOf inst route msg).rcode = 4 ∨ p.request.edns = .Required)))) := by
  unfold reply.classify_header at h
  obtain ⟨b, hb, h⟩ := DnsResolverInv.bind_eq_ok.mp h
  have htc : (factsOf inst route msg).tc = b := by simp [factsOf, hb, ofResult_ok]
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    cases route with
    | Udp loc rem =>
      unfold reply.truncation at h; rw [ok_eq_ok] at h; subst h
      exact ⟨(fun he => by cases he), (fun he => by cases he), (fun he => by cases he)⟩
    | Tcp key =>
      unfold reply.truncation at h; rw [ok_eq_ok] at h; subst h
      exact ⟨fun _ => ⟨htc, rfl⟩, (fun he => by cases he), (fun he => by cases he)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rc, hrc, h⟩ := DnsResolverInv.bind_eq_ok.mp h
    have hrcv : (factsOf inst route msg).rcode = rc.val := by simp [factsOf, hrc, ofResult_ok]
    split at h
    · rename_i hc
      rw [ok_eq_ok] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨(fun he => by cases he), (fun he => by cases he), fun _ => ⟨hc.2, Or.inl ?_⟩⟩
      rw [hrcv, hc.1]; rfl
    · obtain ⟨b1, hb1, h⟩ := DnsResolverInv.bind_eq_ok.mp h
      split at h
      · rename_i hc1
        rw [ok_eq_ok] at h; subst h
        refine ⟨(fun he => by cases he), (fun he => by cases he), fun _ => ?_⟩
        unfold reply.edns_refused at hb1
        cases he : p.edns with
        | false => rw [he] at hb1; simp at hb1; subst hb1; cases hc1
        | true =>
          rw [he] at hb1
          simp only [↓reduceIte] at hb1
          obtain ⟨ho, hho, hb1⟩ := DnsResolverInv.bind_eq_ok.mp hb1
          have hopt : (factsOf inst route msg).opt = ho := by simp [factsOf, hho, ofResult_ok]
          cases ho with
          | true => simp at hb1; subst hb1; cases hc1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hb1
            obtain ⟨b2, hb2, hb1⟩ := DnsResolverInv.bind_eq_ok.mp hb1
            rw [ok_eq_ok] at hb1
            subst hb1
            refine ⟨rfl, Or.inr ⟨hopt, ?_⟩⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
            rcases hc1 with (h1 | h4) | hm
            · left; rw [hrcv, h1]; rfl
            · right; left; rw [hrcv, h4]; rfl
            · right; right
              cases hmode : p.request.edns <;> rw [hmode] at hb2 <;> simp at hb2 <;>
                first | rfl | (subst hb2; cases hm)
      · split at h
        · rename_i hc2
          rw [ok_eq_ok] at h; subst h
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc2
          refine ⟨(fun he => by cases he), fun _ => ⟨?_, ?_⟩, (fun he => by cases he)⟩
          · rw [hrcv]; intro h0; exact hc2.1 (UScalar.eq_of_val_eq (by rw [h0]; rfl))
          · rw [hrcv]; intro h3; exact hc2.2 (UScalar.eq_of_val_eq (by rw [h3]; rfl))
        · rw [ok_eq_ok] at h; subst h
          exact ⟨(fun he => by cases he), (fun he => by cases he), (fun he => by cases he)⟩

/-- A reply `reply_lookup` names a lookup for answers one of its transmissions
on the reply's route: over UDP, one to the reply's source. -/
theorem reply_lookup_att {B : Type} {L S A C Q P X R : Usize} (inst : message.Octets B)
    (s : Dns L S A C Q P X) (route : Route) (msg : message.Message B R) (at_ : Usize)
    (hsl : SlotsOk s.lookups)
    (h : reply.Dns.reply_lookup inst s route msg = ok at_) (hat : at_.val < s.lookups.count.val) :
    ∀ loc rem, route = .Udp loc rem → ∀ p, (live s.lookups)[at_.val]? = some p →
      ∃ a ∈ attList p, ∃ loc' rem', a.route = .Udp loc' rem' ∧ epOf rem' = epOf rem := by
  intro loc rem hr p hp
  subst hr
  unfold reply.Dns.reply_lookup at h
  obtain ⟨b, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h; subst h; omega
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨o, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
    split at h
    · rw [ok_eq_ok] at h; subst h; omega
    · simp only [bind_ok, bind_tc_ok, ↓reduceIte] at h
      obtain ⟨i1, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
      obtain ⟨i2, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
      unfold reply.first_answered at h
      obtain ⟨slot, hs, hslot, hans⟩ := DnsEngineReplyLookup.first_answered_loop_lt inst s.lookups
        s.now (.Udp loc rem) msg _ s.lookups.count.val 0#usize at_ (by simp) h hat
      obtain ⟨-, ⟨i, hi, hic, htest⟩, -⟩ := DnsEngineReplyLookup.answered_true inst _ s.now _ msg _ hans
      obtain ⟨hsL, hpl⟩ := livePos_row hsl ⟨hat, hslot⟩
      rw [hpl] at hp; cases hp
      set q := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hs)
      set a := q.attempts.val[i]'(by rw [q.attempts.property]; exact hi)
      refine ⟨a, ?_, ?_⟩
      · unfold attList
        exact List.mem_take_iff_getElem.mpr ⟨i, by simp [q.attempts.property]; omega, rfl⟩
      · unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test at htest
        split at htest
        · simp at htest
        · obtain ⟨bs, hbs, htest⟩ := DnsResolverInv.bind_eq_ok.mp htest
          cases bs with
          | false => simp at htest
          | true =>
            cases har : a.route with
            | Tcp key =>
              rw [har] at hbs
              unfold Route.same Route.is_tcp at hbs
              simp at hbs
            | Udp loc' rem' =>
              rw [har] at hbs
              unfold Route.same at hbs
              obtain ⟨b3, hb3, hbs⟩ := DnsResolverInv.bind_eq_ok.mp hbs
              cases b3 with
              | false => simp at hbs
              | true =>
                simp only [↓reduceIte] at hbs
                obtain ⟨r4, hr4, hiff⟩ := DnsEngineTakeReplyServer.endpoint_same_iff rem' rem
                rw [hr4, ok_eq_ok] at hbs
                subst hbs
                exact ⟨loc', rem', rfl, hiff.mp rfl⟩

/-- `take_reply` at a live position, with nothing queued and the reply last in
its lookup's record, keeps `J`; a failure it reports rests on the reply the run
shows: TC over TCP (RFC 2181 9), BADVERS or no OPT where EDNS is required
(RFC 6891 6.2.2), or no server left that did not fail (RFC 1035 7.2). -/
theorem take_reply_J {B : Type} {L S A C Q P X R : Usize} {m : Nat} {tr : List (LEv S)}
    (inst : message.Octets B) (s : Dns L S A C Q P X) (at_ : Usize) (route : Route)
    (msg : message.Message B R) (h : J m tr s) (hrep : ReplyLast tr s at_ route)
    (hS : S.val ≤ 64)
    (hev : ∀ p, (live s.lookups)[at_.val]? = some p →
      LEv.reply p.request.handle s.now (srcOf s route) (factsOf inst route msg) ∈
        lifeOf tr p.request.handle)
    (hsrc : ∀ p, (live s.lookups)[at_.val]? = some p → ∀ slot k,
      slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot →
      reply.Dns.route_server s slot route = ok k → ∀ hk : k.val < S.val, k.val < cntOf p.request →
        srcOf s route = some (serverOf p.request k.val hk))
    (hans : ∀ loc rem, route = .Udp loc rem → ∀ p, (live s.lookups)[at_.val]? = some p →
      ∃ a ∈ attList p, ∃ loc' rem', a.route = .Udp loc' rem' ∧ epOf rem' = epOf rem) :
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
      obtain ⟨server, hserver, p, hp0, ha, hact, h'⟩ := h'
      obtain ⟨o, -, -, hsL, hrowAt⟩ := rowAt_slot _ _ h.1.slots at_ slot hat hslot
      obtain ⟨hsL', rfl⟩ := rows_index _ _ _ hp0
      have hpl : (live s.lookups)[at_.val]? = some
          (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
        rw [live_getElem? _ h.1.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
          List.getElem?_eq_getElem]
      set p := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)
      have hpm : p ∈ live s.lookups := List.mem_of_getElem? hpl
      have hg := h.1.rowsGood p hpm
      obtain ⟨hfT, hfS, hfE⟩ := classify_facts inst p route msg ha hact
      have hbeg := (h.1.begun p hpm).1
      have hcnt : (if p.request.server_count < S then p.request.server_count else S).val =
          cntOf p.request := by unfold cntOf; split <;> scalar_tac
      split at h'
      · -- RFC 2181 9: TC over TCP
        rename_i hT
        ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        refine finish_J s at_ _ h hat (fun p' hp' => ?_) s1 hs1
        rw [hpl] at hp'; cases hp'
        obtain ⟨htc, htcp⟩ := hfT rfl
        exact Or.inr ⟨tr, List.prefix_refl tr, p.request, hbeg, _, _, _, hev p hpl, htc, htcp⟩
      · rename_i hT
        unfold reply.Dns.again_over_tcp at h'
        ok_simp h'
        obtain ⟨p1, hp1, i, hi, h'⟩ := h'
        obtain ⟨hsL'', rfl⟩ := rows_index _ _ _ hp1
        have hiv : i = (if p.request.server_count < S then p.request.server_count else S) := by
          have := DnsEngineTakeReplyServer.server_count_spec p.request
          rw [this, ok_eq_ok] at hi; exact hi.symm
        split at h'
        · -- the reply came over UDP from none of the lookup's servers: impossible
          rename_i hge2
          exfalso
          cases hroute : route with
          | Tcp key =>
            subst hroute
            unfold reply.classify_header at hact
            obtain ⟨b, -, hact⟩ := DnsResolverInv.bind_eq_ok.mp hact
            cases b with
            | true => simp only [↓reduceIte] at hact; unfold reply.truncation at hact; simp at hact
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hact
              obtain ⟨rc, -, hact⟩ := DnsResolverInv.bind_eq_ok.mp hact
              split at hact
              · rw [ok_eq_ok] at hact; cases hact
              · obtain ⟨b1, -, hact⟩ := DnsResolverInv.bind_eq_ok.mp hact
                split at hact
                · rw [ok_eq_ok] at hact; cases hact
                · split at hact <;> (rw [ok_eq_ok] at hact; cases hact)
          | Udp loc rem =>
            subst hroute
            obtain ⟨a, ha', loc', rem', har, hre⟩ := hans loc rem rfl p hpl
            obtain ⟨j, hj, hjc, hje⟩ := hg.attServers a ha' loc' rem' har
            unfold reply.Dns.route_server at hserver
            rw [(DnsEngineTakeReplyRetry.row_index _ slot p (List.getElem?_eq_getElem _)).2] at hserver
            simp only [bind_ok, bind_tc_ok] at hserver
            obtain ⟨k, hk, hkr, hbefore, -⟩ := DnsEngineTakeReplyServer.server_at_spec p rem
            rw [hserver, ok_eq_ok] at hk
            subst hk
            rw [hiv] at hge2
            have hkc : (if p.request.server_count < S then p.request.server_count else S).val ≤ server.val := by
              scalar_tac
            rw [hcnt] at hkc
            exact hbefore j hj (by omega) (by have := hje.symm.trans hre; exact this)
        · rename_i hlt2
          ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          refine retry_tcp_J s at_ slot server h hp hS (fun p' hp' => ?_) s1 hs1
          rw [hpl] at hp'; cases hp'
          rw [hiv] at hlt2
          have : server.val < (if p.request.server_count < S then p.request.server_count else S).val := by
            scalar_tac
          rw [hcnt] at this; exact this
      · rename_i hE
        unfold reply.Dns.again_classic at h'
        ok_simp h'
        obtain ⟨p1, hp1, b, hb, h'⟩ := h'
        obtain ⟨hsL'', rfl⟩ := rows_index _ _ _ hp1
        split at h'
        · rename_i hcond
          ok_simp h'
          obtain ⟨s1, hs1, s2, hs2, rfl⟩ := h'
          have hr0 : ReqAt s at_ p.request := ⟨_, hpl, rfl⟩
          have hopt : p.request.edns ≠ .Required := by
            intro hrq
            rw [hrq] at hb; simp at hb; subst hb
            simp at hcond
          obtain ⟨h1, hp1, hn1, hr1⟩ := retry_classic_J s at_ slot h hp _ hr0 hopt s1 hs1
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
        · -- RFC 6891 6.2.2: EDNS required, and the server failed it
          rename_i hcond
          ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          refine finish_J s at_ _ h hat (fun p' hp' => ?_) s1 hs1
          rw [hpl] at hp'; cases hp'
          obtain ⟨hon, hrc⟩ := hfE rfl
          have hreq : p.request.edns = .Required := by
            have hoff := hg.asked hon
            cases hm : p.request.edns with
            | Off => exact absurd hm hoff
            | Required => rfl
            | Optional =>
              rw [hm] at hb; simp at hb; subst hb
              simp at hcond
              exact absurd (hon.symm.trans hcond) (by decide)
          obtain ⟨xs, hxs⟩ := h.2.2
          refine Or.inr ⟨tr, List.prefix_refl tr, p.request, hbeg, hreq,
            (h.1.optOk xs hxs p hpm hreq).1, _, _, _, hev p hpl, ?_⟩
          rcases hrc with h16 | ⟨hno, -⟩
          · exact Or.inl h16
          · exact Or.inr hno
      · -- RFC 1035 7.2: a server fault
        rename_i hF
        ok_simp h'
        obtain ⟨i, -, s1, hs1, h'⟩ := h'
        have h1 := server_fault_J s at_ slot server route i h hp (fun p' hp' hk hkc => by
          rw [hpl] at hp'; cases hp'
          obtain ⟨h0, h3⟩ := hfS rfl
          have hs := hsrc p hpl slot server hslot hserver hk hkc
          have he := hev p hpl
          rw [hs] at he
          exact ⟨s.now, _, he, h0, h3⟩) s1 hs1
        split at h' <;> (rw [ok_eq_ok] at h'; subst h'; exact h1)
      · ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        exact record_rtt_J s slot route h s1 hs1

end DnsResolverLog
