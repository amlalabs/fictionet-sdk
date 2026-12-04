import DnsEngine.Lemmas.Resolver.LogInv.Send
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

variable {L S A C Q P X : Usize}

/-- The queue holds some list. -/
def QHolds (s : Dns L S A C Q P X) : Prop :=
  ∃ xs, QueueProofs.Holds s.output xs

/-- What the reply step keeps: `Inv2`, nothing queued but outputs that are not
queries, and a queue that holds a list. -/
def J (m : Nat) (tr : List (LEv S)) (s : Dns L S A C Q P X) : Prop :=
  Inv2 m tr s ∧ NoQ s ∧ QHolds s

/-- A write of the row in a live slot that keeps what `Inv2` reads. -/
theorem J.write {m : Nat} {tr : List (LEv S)}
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
  obtain ⟨o, ho, hso, _hr19⟩ := rowAt_slot _ _ hi.slots at_ slot hat hslot; obtain ⟨-, hrowAt⟩ := _hr19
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
theorem J.mut {m : Nat} {tr : List (LEv S)}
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

theorem spend_J {m : Nat} {tr : List (LEv S)}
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
    obtain ⟨i, hi, i1, _hr18⟩ := h'; obtain ⟨-, rfl⟩ := _hr18
    refine h.write at_ slot hat hslot hsL _ ?_ rfl rfl rfl
    exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := (by have := DnsResolverInv.u32_pred hi; simp only; omega) }
  · rw [ok_eq_ok] at h'; subst h'
    exact h.write at_ slot hat hslot hsL _ {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }
      (by rw [DnsEngineTakeReplyServer.set_same _ slot _ (List.getElem?_eq_getElem _)]) rfl rfl

/-- Every query in the new queue was in the old one. -/
def QueriesFrom (s s' : Dns L S A C Q P X) : Prop :=
  ∀ ys, QueueProofs.Holds s'.output ys → ∃ xs, QueueProofs.Holds s.output xs ∧
    ∀ y ∈ ys, isQuery y = true → y ∈ xs

theorem QueriesFrom.noq {s s' : Dns L S A C Q P X} (h : QueriesFrom s s')
    (hn : NoQ s) : NoQ s' := by
  intro ys hys y hy
  obtain ⟨xs, hxs, hin⟩ := h ys hys
  cases hq : isQuery y
  · rfl
  · exact absurd (hn xs hxs y (hin y hy hq)) (by rw [hq]; decide)

/-- `finish`'s queue: the old one without the lookup's queries, then its
result. -/
theorem finish_queue (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure)
    (hQ : QHolds s) :
    Ok (tick.Dns.finish s at_ why) (fun s' => s'.now = s.now ∧ QHolds s' ∧ QueriesFrom s s') := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := hQ
  unfold tick.Dns.finish at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨p, _, i, _hr14⟩ := h'; obtain ⟨_, i1, _, _hr15⟩ := _hr14
    obtain ⟨credits, _, sl, _hr16⟩ := _hr15; obtain ⟨_, i2, _, _hr17⟩ := _hr16
    obtain ⟨q, hq, h'⟩ := _hr17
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

theorem finish_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : J m tr s)
    (hat : at_.val < s.lookups.count.val)
    (hwhy : ∀ p, (live s.lookups)[at_.val]? = some p →
      FailReason s.config tr p.request.handle why s.now.val) :
    Ok (tick.Dns.finish s at_ why) (J m tr) := by
  intro s' h'
  obtain ⟨-, hq, hfrom⟩ := finish_queue s at_ why h.2.2 s' h'
  exact ⟨finish_inv2 s at_ why h.1 hat h.2.2 hwhy s' h', hfrom.noq h.2.1, hq⟩

/-- The queue holds a list whose items all meet `P`. -/
def HoldsP (P : Queued → Prop) (q : fictionet_core.queue.Queue Queued Q) : Prop :=
  ∃ xs, QueueProofs.Holds q xs ∧ ∀ x ∈ xs, P x

theorem holdsP_pop {P : Queued → Prop} {q : fictionet_core.queue.Queue Queued Q}
    (h : HoldsP P q) :
    Ok (fictionet_core.queue.Queue.pop q) fun r => HoldsP P r.2 ∧ ∀ x, r.1 = some x → P x := by
  obtain ⟨xs, hxs, hall⟩ := h
  intro r hr
  obtain ⟨q', hpop, hh⟩ := QueueProofs.pop_spec q xs hxs
  rw [hpop, ok_eq_ok] at hr
  subst hr
  exact ⟨⟨xs.tail, hh, fun x hx => hall x (List.mem_of_mem_tail hx)⟩,
    fun x hx => hall x (List.mem_of_mem_head? hx)⟩

theorem holdsP_push {P : Queued → Prop} {q : fictionet_core.queue.Queue Queued Q}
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

theorem drop_where_loop_P {K : Type} (P : Queued → Prop) (inst : table.Test K Queued)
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
      obtain ⟨o, q1, hpop, _hr12⟩ := h; obtain ⟨q2, h1, left1, _hr13⟩ := _hr12; obtain ⟨-, h⟩ := _hr13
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

theorem drop_where_P {K : Type} (P : Queued → Prop) (inst : table.Test K Queued)
    (q : fictionet_core.queue.Queue Queued Q) (test : K) (hq : HoldsP P q) :
    Ok (table.drop_where inst q test) (HoldsP P) := by
  intro r h
  unfold table.drop_where at h
  ok_simp h
  obtain ⟨left, -, h⟩ := h
  exact drop_where_loop_P P inst test q left r h hq

theorem noq_holdsP {s : Dns L S A C Q P X} (h : NoQ s) (hq : QHolds s) :
    HoldsP (fun x => isQuery x = false) s.output := by
  obtain ⟨xs, hxs⟩ := hq
  exact ⟨xs, hxs, h xs hxs⟩

theorem holdsP_noq {s : Dns L S A C Q P X}
    (h : HoldsP (fun x => isQuery x = false) s.output) : NoQ s ∧ QHolds s := by
  obtain ⟨xs, hxs, hall⟩ := h
  exact ⟨fun ys hys => by rw [QueueProofs.holds_unique _ _ _ hys hxs]; exact hall, xs, hxs⟩

/-- A queued output with no query: a failure with an allowed reason, or no
failure. -/
def FP (tr : List (LEv S)) (s : Dns L S A C Q P X) (x : Queued) : Prop :=
  isQuery x = false ∧ ∀ hh why, x = .Failed hh why → FailReason s.config tr hh why s.now.val

theorem noq_holdsFP {m : Nat} {tr : List (LEv S)} {s : Dns L S A C Q P X}
    (h : J m tr s) : HoldsP (FP tr s) s.output := by
  obtain ⟨xs, hxs⟩ := h.2.2
  exact ⟨xs, hxs, fun x hx => ⟨h.2.1 xs hxs x hx, fun hh why he => by
    subst he; exact h.1.fails xs hxs hh why hx⟩⟩

/-- A state with no query queued, the same live rows and the same clock keeps
`J`. -/
theorem J.noq_frame {m : Nat} {tr : List (LEv S)}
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
theorem clear_queries_J {m : Nat} {tr : List (LEv S)}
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

theorem restart_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : J m tr s)
    (hat : at_.val < s.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot) :
    Ok (retry.Dns.restart s slot) (fun s' => J m tr s' ∧ s'.lookups.order = s.lookups.order ∧
      s'.lookups.count = s.lookups.count ∧ s'.now = s.now) := by
  intro s' h'
  unfold retry.Dns.restart at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, _hr11⟩ := h'; obtain ⟨back, hmut, rfl⟩ := _hr11
  obtain ⟨h1, hl1, hn1⟩ := clear_queries_J s slot h s1 hs1
  rw [← hl1] at hat hslot
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine ⟨?_, by simp only; rw [hl1], by simp only; rw [hl1], hn1⟩
  refine h1.write at_ slot hat hslot hsL _ ?_ rfl rfl rfl
    (hg := fun g => RowGood.keep (Keep.of (h7 := fun a ha => by simp [attList] at ha)) g)
  exact {
    request := rfl,
    current := rfl,
    server_next := rfl,
    udp_sends := rfl,
    remaining_le := Nat.le_refl _ }

/-- `Slots::slot` reads only the order. -/
theorem slot_congr {T : Type} {N : Usize} (inst : core.marker.Copy T) (sl sl' : slots.Slots T N)
    (h : sl'.order = sl.order) (at_ : Usize) :
    slots.Slots.slot inst sl' at_ = slots.Slots.slot inst sl at_ := by
  unfold slots.Slots.slot; rw [h]

/-- The facts a live position keeps through row writes. -/
def LivePos (s : Dns L S A C Q P X) (at_ slot : Usize) : Prop :=
  at_.val < s.lookups.count.val ∧
    slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot

theorem LivePos.congr {s s' : Dns L S A C Q P X} {at_ slot : Usize}
    (h : LivePos s at_ slot) (ho : s'.lookups.order = s.lookups.order)
    (hc : s'.lookups.count = s.lookups.count) : LivePos s' at_ slot :=
  ⟨by rw [hc]; exact h.1, by rw [slot_congr _ _ _ ho]; exact h.2⟩

theorem spend_J' {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : J m tr s) (hp : LivePos s at_ slot) :
    Ok (retry.Dns.spend s slot) (fun s' => J m tr s' ∧ s'.lookups.order = s.lookups.order ∧
      s'.lookups.count = s.lookups.count) := by
  intro s' h'
  refine ⟨spend_J s at_ slot h hp.1 hp.2 s' h', ?_⟩
  unfold retry.Dns.spend at h'
  ok_simp h'
  obtain ⟨row, back, hmut, h'⟩ := h'
  split at h'
  · ok_simp h'; obtain ⟨i, _, i1, _hr10⟩ := h'; obtain ⟨-, rfl⟩ := _hr10; exact ⟨rfl, rfl⟩
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨rfl, rfl⟩

/-- `finish` of a live position: one lookup fewer. -/
theorem finish_count (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure)
    (hat : at_.val < s.lookups.count.val) (hsl : SlotsOk s.lookups) :
    Ok (tick.Dns.finish s at_ why) (fun s' => s'.lookups.count.val + 1 = s.lookups.count.val) := by
  intro s' h'
  unfold tick.Dns.finish at h'
  ok_simp h'
  obtain ⟨slot, hslot, h'⟩ := h'
  obtain ⟨o, _, _, _hr9⟩ := rowAt_slot _ _ hsl at_ slot hat hslot; obtain ⟨hsL, -⟩ := _hr9
  split at h'
  · ok_simp h'
    obtain ⟨p, _, i, _hr5⟩ := h'; obtain ⟨_, i1, _, _hr6⟩ := _hr5; obtain ⟨credits, _, sl, _hr7⟩ := _hr6
    obtain ⟨hrem, i2, _, _hr8⟩ := _hr7; obtain ⟨q, -, h'⟩ := _hr8
    obtain ⟨-, hc, -⟩ := remove_at_order _ _ _ at_ hat hsl.1 hrem
    unfold Dns.enqueue at h'
    ok_simp h'
    obtain ⟨res, q2, -, rfl⟩ := h'
    exact hc
  · exfalso; scalar_tac

/-- The live row at list position `at_` has request `r`. -/
def ReqAt (s : Dns L S A C Q P X) (at_ : Usize) (r : Lookup S) : Prop :=
  ∃ p, (live s.lookups)[at_.val]? = some p ∧ p.request = r

/-- A row write at a live position keeps that position's request. -/
theorem write_req {s s' : Dns L S A C Q P X} (hsl : SlotsOk s.lookups)
    (at_ slot : Usize) (hp : LivePos s at_ slot) (hsL : slot.val < L.val) (p' : Pending S A)
    (hsame : SameRow (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) p')
    (hl : s'.lookups = { s.lookups with rows := Aeneas.Std.Array.set s.lookups.rows slot p' })
    (r : Lookup S) (hr : ReqAt s at_ r) : ReqAt s' at_ r := by
  obtain ⟨o, ho, hso, _hr4⟩ := rowAt_slot _ _ hsl at_ slot hp.1 hp.2; obtain ⟨-, hrowAt⟩ := _hr4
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

theorem spend_req (s : Dns L S A C Q P X) (at_ slot : Usize)
    (hsl : SlotsOk s.lookups) (hp : LivePos s at_ slot) (r : Lookup S) (hr : ReqAt s at_ r) :
    Ok (retry.Dns.spend s slot) (fun s' => ReqAt s' at_ r ∧ s'.now = s.now) := by
  intro s' h'
  unfold retry.Dns.spend at h'
  ok_simp h'
  obtain ⟨row, back, hmut, h'⟩ := h'
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  split at h'
  · ok_simp h'
    obtain ⟨i, hi, i1, _hr3⟩ := h'; obtain ⟨-, rfl⟩ := _hr3
    refine ⟨write_req hsl at_ slot hp hsL _ ?_ rfl r hr, rfl⟩
    exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := (by have := DnsResolverInv.u32_pred hi; simp only; omega) }
  · rw [ok_eq_ok] at h'; subst h'
    exact ⟨write_req hsl at_ slot hp hsL _ {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ } rfl r hr, rfl⟩

theorem restart_req (s : Dns L S A C Q P X) (at_ slot : Usize)
    (hsl : SlotsOk s.lookups) (hp : LivePos s at_ slot) (r : Lookup S) (hr : ReqAt s at_ r) :
    Ok (retry.Dns.restart s slot) (fun s' => ReqAt s' at_ r) := by
  intro s' h'
  unfold retry.Dns.restart at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, _hr2⟩ := h'; obtain ⟨back, hmut, rfl⟩ := _hr2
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
  exact {
    request := rfl,
    current := rfl,
    server_next := rfl,
    udp_sends := rfl,
    remaining_le := Nat.le_refl _ }

/-- The live row at a live position. -/
theorem livePos_row {s : Dns L S A C Q P X} (hsl : SlotsOk s.lookups)
    {at_ slot : Usize} (hp : LivePos s at_ slot) :
    ∃ hsL : slot.val < L.val, (live s.lookups)[at_.val]? =
      some (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
  obtain ⟨o, _, _, _hr1⟩ := rowAt_slot _ _ hsl at_ slot hp.1 hp.2; obtain ⟨hsL, hrowAt⟩ := _hr1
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


end DnsResolverLog
