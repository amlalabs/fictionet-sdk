import DnsEngine.Lemmas.Resolver.LogInv.Send
import DnsEngine.Lemmas.Resolver.ReplyLookup
import DnsEngine.Effect.Retry.Spend
import DnsEngine.Effect.Retry.Restart
import DnsEngine.Effect.Tick.Finish
import DnsEngine.Effect.Tick.ClearQueries
import DnsEngine.Effect.Table.DropWhere
import DnsEngine.Effect.Dns.Enqueue
import DnsEngine.Effect.Slots.Slot
import DnsEngine.Effect.Slots.RemoveAt
import DnsEngine.Effect.Queue.Push

/-! # `Inv2` through the reply step

`take_reply_inv2`: with nothing queued (the driver took every output before
handing the reply in) and the reply in the lookup's record, `take_reply`
keeps `Inv2` and leaves no query queued: the reply step queues no query, and
the one row it writes keeps what `Inv2` reads, but for `replied`, which ends
the replying server's wait after a reply from it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel


variable {L S A C Q P X : Usize}

/-- The queue holds some list. -/
def QHolds (s : Dns L S A C Q P X) : Prop :=
  ∃ xs, QueueProofs.Holds s.output xs

/-- What the reply step keeps: `Inv2`, nothing queued but outputs that are not
queries, and a queue that holds a list. -/
structure J (m : Nat) (tr : List (LEv S)) (s : Dns L S A C Q P X) : Prop where
  inv : Inv2 m tr s
  noq : NoQ s
  holds : QHolds s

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
  have hsa := rowAt_slot _ _ hi.slots at_ slot hat hslot; obtain ⟨o, ho, hso⟩ := hsa.order; have hrowAt := hsa.row
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hi.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
      List.getElem?_eq_getElem]
  refine ⟨Inv2.setRow hi (by rw [hl]; exact hi.slots.frame rfl rfl) at_.val p' (fun p hp => ?_) ?_ hnow hq hcfg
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
  match (DnsEffect.Retry.spend_effect s s' slot).mp h' with
  | .spent (read := read) (take := take) .. =>
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ read
    refine h.write at_ slot hat hslot hsL _ ?_ rfl rfl rfl
    exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := (by have := DnsResolverInv.u32_pred take; simp only; omega) }
  | .idle .. => exact h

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
  match (DnsEffect.Tick.finish_effect s s' at_ why).mp h' with
  | .outside .. =>
    exact ⟨rfl, ⟨xs, hxs⟩, fun ys hys => ⟨xs, hxs, fun y hy _ => by
      rw [QueueProofs.holds_unique _ _ _ hys hxs] at hy; exact hy⟩⟩
  | .failed (slot := slot) (row := p) (credits := credits) (cred := cred) (lookups := lookups) (q := q) (s' := s1) (find := find) (inside := inside) (read := read) (cost := cost) (remove := remove) (release := release) (drop := drop) (enqueue := enqueue) .. =>
    have hh' : QueueProofs.Holds q (xs.filter fun x => !queryOf x p.request.handle) :=
      DnsEffect.Table.DropWalk.holds ((DnsEffect.Table.drop_where_effect _ _ _ _).mp drop) hxs
        (fun x _ => DnsEngineCancel.queryOf_test p.request.handle x)
    obtain ⟨res, q2, hpush, rfl⟩ := (DnsEffect.Dns.enqueue_effect _ _ _).mp enqueue
    try dsimp only at hpush
    obtain ⟨po⟩ := DnsEffect.Queue.push_named q _ hh'
      (Queued.Failed p.request.handle why)
    match po with
    | { r := b, q' := q3, run := hpush', pushed := hcase } =>
    rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
    obtain ⟨-, rfl⟩ := hpush'
    cases hcase with
    | stored _ _ h3 =>
      refine ⟨rfl, ⟨_, h3⟩, fun ys hys => ⟨xs, hxs, fun y hy hq => ?_⟩⟩
      rw [QueueProofs.holds_unique _ _ _ hys h3] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (List.mem_filter.mp hy).1
      · simp at hy; subst hy; cases hq
    | full _ _ h3 =>
      subst h3
      refine ⟨rfl, ⟨_, hh'⟩, fun ys hys => ⟨xs, hxs, fun y hy _ => ?_⟩⟩
      rw [QueueProofs.holds_unique _ _ _ hys hh'] at hy
      exact (List.mem_filter.mp hy).1

theorem finish_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : J m tr s)
    (hat : at_.val < s.lookups.count.val)
    (hwhy : ∀ p, (live s.lookups)[at_.val]? = some p →
      FailReason s.config tr p.request.handle why s.now.val) :
    Ok (tick.Dns.finish s at_ why) (J m tr) := by
  intro s' h'
  obtain ⟨-, hq, hfrom⟩ := finish_queue s at_ why h.holds s' h'
  exact ⟨finish_inv2 s at_ why h.inv hat h.holds hwhy s' h', hfrom.noq h.noq, hq⟩

/-- The queue holds a list whose items all meet `P`. -/
def HoldsP (P : Queued → Prop) (q : fictionet_core.queue.Queue Queued Q) : Prop :=
  ∃ xs, QueueProofs.Holds q xs ∧ ∀ x ∈ xs, P x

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
  obtain ⟨xs, hxs⟩ := h.holds
  exact ⟨xs, hxs, fun x hx => ⟨h.noq xs hxs x hx, fun hh why he => by
    subst he; exact h.inv.fails xs hxs hh why hx⟩⟩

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
  refine ⟨Inv2.frame h.inv (by rw [hl]; exact h.inv.slots.frame rfl rfl) (by rw [hl]) hnow (fun ys hys => ?_) hcfg
      hconn, hn', hq'⟩
  obtain ⟨xs, hxs⟩ := h.holds
  obtain ⟨ys0, hys0, hall⟩ := hq
  have hyy := QueueProofs.holds_unique _ _ _ hys hys0
  subst hyy
  refine ⟨xs, hxs, ?_, fun hh why hm => Or.inr ?_⟩
  · rw [List.filter_eq_nil_iff.mpr (fun y hy => by simp [hn' ys hys y hy]),
      List.filter_eq_nil_iff.mpr (fun y hy => by simp [h.noq xs hxs y hy])]
  · rw [hcfg, hnow]; exact (hall _ hm).2 hh why rfl

/-- `clear_queries` with no query queued. -/
theorem clear_queries_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : J m tr s) :
    Ok (tick.Dns.clear_queries s slot) (fun s' => J m tr s' ∧ s'.lookups = s.lookups ∧
      s'.now = s.now) := by
  intro s' h'
  match (DnsEffect.Tick.clear_queries_effect s s' slot).mp h' with
  | .none .. => exact ⟨h, rfl, rfl⟩
  | .dropped (drop := drop) .. =>
    obtain ⟨xs, hxs, hall⟩ := noq_holdsFP h
    obtain ⟨ys, hys, hsub⟩ := DnsEffect.Table.drop_where_sub _ _ _ xs hxs _ drop
    exact ⟨h.noq_frame rfl rfl ⟨ys, hys, fun y hy => hall y (hsub y hy)⟩, rfl, rfl⟩

/-- What `restart` keeps: `J`, the table's order and count, and the clock. -/
structure RestartKeeps (m : Nat) (tr : List (LEv S)) (s s' : Dns L S A C Q P X) : Prop where
  inv : J m tr s'
  order : s'.lookups.order = s.lookups.order
  count : s'.lookups.count = s.lookups.count
  now : s'.now = s.now

theorem restart_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : J m tr s)
    (hat : at_.val < s.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot) :
    Ok (retry.Dns.restart s slot) (RestartKeeps m tr s) := by
  intro s' h'
  match (DnsEffect.Retry.restart_effect s s' slot).mp h' with
  | .run (s1 := s1) (row := row) (clear := clear) (read := read) .. =>
    obtain ⟨h1, hl1, hn1⟩ := clear_queries_J s slot h s1 clear
    rw [← hl1] at hat hslot
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ read
    refine {
      inv := ?_
      order := by rw [DnsResolverRecord.withRow_order, hl1]
      count := by rw [DnsResolverRecord.withRow_count, hl1]
      now := hn1 }
    refine h1.write at_ slot hat hslot hsL _ ?_ rfl rfl rfl
      (hg := fun g => RowGood.keep (Keep.of (h7 := fun a ha => by
        simp [attList, DnsEffect.Retry.restarted] at ha)) g)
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
  rw [DnsEffect.Slots.slot_eq, DnsEffect.Slots.slot_eq]
  unfold DnsEffect.Slots.slotAt
  rw [h]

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
  match (DnsEffect.Retry.spend_effect s s' slot).mp h' with
  | .spent .. => exact ⟨rfl, rfl⟩
  | .idle .. => exact ⟨rfl, rfl⟩

/-- `finish` of a live position: one lookup fewer. -/
theorem finish_count (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure)
    (hat : at_.val < s.lookups.count.val) (hsl : SlotsOk s.lookups) :
    Ok (tick.Dns.finish s at_ why) (fun s' => s'.lookups.count.val + 1 = s.lookups.count.val) := by
  intro s' h'
  match (DnsEffect.Tick.finish_effect s s' at_ why).mp h' with
  | .outside (find := find) (out := out) .. =>
    exfalso
    have hsa := rowAt_slot _ _ hsl at_ _ hat find; obtain ⟨o, _, _⟩ := hsa.order; have hsL := hsa.lt
    exact out (by scalar_tac)
  | .failed (lookups := lookups) (remove := remove) (enqueue := enqueue) .. =>
    have hc : lookups.count.val + 1 = s.lookups.count.val := by
      have := ((DnsEffect.Slots.remove_at_effect _ _ _ _).mp remove).count_val hat hsl.count_le
      omega
    obtain ⟨res, q2, -, rfl⟩ := (DnsEffect.Dns.enqueue_effect _ _ _).mp enqueue
    exact hc

/-- The live row at list position `at_` has request `r`. -/
def ReqAt (s : Dns L S A C Q P X) (at_ : Usize) (r : Lookup S) : Prop :=
  ∃ p, (live s.lookups)[at_.val]? = some p ∧ p.request = r

/-- A row write at a live position keeps that position's request. -/
theorem write_req {s s' : Dns L S A C Q P X} (hsl : SlotsOk s.lookups)
    (at_ slot : Usize) (hp : LivePos s at_ slot) (hsL : slot.val < L.val) (p' : Pending S A)
    (hsame : SameRow (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) p')
    (hl : s'.lookups = { s.lookups with rows := Aeneas.Std.Array.set s.lookups.rows slot p' })
    (r : Lookup S) (hr : ReqAt s at_ r) : ReqAt s' at_ r := by
  have hsa := rowAt_slot _ _ hsl at_ slot hp.1 hp.2; obtain ⟨o, ho, hso⟩ := hsa.order; have hrowAt := hsa.row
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
  match (DnsEffect.Retry.spend_effect s s' slot).mp h' with
  | .spent (read := read) (take := take) .. =>
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ read
    refine ⟨write_req hsl at_ slot hp hsL _ ?_ rfl r hr, rfl⟩
    exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := (by have := DnsResolverInv.u32_pred take; simp only; omega) }
  | .idle .. => exact ⟨hr, rfl⟩

theorem restart_req (s : Dns L S A C Q P X) (at_ slot : Usize)
    (hsl : SlotsOk s.lookups) (hp : LivePos s at_ slot) (r : Lookup S) (hr : ReqAt s at_ r) :
    Ok (retry.Dns.restart s slot) (fun s' => ReqAt s' at_ r) := by
  intro s' h'
  match (DnsEffect.Retry.restart_effect s s' slot).mp h' with
  | .run (s1 := s1) (row := row) (clear := clear) (read := read) .. =>
    have hl1 : s1.lookups = s.lookups := (DnsEffect.Tick.ClearQueriesRun.same
      ((DnsEffect.Tick.clear_queries_effect s s1 slot).mp clear)) .lookups (by decide)
    have hr1 : ReqAt s1 at_ r := by unfold ReqAt; rw [hl1]; exact hr
    have hp1 : LivePos s1 at_ slot := hp.congr (by rw [hl1]) (by rw [hl1])
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ read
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
  have hsa := rowAt_slot _ _ hsl at_ slot hp.1 hp.2; obtain ⟨o, _, _⟩ := hsa.order; have hsL := hsa.lt; have hrowAt := hsa.row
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
