import DnsEngine.Step.Resolver.RoomTick
import DnsEngine.Lemmas.Resolver.ReleaseUnsent
import DnsEngine.Lemmas.Resolver.Cancel
import DnsEngine.Effect.Dns.LookupRoom
import DnsEngine.Effect.Dns.Begin
import DnsEngine.Effect.Dns.Admit
import DnsEngine.Effect.Dns.Lookup
import DnsEngine.Effect.Dns.RemoveOpening
import DnsEngine.Effect.Dns.Established
import DnsEngine.Effect.Dns.Entropy
import DnsEngine.Effect.Dns.Step
import DnsEngine.Effect.Dns.LoseConnection
import DnsEngine.Effect.Dns.AbortConnection
import DnsEngine.Effect.Dns.ReduceUdp
import DnsEngine.Effect.Dns.ReduceRow
import DnsEngine.Effect.Dns.Cancel
import DnsEngine.Effect.Lookup.Begin
import DnsEngine.Effect.Lookup.LoseAll
import DnsEngine.Effect.Lookup.Unsend
import DnsEngine.Effect.Lookup.RemoveHandle
import DnsEngine.Effect.Slots.Free
import DnsEngine.Effect.Slots.TakeFree

/-! # Every input keeps the room

A lookup begins only when `Dns::lookup_room` found a place for its result and
one more output, and pays for all its work and its result. A cancelled lookup
gets back what it still holds. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

namespace DnsResolverRoom

open DnsResolverInv DnsResolverLog DnsEngineCancel DnsResolverRecord

variable {L S A C Q P X : Usize} {m : Nat} {s s' : Dns L S A C Q P X}

/-! ## A new lookup -/

/-- `lookup_room` leaves a place for the new lookup's result and one more. -/
theorem Room.two (h : Room m 0 s) (r : DnsEffect.Dns.LookupRoomFor s) : Room m 2 s := by
  obtain ⟨xs, hxs, -⟩ := h.queue
  have hq := r.queue
  have hlen := hxs.1
  exact { h with queue := ⟨xs, hxs, by omega⟩ }

theorem Room.fewer {j k : Nat} (h : Room m k s) (hj : j ≤ k) : Room m j s := by
  obtain ⟨xs, hxs, hle⟩ := h.queue
  exact { h with queue := ⟨xs, hxs, by omega⟩ }

/-- `begin`: the lookup joins the list with its credits and takes the place
of its result. -/
theorem begin_room {req : Lookup S} (h : Room m 1 s) (hm : s.lookups.count.val < m)
    (run : Dns.begin s req = ok s') : Room m 0 s' := by
  match (DnsEffect.Lib.dns_begin_effect s s' req).mp run with
  | .full .. => exact h.fewer (by omega)
  | .begun (slot := slot) (row := row) (row' := row') (sl := sl) (free := free)
      (inside := inside) (start := start) (take := take) (twice := twice) (plus := plus)
      (charge := charge) .. =>
    have hL : s.lookups.count.val < L.val := by
      by_contra hn
      rw [DnsEffect.Slots.free_eq, ok.injEq] at free
      unfold DnsEffect.Slots.freeSlot at free
      simp only [hn, ↓reduceIte] at free
      subst free
      exact Nat.lt_irrefl _ (show L.val < L.val from inside)
    have hol : s.lookups.count.val < s.lookups.order.val.length := by
      rw [s.lookups.order.property]; exact hL
    have hslot : slot.val = (s.lookups.order.val[s.lookups.count.val]'hol).val := by
      rw [DnsEffect.Slots.free_eq, ok.injEq] at free
      rw [← free, DnsEffect.Slots.freeSlot_val _ hL, List.getD_eq_getElem _ _ hol]
    have hwrite := set_live s.lookups h.slots slot row' s.lookups.count.val _
      (List.getElem?_eq_getElem hol) hslot
    simp only [lt_irrefl, ↓reduceIte] at hwrite
    have hnew : rowAt (withRow s slot row').lookups s.lookups.count.val = some row' := by
      unfold rowAt
      simp only [withRow, List.getElem?_eq_getElem hol, Std.Array.set_val_eq]
      rw [← hslot, List.getElem?_set_self (by rw [s.lookups.rows.property]; exact inside)]
    have taken := take_free_live _ (withRow s slot row').lookups sl (h.slots.frame rfl rfl) hL take
    have hlive : live sl = live s.lookups ++ [row'] := by
      have := taken.live_eq
      rw [show (withRow s slot row').lookups.count = s.lookups.count from rfl, hnew] at this
      exact this.trans (congrArg (· ++ [row']) hwrite)
    have hcount : sl.count.val = s.lookups.count.val + 1 := taken.count_succ
    have hheld : held row' = 2 * s.config.work_limit.val + 1 := by
      rw [DnsEffect.Lookup.begin_eq, ok.injEq] at start
      rw [← start]
      rfl
    have hcharge := DnsEffect.Lib.dns_begin_charge_val twice plus charge
    obtain ⟨xs, hxs, hle⟩ := h.queue
    refine {
      slots := taken.slots_ok
      listed := by simp only; omega
      queue := ⟨xs, hxs, by simp only; omega⟩
      credits := ?_ }
    have hc := h.credits
    unfold reserved at hc ⊢
    simp only [hlive, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hheld]
    omega

theorem lookup_room {req : Lookup S} {o : Option Output} (h : Room m 0 s)
    (hm : s.config.max_lookups.val = m) (run : Dns.lookup s req = ok (o, s')) : Room m 0 s' := by
  match (DnsEffect.Dns.lookup_effect s s' req o).mp run with
  | .inUse .. => exact h
  | .busy .. => exact h
  | .admitted (room := room) (admit := admit) .. =>
    have r := (DnsEffect.Dns.lookup_room_answer room).mp rfl
    have h1 := (h.two r).fewer (j := 1) (by omega)
    match (DnsEffect.Lib.dns_admit_effect s s' req).mp admit with
    | .invalid (fail := fail) .. => exact h1.enqueue fail
    | .late (fail := fail) .. => exact h1.enqueue fail
    | .begun (start := start) .. => exact begin_room h1 (by have := r.listed; omega) start

/-! ## Connections -/

theorem remove_opening_room {loc remote : Endpoint} (h : Room m 0 s)
    (run : Dns.remove_opening s loc remote = ok s') : Room m 0 s' := by
  cases (DnsEffect.Lib.dns_remove_opening_effect s s' loc remote).mp run with
  | run => exact h.same

theorem established_room {c : Connection} (h : Room m 0 s) (run : Dns.established s c = ok s') :
    Room m 0 s' := by
  cases (DnsEffect.Lib.dns_established_effect s s' c).mp run with
  | added _ _ _ _ settle => exact remove_opening_room h.same settle
  | kept _ _ settle => exact remove_opening_room h settle

/-- A send taken back leaves the work the lookup had left. -/
theorem unsends_left {key : U64} {remote : Endpoint} : ∀ {xs : List Queued}
    {sl sl' : slots.Slots (Pending S A) L},
    Unsends (C := C) (Q := Q) (P := P) (X := X) key remote sl xs sl' → SameLeft sl sl'
  | [], sl, sl', h => by
    unfold Unsends at h
    subst h
    exact .refl _
  | x :: xs, sl, sl', h => by
    obtain ⟨sl1, h1, h2⟩ := h
    refine .trans ?_ (unsends_left h2)
    cases h1 with
    | skip _ same => subst same; exact .refl _
    | unsend t t' _ e run e' =>
      subst e e'
      cases (DnsEffect.Lib.dns_unsend_effect t t' _ remote).mp run with
      | missing => exact .refl _
      | outside => exact .refl _
      | unsent _ _ _ _ read _ unsend =>
        refine .set read ?_
        cases (DnsEffect.Lookup.unsend_effect _ _ _).mp unsend <;> rfl

theorem release_unsent_room {k : Nat} {key : U64} (h : Room m k s)
    (run : Dns.release_unsent s key = ok s') : Room m k s' := by
  obtain ⟨xs, hxs, -⟩ := h.queue
  cases release_unsent_spec s key xs hxs s' run with
  | unknown _ same => subst same; exact h
  | released r =>
    obtain rfl := r.state
    refine (h.rows (s' := { s with lookups := _ }) (unsends_left r.unsends)).shorter fun ys hys => ?_
    exact ⟨xs, r.holds, by rw [QueueProofs.holds_unique _ _ _ hys hxs]⟩

/-- Losing a connection leaves the work of every lookup. -/
theorem lose_from_left {key now : U64} {sl : slots.Slots (Pending S A) L} {at_ : Usize}
    {rows : Array (Pending S A) L} (run : DnsEffect.Lookup.LoseFrom key now sl at_ rows) :
    SameLeft sl { sl with rows := rows } := by
  induction run with
  | done => exact .refl _
  | past _ _ _ _ ih => exact ih
  | stale _ _ _ _ _ _ ih => exact ih
  | lose _ _ _ _ row lost _ _ ih =>
    refine .trans (.set row ?_) ih
    cases (DnsEffect.Lookup.lose_effect _ _ key now).mp lost <;> rfl

theorem lose_connection_room {k : Nat} {key : U64} (h : Room m k s)
    (run : Dns.lose_connection s key = ok s') : Room m k s' := by
  cases (DnsEffect.Lib.dns_lose_connection_effect s s' key).mp run with
  | @run s1 _ _ _ _ release _ drop lose =>
    obtain ⟨rows, walk, rfl⟩ := (DnsEffect.Lookup.lose_all_effect _ _ _ _).mp lose
    have h1 := (release_unsent_room h release).rows
      (s' := { s1 with lookups := { s1.lookups with rows := rows } }) (lose_from_left walk)
    exact h1.shorter (drop_where_shorter _ drop)

theorem abort_connection_room {key : U64} (h : Room m 0 s)
    (run : Dns.abort_connection s key = ok s') : Room m 0 s' := by
  cases (DnsEffect.Lib.dns_abort_connection_effect s s' key).mp run with
  | closed _ room lose close => exact (lose_connection_room (h.one room) lose).enqueue close
  | kept => exact h

/-! ## The caller's other inputs -/

theorem reduce_udp_room {handle : U64} {size : U16} (h : Room m 0 s)
    (run : Dns.reduce_udp s handle size = ok s') : Room m 0 s' := by
  cases (DnsEffect.Lib.dns_reduce_udp_effect s s' handle size).mp run with
  | missing => exact h
  | outside => exact h
  | refused => exact h
  | @reduced _ slot _ _ _ live locate _ _ _ reduce =>
    cases (DnsEffect.Lib.dns_reduce_row_effect s s' slot size).mp reduce with
    | run read spend => exact spend_room (h.row read) ⟨live, locate⟩ spend

/-- What `remove_handle` leaves: slots as they were, no more lookups, and the
credits of the ones it removed. -/
structure Removed (sl sl' : slots.Slots (Pending S A) L) (before after : Nat) : Prop where
  slots : SlotsOk sl'
  count : sl'.count.val ≤ sl.count.val
  credits : reserved sl' + after = reserved sl + before

theorem remove_handle_from_credits {handle : U64} {sl sl' : slots.Slots (Pending S A) L}
    {credits credits' : U64} {at_ : Usize}
    (run : DnsEffect.Lookup.RemoveHandleFrom handle sl credits at_ credits' sl') :
    SlotsOk sl → Removed sl sl' credits.val credits'.val := by
  induction run with
  | done => exact fun h => ⟨h, Nat.le_refl _, rfl⟩
  | @step sl sl1 _ credits c1 _ at_ _ slot hat find gain remove _ _ ih =>
    intro h
    have hsa := rowAt_slot _ _ h at_ slot hat find
    obtain ⟨hok, hlive⟩ := remove_at_live _ _ _ h at_ hat remove
    have hcount := ((DnsEffect.Slots.remove_at_effect _ _ _ _).mp remove).count_val hat h.count_le
    have r := ih hok
    refine ⟨r.slots, by have := r.count; omega, ?_⟩
    have hc := r.credits
    cases gain with
    | outside out => have := hsa.lt; omega
    | @row q w w1 _ inside read twice one add =>
      obtain ⟨_, rfl⟩ := rows_index _ _ _ read
      have hrow : (live sl)[at_.val]? = some (sl.rows.val[slot.val]'(by
          rw [sl.rows.property]; exact inside)) := by
        rw [live_getElem? _ h, ite_eq_left_of_eq_true _ _ (eq_true hat), hsa.row,
          List.getElem?_eq_getElem]
      have hsum := sum_eraseIdx held _ at_.val _ hrow
      have h1 := UScalar.mul_equiv 2#u64 (UScalar.cast .U64 (sl.rows.val[slot.val]'(by
          rw [sl.rows.property]; exact inside)).remaining)
      have h2 := UScalar.add_equiv w 1#u64
      have h3 := UScalar.add_equiv credits w1
      rw [show UScalar.mul _ _ = ok w from twice] at h1
      rw [one] at h2; rw [add] at h3
      simp only [Result.match.ok] at h1 h2 h3
      have hheld : held (sl.rows.val[slot.val]'(by rw [sl.rows.property]; exact inside)) + credits.val
          = c1.val := by unfold held; scalar_tac
      unfold reserved at hc ⊢
      rw [hlive] at hc
      omega

theorem cancel_room {handle : U64} (h : Room m 0 s) (run : Dns.cancel s handle = ok s') :
    Room m 0 s' := by
  -- The lookups of the handle leave with their credits, and queued outputs with them.
  have leave : ∀ {credits : U64} {sl : slots.Slots (Pending S A) L} {t : Dns L S A C Q P X},
      lookup.remove_handle s.lookups handle = ok (credits, sl) → t.lookups = sl →
      t.client_credits.val + credits.val = s.client_credits.val →
      (∀ xs, QueueProofs.Holds s.output xs →
        ∃ ys, QueueProofs.Holds t.output ys ∧ ys.length ≤ xs.length) → Room m 0 t := by
    intro credits sl t remove hl hc hq
    obtain ⟨_, -, walk⟩ := (DnsEffect.Lookup.remove_handle_effect _ _ _ _).mp remove
    have r := remove_handle_from_credits walk h.slots
    subst hl
    obtain ⟨xs, hxs, hle⟩ := h.queue
    obtain ⟨ys, hys, hlen⟩ := hq xs hxs
    have hcount := r.count
    have hlisted := h.listed
    have hcredits := h.credits
    have hr := r.credits
    have hzero : (0#u64).val = 0 := rfl
    exact {
      slots := r.slots, listed := by omega, queue := ⟨ys, hys, by omega⟩, credits := by omega }
  match (DnsEffect.Lib.dns_cancel_effect s s' handle).mp run with
  | .refunded (credits := credits) (remove := remove) (refund := refund) (drop := drop) .. =>
    refine leave remove rfl ?_ (drop_where_shorter _ drop)
    have hsub := UScalar.sub_equiv s.client_credits credits
    rw [refund] at hsub
    simp only [Result.match.ok] at hsub
    simp only
    omega
  | .owned (remove := remove) (none := empty) (drop := drop) .. =>
    exact leave remove rfl (by simp only; scalar_tac) (drop_where_shorter _ drop)

/-- `Dns::step` keeps the room. -/
theorem step_room {input : Input S} {o : Option Output} (h : Room m 0 s)
    (hm : s.config.max_lookups.val = m) (run : Dns.step s input = ok (o, s')) : Room m 0 s' := by
  have popped : ∀ {o : Option Queued} {q : fictionet_core.queue.Queue Queued Q},
      fictionet_core.queue.Queue.pop s.output = ok (o, q) → Room m 0 { s with output := q } := by
    intro o q pop
    refine h.shorter fun xs hxs => ?_
    obtain ⟨q', hpop, hh⟩ := QueueProofs.pop_spec _ xs hxs
    rw [pop, ok_eq_ok, Prod.mk.injEq] at hpop
    obtain ⟨-, rfl⟩ := hpop
    exact ⟨_, hh, by simp⟩
  cases (DnsEffect.Lib.dns_step_effect s input o s').mp run with
  | lookup look => exact lookup_room h hm look
  | partialRead => exact h
  | established opened => exact established_room h opened
  | closed lose => exact lose_connection_room h lose
  | connectFailed settle => exact remove_opening_room h settle
  | abortConnection abort => exact abort_connection_room h abort
  | serverIdlePolicy => exact h.same
  | entropy draw =>
    cases (DnsEffect.Lib.dns_entropy_effect s s' _).mp draw with
    | drawn => exact h.same
    | held => exact h
  | drainEmpty pop => exact popped pop
  | drained pop _ => exact popped pop
  | tick _ _ advance => exact tick_room h advance
  | tickLate => exact h
  | reduceUdp reduce => exact reduce_udp_room h reduce
  | cancel drop => exact cancel_room h drop

end DnsResolverRoom
