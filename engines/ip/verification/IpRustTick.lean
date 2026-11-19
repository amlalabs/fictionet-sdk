import IpRustView
import IpRustStarts
import IpRustIds
import IpRustRoutes
import IpRustProbe
import IpRustCharge
import IpRustFail
import IpSendOptions4

/-! # The leaves of `tick`

The translated `tick` (`src/engine.rs`) against `IpSpec.Machine.tick` and
`Machine.expire` (`Transition.tick`, `tickFull`), one part at a time:

- `refill_spec`: the error buckets refill as the spec's
  `min (errorBurst * 1000) (credit + elapsed * errorRate)`, with no u64
  overflow on the way.
- `fifo_pop_spec`: popping a ring that holds `x :: xs` gives `x` and a ring
  that holds `xs` (`fifo_get_empty`: entry 0 of an empty ring is none).
- `expire_recent_loop_spec`: with the ring holding `xs` in expiry order
  (`Rel.recent`), the loop leaves exactly the Identifications live at `now`
  (`Machine.tick`'s `keepLive`, `tick_eq`'s filter) and releases exactly
  their spec charges (`recentCharges`, `recent_storage_spec`,
  `release_storage_spec`); nothing else changes.
- `expire_sent_loop_spec`: the same for the sent packets (`sentCharges`,
  `sent_storage_spec`). Both loops take their list side from one pair of
  facts about a history in expiry order (`expiry_live`, `expiry_due`).
- `age_due_from_spec`: the aging test of one Path MTU entry is
  `IpSpec.pmtuAgeDue` from the old clock to `now` (`max3_spec`).
- `aging_due_spec`, `announce_aging_loop_spec`: the count and charge of
  the due aging notices, and the notices queued in row order, are those of
  `agingDue` (`Machine.tick`'s `s.pathMtu.filter (pmtuAgeDue ..)`), each
  charged as `Machine.storage` counts its entry (`pathCharges`).
- `slot_due_spec`, `slot_first_small`: the due test of a reassembly is the
  spec's `due`; under `Rel` (`freshSlots`, `clock`) its u64 add cannot overflow.
- `IpSpec.tick_now`, `IpSpec.tick_discards`: after a tick to the time the
  caller offers, no reassembly due by then is held (RFC 1122 3.3.2, RFC 8200
  4.5), on either side of `tick`/`tickFull`.

Next, for `tick_refines`: the slot expiry
(`due_reports`, `expire_slots`) over `error_action`, and `tick_least`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

variable {B : Type}

/-! ## The error buckets -/

/-- The engine's refill of an error bucket holding `credit` after `elapsed`
milliseconds is the spec's (`Machine.tick`: `min (errorBurst * 1000)
(credit + elapsed * errorRate)`), for a positive rate (`Config.Valid`).
No step overflows: the product is formed only once it is at most the gap
to a full bucket. -/
theorem refill_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (credit elapsed : U64) (rate : 0 < s.config.error_rate.val) :
    ∃ r, engine.Ip.refill inst s credit elapsed = ok r ∧
      r.val = min (s.config.error_burst.val * 1000)
        (credit.val + elapsed.val * s.config.error_rate.val) := by
  have hb : s.config.error_burst.val < 2 ^ 32 := by scalar_tac
  have hr : s.config.error_rate.val < 2 ^ 32 := by scalar_tac
  unfold engine.Ip.refill
  obtain ⟨b, hb', hbv⟩ : ∃ b : U64, lift (UScalar.cast .U64 s.config.error_burst) = ok b ∧
      b.val = s.config.error_burst.val :=
    ⟨_, rfl, by simp [UScalar.cast_val_eq]; omega⟩
  obtain ⟨full, hf, hfv⟩ := ok_of_spec (U64.mul_spec (x := b) (y := 1000#u64) (by scalar_tac))
  obtain ⟨r, hr', hrv⟩ : ∃ r : U64, lift (UScalar.cast .U64 s.config.error_rate) = ok r ∧
      r.val = s.config.error_rate.val :=
    ⟨_, rfl, by simp [UScalar.cast_val_eq]; omega⟩
  simp only [hb', hf, hr', bind_ok]
  have fv : full.val = s.config.error_burst.val * 1000 := by simp_all
  rw [← fv, ← hrv]
  by_cases cf : credit ≥ full
  · have c := (UScalar.le_equiv _ _).mp cf
    refine ⟨full, by simp [cf], ?_⟩
    clear fv
    omega
  · have c : credit.val < full.val := by
      exact Nat.lt_of_not_le (fun e => cf ((UScalar.le_equiv _ _).mpr e))
    obtain ⟨gap, hg, hgv⟩ := ok_of_spec (U64.sub_spec (x := full) (y := credit) (by omega))
    have r0 : r.val ≠ 0 := by omega
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (U64.div_spec (x := gap) (y := r) r0)
    simp only [cf, ↓reduceIte, hg, hq, bind_ok]
    by_cases big : elapsed > q
    · have e := (UScalar.lt_equiv _ _).mp big
      refine ⟨full, by simp [big], ?_⟩
      have : gap.val < elapsed.val * r.val := by
        rw [hqv] at e
        have := Nat.lt_mul_of_div_lt e (by omega : 0 < r.val)
        omega
      omega
    · have e : elapsed.val ≤ q.val := by
        exact Nat.le_of_not_lt (fun h => big ((UScalar.lt_equiv _ _).mpr h))
      have prod : elapsed.val * r.val ≤ gap.val := by
        rw [hqv] at e
        exact (Nat.le_div_iff_mul_le (by omega)).mp e
      obtain ⟨added, ha, hav⟩ := ok_of_spec (U64.mul_spec (x := elapsed) (y := r) (by scalar_tac))
      simp only [big, ↓reduceIte, ha, bind_ok]
      by_cases over : added ≥ gap
      · have o := (UScalar.le_equiv _ _).mp over
        refine ⟨full, by simp [over], ?_⟩
        omega
      · have o : added.val < gap.val := by
          exact Nat.lt_of_not_le (fun h => over ((UScalar.le_equiv _ _).mpr h))
        obtain ⟨sum, hs, hsv⟩ := ok_of_spec (U64.add_spec (x := credit) (y := added) (by scalar_tac))
        refine ⟨sum, by simp [over, hs], ?_⟩
        omega

/-! ## Rings -/

/-- Popping a ring that holds `x :: xs` gives `x`, and the ring after holds
`xs`. -/
theorem fifo_pop_spec {T : Type} {N : Usize} {f : types.Fifo T N} {x : T} {xs : List T}
    (h : FifoHolds f (x :: xs)) :
    ∃ f', types.Fifo.pop f = ok (some x, f') ∧ FifoHolds f' xs := by
  obtain ⟨hl, hn, ⟨hh, hfree⟩, hk⟩ := h
  have head := hh (by simp at hn; omega)
  have first := hk 0 (by simp)
  have pos0 : QueueProofs.pos N.val f.head.val 0 = f.head.val := by
    unfold QueueProofs.pos; rw [ite_yes (by omega)]; omega
  rw [pos0] at first
  unfold types.Fifo.pop
  have ne : ¬ f.len = 0#usize := fun e => by
    have := congrArg (·.val) e; simp at this; simp at hl; omega
  have inN : ¬ f.head ≥ N := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
  have hN : f.head.val < N.val := head
  have lt : f.head.val < f.slots.val.length := by have := f.slots.property; omega
  obtain ⟨o, ho, hov⟩ := index_mut_ok f.slots f.head hN
  rw [first] at hov
  cases hov
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := f.head) (y := 1#usize) (by scalar_tac))
  obtain ⟨n, hn', hnv⟩ := ok_of_spec (Usize.sub_spec (x := f.len) (y := 1#usize)
    (by simp at hl ⊢; omega))
  simp only [ne, inN, ↓reduceIte, ho, hi, hn', bind_ok, core.option.Option.take]
  -- The new head: one past the old, wrapping at `N`.
  have step : ∃ j : Usize, (if i ≥ N then (ok 0#usize : Result Usize) else ok i) = ok j ∧
      j.val = if f.head.val + 1 < N.val then f.head.val + 1 else 0 := by
    by_cases w : i ≥ N
    · have := (UScalar.le_equiv _ _).mp w
      exact ⟨0#usize, by simp [w], by rw [ite_no (by simp at hiv; omega)]; rfl⟩
    · have := Nat.lt_of_not_le (fun e => w ((UScalar.le_equiv _ _).mpr e))
      exact ⟨i, by simp [w], by rw [ite_yes (by simp at hiv; omega)]; simp at hiv; omega⟩
  obtain ⟨j, hj, hjv⟩ := step
  simp only [hj, bind_ok]
  refine ⟨_, rfl, ?_, ?_, ⟨fun _ => ?_, ?_⟩, ?_⟩
  · simp at hl hnv ⊢; omega
  · simp at hn ⊢; omega
  · rw [hjv]; split <;> omega
  · intro k lo hi
    -- Slot `k` past the items after the pop is slot `k + 1` before it, or
    -- the freed old head when `k + 1` is past `N` from it.
    have hp : QueueProofs.pos N.val j.val k = QueueProofs.pos N.val f.head.val (k + 1) := by
      unfold QueueProofs.pos; rw [hjv]; split <;> split <;> split <;> omega
    rw [hp]
    by_cases last : k + 1 < N.val
    · have ne' : QueueProofs.pos N.val f.head.val (k + 1) ≠ f.head.val := by
        unfold QueueProofs.pos; split <;> omega
      rw [Aeneas.Std.Array.set_val_eq, List.getElem?_set_ne (Ne.symm ne')]
      exact hfree (k + 1) (by simp; omega) last
    · have at_ : QueueProofs.pos N.val f.head.val (k + 1) = f.head.val := by
        unfold QueueProofs.pos; split <;> omega
      rw [at_, Aeneas.Std.Array.set_val_eq, List.getElem?_set_self lt]
  · intro k hk'
    have kN : k + 1 < N.val := by simp at hn; omega
    have hp : QueueProofs.pos N.val j.val k = QueueProofs.pos N.val f.head.val (k + 1) := by
      unfold QueueProofs.pos; rw [hjv]; split <;> split <;> split <;> omega
    rw [hp]
    have ne' : QueueProofs.pos N.val f.head.val (k + 1) ≠ f.head.val := by
      unfold QueueProofs.pos; split <;> omega
    rw [Aeneas.Std.Array.set_val_eq, List.getElem?_set_ne (Ne.symm ne')]
    have := hk (k + 1) (by simp; omega)
    rw [List.getElem_cons_succ] at this
    exact this

/-- Entry 0 of an empty ring: none. -/
theorem fifo_get_empty {T : Type} {N : Usize} {f : types.Fifo T N} (h : FifoHolds f []) :
    types.Fifo.get f 0#usize = ok none := by
  have hl := h.1
  unfold types.Fifo.get
  have past : (0#usize : Usize) ≥ f.len := (UScalar.le_equiv _ _).mpr (by simp at hl ⊢; omega)
  simp [past]

/-! ## The expired prefix of a history

Both histories (`recent`, `sent`) are kept in expiry order (`Rel.recent`,
`Rel.sent`), and both expiry loops pop from the front while the first row
has expired. These two facts are the whole list side of each loop step. -/

/-- The first row of a history in expiry order is live at `now`: so is
every row, and none has expired. -/
theorem expiry_live {T : Type} (exp : T → Nat) (now : Nat) {x : T} {rest : List T}
    (sorted : (x :: rest).Pairwise (fun a b => exp a ≤ exp b)) (live : now < exp x) :
    (x :: rest).filter (fun e => decide (now < exp e)) = x :: rest ∧
      (x :: rest).filter (fun e => decide (exp e ≤ now)) = [] := by
  have all : ∀ e ∈ x :: rest, now < exp e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact live
    · exact Nat.lt_of_lt_of_le live ((List.pairwise_cons.mp sorted).1 e he)
  exact ⟨List.filter_eq_self.mpr (fun e he => by simpa using all e he),
    List.filter_eq_nil_iff.mpr (fun e he => by have := all e he; simp; omega)⟩

/-- The first row of a history has expired at `now`: it leaves the live
rows, heads the expired ones, and its charge is the first term of theirs. -/
theorem expiry_due {T V : Type} (exp : T → Nat) (now : Nat) (view : T → V) (size : V → Nat)
    {x : T} {rest : List T} (due : exp x ≤ now) :
    (x :: rest).filter (fun e => decide (now < exp e)) =
        rest.filter (fun e => decide (now < exp e)) ∧
      IpSpec.storageList size (((x :: rest).filter (fun e => decide (exp e ≤ now))).map view) =
        1 + size (view x) +
          IpSpec.storageList size ((rest.filter (fun e => decide (exp e ≤ now))).map view) := by
  refine ⟨by simp [Nat.not_lt.mpr due], ?_⟩
  simp [due, IpSpec.storageList, Admission.charge]

/-! ## Identifications whose lifetime is over -/

/-- A recent Identification's charge, as the spec counts it in
`Machine.storage` (`storageList (fun e => e.1.storage) recent`). -/
theorem recent_storage_spec (e : engine.Recent) :
    ∃ c, engine.recent_storage e = ok c ∧ c.val = 1 + (key e.key).storage := by
  unfold engine.recent_storage engine.Key.storage
  cases hk : e.key with
  | V4 s d p i =>
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := 8#u64) (by scalar_tac))
    exact ⟨c, by simp [hc], by simp [hcv, key, IpSpec.Key.storage, a4, natBytes_length]⟩
  | V6 s d i =>
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := 32#u64) (by scalar_tac))
    exact ⟨c, by simp [hc], by simp [hcv, key, IpSpec.Key.storage, a16, natBytes_length]⟩

/-- Releasing `c` octets of storage when at least `c` are charged. -/
theorem release_storage_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (c : U64) (le : c.val ≤ s.storage.val) :
    ∃ v : U64, engine.Ip.release_storage inst s c = ok { s with storage := v } ∧
      v.val = s.storage.val - c.val := by
  unfold engine.Ip.release_storage
  have ge : s.storage ≥ c := (UScalar.le_equiv _ _).mpr le
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (U64.sub_spec (x := s.storage) (y := c) le)
  exact ⟨v, by simp [ge, hv], hvv.1⟩

/-- The spec's charge of the recent Identifications `xs`. -/
def recentCharges (xs : List engine.Recent) : Nat :=
  IpSpec.storageList (fun e => e.1.storage) (xs.map (fun e => (key e.key, e.expires.val)))

/-- `expire_recent`'s loop: with the ring holding `xs`, expiries in order
(`Rel.recent`), and the charges of the expired ones within the storage
(`Rel.storage`), it releases exactly the Identifications whose lifetime is
over at `now` and their charges; nothing else changes. -/
theorem expire_recent_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (now : U64) :
    ∀ (xs : List engine.Recent) (s : engine.Ip B Q S F H),
      FifoHolds s.recent xs → xs.Pairwise (fun a b => a.expires.val ≤ b.expires.val) →
      recentCharges (xs.filter (fun e => decide (e.expires.val ≤ now.val))) ≤ s.storage.val →
      ∃ f v, engine.Ip.expire_recent_loop inst s now = ok { s with recent := f, storage := v } ∧
        FifoHolds f (xs.filter (fun e => decide (now.val < e.expires.val))) ∧
        v.val = s.storage.val - recentCharges (xs.filter (fun e => decide (e.expires.val ≤ now.val)))
  | [], s, h, _, _ => by
    rw [engine.Ip.expire_recent_loop]
    unfold engine.Ip.recent_expired
    simp only [fifo_get_empty h, bind_ok]
    exact ⟨s.recent, s.storage, by simp, by simpa using h, by simp [recentCharges, IpSpec.storageList]⟩
  | x :: rest, s, h, sorted, room => by
    rw [engine.Ip.expire_recent_loop]
    unfold engine.Ip.recent_expired
    have g : types.Fifo.get s.recent 0#usize = ok (some x) := by
      simpa using fifo_get_spec h 0#usize (by simp)
    simp only [g, bind_ok]
    by_cases due : x.expires ≤ now
    · have dv := (UScalar.le_equiv _ _).mp due
      unfold engine.Ip.recent_charge
      obtain ⟨c, hc, hcv⟩ := recent_storage_spec x
      obtain ⟨f', hp, h'⟩ := fifo_pop_spec h
      obtain ⟨live, cons⟩ := expiry_due (fun e : engine.Recent => e.expires.val) now.val
        (fun e : engine.Recent => (key e.key, e.expires.val)) (fun e => e.1.storage) dv
        (rest := rest)
      have cons : recentCharges ((x :: rest).filter (fun e => decide (e.expires.val ≤ now.val))) =
          c.val + recentCharges (rest.filter (fun e => decide (e.expires.val ≤ now.val))) := by
        unfold recentCharges; rw [cons, hcv]
      rw [cons] at room
      obtain ⟨v, hv, hvv⟩ := release_storage_spec inst { s with recent := f' } c (by simp; omega)
      simp only [due, decide_true, ↓reduceIte, g, hc, hp, bind_ok]
      obtain ⟨f2, v2, hl, h2, hv2⟩ := expire_recent_loop_spec inst now rest
        { s with recent := f', storage := v } h' (List.pairwise_cons.mp sorted).2
        (by simp only at hvv ⊢; omega)
      refine ⟨f2, v2, by simp [hv, hl], by rw [live]; exact h2, ?_⟩
      rw [hv2, cons]; simp only at hvv ⊢; omega
    · have dv : now.val < x.expires.val := by
        exact Nat.lt_of_not_le (fun e => due ((UScalar.le_equiv _ _).mpr e))
      obtain ⟨keep, none⟩ := expiry_live (fun e : engine.Recent => e.expires.val) now.val sorted dv
      refine ⟨s.recent, s.storage, by simp [due], by rw [keep]; exact h, by rw [none]; simp [recentCharges, IpSpec.storageList]⟩

/-! ## Sent packets past their lifetime -/

section Sent

variable (bytes : B → List U8)

/-- A kept sent packet's charge is its spec storage, `1 +` its octets
(`Machine.storage`: `storageList (fun p => p.bytes.length) sent`). -/
theorem sent_storage_spec (inst : core.convert.AsRef B (Slice U8)) (p : engine.Sent B)
    (hin : SentIn bytes p) (small : 1 + (sentBytes bytes p).length ≤ U64.max) :
    ∃ c, send.sent_storage inst p = ok c ∧ c.val = 1 + (sentBytes bytes p).length := by
  have len : (sentBytes bytes p).length = p.head_len.val + (held bytes p.body).length := by
    have hl : p.head.val.length = 72 := by simp
    simp only [sentBytes, octets, List.length_append, List.length_map, List.length_take]
    have := hin.1
    omega
  unfold send.sent_storage
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst p.body hin.2
  have hcast : (UScalar.cast .U64 p.head_len).val = p.head_len.val := by
    have : p.head_len.val < 2 ^ 8 := by scalar_tac
    simp [UScalar.cast_val_eq]; omega
  obtain ⟨a, ha, hav⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := UScalar.cast .U64 p.head_len)
    (by rw [hcast]; scalar_tac))
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (U64.add_spec (x := a) (y := n) (by
    have h1 : (1#u64 : U64).val = 1 := rfl
    rw [hav, hcast, h1, hnv]; omega))
  refine ⟨c, by simp [lift, ha, hn, hc], ?_⟩
  have h1 : (1#u64 : U64).val = 1 := rfl
  rw [hcv, hav, hcast, h1, hnv, len]; omega

/-- The spec's charge of the sent packets `xs`. -/
def sentCharges (xs : List (engine.Sent B)) : Nat :=
  IpSpec.storageList (fun p => p.bytes.length)
    (xs.map (fun p : engine.Sent B => (⟨p.ipv6, sentBytes bytes p, p.expires.val⟩ : IpSpec.SentPacket)))

/-- `expire_sent`'s loop: with the ring holding `xs`, expiries in order and
each packet inside its buffer (`Rel.sent`), and the charges of the expired
ones within the storage (`Rel.storage`), it releases exactly the sent
packets past their lifetime at `now` and their charges; nothing else
changes. -/
theorem expire_sent_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (now : U64) :
    ∀ (xs : List (engine.Sent B)) (s : engine.Ip B Q S F H),
      FifoHolds s.sent xs → xs.Pairwise (fun a b => a.expires.val ≤ b.expires.val) →
      (∀ p ∈ xs, SentIn bytes p) →
      sentCharges bytes (xs.filter (fun e => decide (e.expires.val ≤ now.val))) ≤ s.storage.val →
      ∃ f v, engine.Ip.expire_sent_loop inst s now = ok { s with sent := f, storage := v } ∧
        FifoHolds f (xs.filter (fun e => decide (now.val < e.expires.val))) ∧
        v.val = s.storage.val - sentCharges bytes (xs.filter (fun e => decide (e.expires.val ≤ now.val)))
  | [], s, h, _, _, _ => by
    rw [engine.Ip.expire_sent_loop]
    unfold engine.Ip.sent_expired
    simp only [fifo_get_empty h, bind_ok]
    exact ⟨s.sent, s.storage, by simp, by simpa using h, by simp [sentCharges, IpSpec.storageList]⟩
  | x :: rest, s, h, sorted, inside, room => by
    rw [engine.Ip.expire_sent_loop]
    unfold engine.Ip.sent_expired
    have g : types.Fifo.get s.sent 0#usize = ok (some x) := by
      simpa using fifo_get_spec h 0#usize (by simp)
    simp only [g, bind_ok]
    by_cases due : x.expires ≤ now
    · have dv := (UScalar.le_equiv _ _).mp due
      unfold engine.Ip.sent_charge
      obtain ⟨live, cons⟩ := expiry_due (fun e : engine.Sent B => e.expires.val) now.val
        (fun p : engine.Sent B => (⟨p.ipv6, sentBytes bytes p, p.expires.val⟩ : IpSpec.SentPacket))
        (fun p => p.bytes.length) dv (rest := rest)
      have cons : sentCharges bytes ((x :: rest).filter (fun e => decide (e.expires.val ≤ now.val))) =
          1 + (sentBytes bytes x).length +
            sentCharges bytes (rest.filter (fun e => decide (e.expires.val ≤ now.val))) := by
        unfold sentCharges; rw [cons]
      rw [cons] at room
      have st : s.storage.val ≤ U64.max := by scalar_tac
      obtain ⟨c, hc, hcv⟩ := sent_storage_spec bytes inst.coreconvertAsRefSelfSliceU8Inst x
        (inside x (by simp)) (by omega)
      obtain ⟨f', hp, h'⟩ := fifo_pop_spec h
      obtain ⟨v, hv, hvv⟩ := release_storage_spec inst { s with sent := f' } c (by simp; omega)
      simp only [due, decide_true, ↓reduceIte, g, hc, hp, bind_ok]
      obtain ⟨f2, v2, hl, h2, hv2⟩ := expire_sent_loop_spec inst now rest
        { s with sent := f', storage := v } h' (List.pairwise_cons.mp sorted).2
        (fun p hp => inside p (by simp [hp])) (by simp only at hvv ⊢; omega)
      refine ⟨f2, v2, by simp [hv, hl], by rw [live]; exact h2, ?_⟩
      rw [hv2, cons]; simp only at hvv ⊢; omega
    · have dv : now.val < x.expires.val := by
        exact Nat.lt_of_not_le (fun e => due ((UScalar.le_equiv _ _).mpr e))
      obtain ⟨keep, none⟩ := expiry_live (fun e : engine.Sent B => e.expires.val) now.val sorted dv
      refine ⟨s.sent, s.storage, by simp [due], by rw [keep]; exact h, by rw [none]; simp [sentCharges, IpSpec.storageList]⟩

end Sent

/-! ## Path MTU aging -/

theorem max3_spec (a b c : U64) :
    ∃ r, engine.max3 a b c = ok r ∧ r.val = max a.val (max b.val c.val) := by
  unfold engine.max3
  have h1 := UScalar.lt_equiv b a
  have h2 := UScalar.lt_equiv c a
  have h3 := UScalar.lt_equiv c b
  by_cases ab : a > b
  · have x1 := h1.mp ab
    by_cases ac : a > c
    · exact ⟨a, by simp only [ab, ac, ↓reduceIte, bind_ok], by have := h2.mp ac; omega⟩
    · have := Nat.le_of_not_lt (fun h => ac (h2.mpr h))
      exact ⟨c, by simp only [ab, ac, ↓reduceIte, bind_ok], by omega⟩
  · have x1 := Nat.le_of_not_lt (fun h => ab (h1.mpr h))
    by_cases bc : b > c
    · exact ⟨b, by simp only [ab, bc, ↓reduceIte, bind_ok], by have := h3.mp bc; omega⟩
    · have := Nat.le_of_not_lt (fun h => bc (h3.mpr h))
      exact ⟨c, by simp only [ab, bc, ↓reduceIte, bind_ok], by omega⟩

/-- `age_due_from` is `IpSpec.pmtuAgeDue` for an entry, from clock `old`
(any machine at `old`) to `now`. -/
theorem age_due_from_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (e : engine.PathMtu) (old now : U64) (m : IpSpec.Machine)
    (hm : m.now = old.val) :
    engine.Ip.age_due_from inst s e old now =
      ok (IpSpec.pmtuAgeDue (conf s.config Q S F H) m now.val (path e)) := by
  unfold engine.Ip.age_due_from IpSpec.pmtuAgeDue
  have hc : (conf s.config Q S F H).pmtuAge = s.config.pmtu_age.map (fun x => x.val) := rfl
  rw [hc]
  cases ha : s.config.pmtu_age with
  | none => simp
  | some age =>
    have cast32 : ∀ x : U32, lift (UScalar.cast .U64 x) = ok (UScalar.cast .U64 x) :=
      fun _ => rfl
    have castv : ∀ x : U32, (UScalar.cast .U64 x).val = x.val := by
      intro x
      have : x.val < 2 ^ 32 := by scalar_tac
      simp [UScalar.cast_val_eq]; omega
    obtain ⟨base, hb, hbv⟩ := max3_spec (e.last_error.getD 0#u64) (e.last_increase.getD 0#u64)
      (e.last_probe.getD 0#u64)
    simp only [Option.map_some, is_v6_spec, cast32, bind_ok]
    have hv : (path e).ipv6 = isV6 e.destination := rfl
    have hmtu : (path e).mtu = e.mtu.val := rfl
    have hbase : max ((path e).lastError.getD 0) (max ((path e).lastIncrease.getD 0)
        ((path e).lastProbe.getD 0)) = base.val := by
      rw [hbv]; simp only [path]; cases e.last_error <;> cases e.last_increase <;>
        cases e.last_probe <;> simp
    rw [hv, hmtu, hbase, hm]
    have hconf : (conf s.config Q S F H).discover4 = s.config.discover4 ∧
        (conf s.config Q S F H).discover6 = s.config.discover6 ∧
        (conf s.config Q S F H).mtu4 = s.config.mtu4.val ∧
        (conf s.config Q S F H).mtu6 = s.config.mtu6.val ∧
        (conf s.config Q S F H).probeInterval = s.config.probe_interval.val :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hconf.1, hconf.2.1, hconf.2.2.1, hconf.2.2.2.1, hconf.2.2.2.2]
    -- The interval: at least 300000, so the divisions are defined.
    have floor : ∃ fl : U64, (if (UScalar.cast .U64 s.config.probe_interval) > 300000#u64
        then ok (UScalar.cast .U64 s.config.probe_interval) else ok 300000#u64 : Result U64) = ok fl ∧
        fl.val = max s.config.probe_interval.val 300000 := by
      by_cases g : (UScalar.cast .U64 s.config.probe_interval) > 300000#u64
      · have := (UScalar.lt_equiv _ _).mp g; rw [castv] at this
        exact ⟨UScalar.cast .U64 s.config.probe_interval, by simp only [g, ↓reduceIte], by
          rw [castv]; have h3 : (300000#u64 : U64).val = 300000 := rfl; omega⟩
      · have := Nat.le_of_not_lt (fun h => g ((UScalar.lt_equiv _ _).mpr h)); rw [castv] at this
        exact ⟨300000#u64, by simp only [g, ↓reduceIte], by
          have h3 : (300000#u64 : U64).val = 300000 := rfl; omega⟩
    obtain ⟨fl, hfl, hflv⟩ := floor
    have intv : ∃ iv : U64, (if (UScalar.cast .U64 age) > fl then ok (UScalar.cast .U64 age) else ok fl : Result U64) =
        ok iv ∧ iv.val = max age.val (max s.config.probe_interval.val 300000) := by
      by_cases g : (UScalar.cast .U64 age) > fl
      · have := (UScalar.lt_equiv _ _).mp g; rw [castv] at this
        exact ⟨UScalar.cast .U64 age, by simp only [g, ↓reduceIte], by rw [castv]; omega⟩
      · have := Nat.le_of_not_lt (fun h => g ((UScalar.lt_equiv _ _).mpr h)); rw [castv] at this
        exact ⟨fl, by simp only [g, ↓reduceIte], by omega⟩
    obtain ⟨iv, hiv, hivv⟩ := intv
    have sub : ∀ x : U64, ∃ d : U64, (if x > base then x - base else ok 0#u64 : Result U64) =
        ok d ∧ d.val = x.val - base.val := by
      intro x
      by_cases g : x > base
      · have := (UScalar.lt_equiv _ _).mp g
        obtain ⟨d, hd, hdv⟩ := ok_of_spec (U64.sub_spec (x := x) (y := base) (by omega))
        exact ⟨d, by simp [g, hd], hdv.1⟩
      · have := Nat.le_of_not_lt (fun h => g ((UScalar.lt_equiv _ _).mpr h))
        exact ⟨0#u64, by simp [g], by have h0 : (0#u64 : U64).val = 0 := rfl; omega⟩
    obtain ⟨d1, hd1, hd1v⟩ := sub old
    obtain ⟨d2, hd2, hd2v⟩ := sub now
    have ne : iv.val ≠ 0 := by omega
    obtain ⟨q1, hq1, hq1v⟩ := ok_of_spec (U64.div_spec (x := d1) (y := iv) ne)
    obtain ⟨q2, hq2, hq2v⟩ := ok_of_spec (U64.div_spec (x := d2) (y := iv) ne)
    have lt : (q1 < q2) = ((old.val - base.val) / max age.val (max s.config.probe_interval.val 300000) <
        (now.val - base.val) / max age.val (max s.config.probe_interval.val 300000)) := by
      rw [← hivv, ← hd1v, ← hd2v, ← hq1v, ← hq2v]
      exact propext (UScalar.lt_equiv _ _)
    -- The rest of the Rust, branch by branch: the family, discovery on or
    -- off, the estimate at the first-hop MTU or below it.
    cases isV6 e.destination <;>
      simp only [↓reduceIte, Bool.false_eq_true, bind_ok] <;>
    · split
      · rename_i en
        simp only [en, Bool.true_and]
        split
        · rename_i big
          have := (UScalar.le_equiv _ _).mp big
          simp; omega
        · rename_i big
          have nb := Nat.lt_of_not_le (fun h => big ((UScalar.le_equiv _ _).mpr h))
          simp only [bind_ok, hfl, hiv]
          cases hle : e.last_error <;> cases hli : e.last_increase <;> cases hlp : e.last_probe <;>
            simp only [hle, hli, hlp, Option.getD_none, Option.getD_some] at hb <;>
            simp only [bind_ok, hb, hd1, hd2, hq1, hq2] <;>
            (rw [decide_eq_true nb]
             simp only [Bool.true_and]
             congr 1
             exact decide_eq_decide.mpr (by rw [lt]))
      · rename_i en
        simp [en]

/-- The spec's charge of the Path MTU entries `xs`, as `Machine.storage`
counts them; an aging notice for an entry is charged the same
(`Output.storage` of `pathMtuProbeDue`). -/
def pathCharges (xs : List engine.PathMtu) : Nat :=
  IpSpec.storageList (fun p : IpSpec.PathMtu => p.source.length + p.destination.length)
    (xs.map path)

/-- The entries of `xs` whose aging notice is due from machine `m`'s clock
to `now` (`Machine.tick`'s `s.pathMtu.filter (pmtuAgeDue cfg s now)`). -/
def agingDue (cfg : IpSpec.Config) (m : IpSpec.Machine) (now : Nat) (xs : List engine.PathMtu) :
    List engine.PathMtu :=
  xs.filter (fun e => IpSpec.pmtuAgeDue cfg m now (path e))

theorem addr_length_le (a : types.Address) : (addr a).length ≤ 16 := by
  cases a <;> simp [addr, length_a4, length_a16]

/-- `aging_due`'s loop from row `j`: it adds the count and the charge of the
entries from `j` on whose notice is due. -/
theorem aging_due_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (self : engine.Ip B Q S F H) {ys : List engine.PathMtu} (h : RowsHolds self.paths ys)
    (now : U64) (m : IpSpec.Machine) (hm : m.now = self.now.val) :
    ∀ n (j : Usize) (notices : Usize) (octets : U64), ys.length - j.val = n → j.val ≤ ys.length →
      notices.val + (agingDue (conf self.config Q S F H) m now.val (ys.drop j.val)).length ≤
        ys.length →
      octets.val + pathCharges (agingDue (conf self.config Q S F H) m now.val (ys.drop j.val)) ≤
        U64.max →
      ∃ r : Usize × U64, engine.Ip.aging_due_loop inst self now notices octets j = ok r ∧
        r.1.val = notices.val +
          (agingDue (conf self.config Q S F H) m now.val (ys.drop j.val)).length ∧
        r.2.val = octets.val +
          pathCharges (agingDue (conf self.config Q S F H) m now.val (ys.drop j.val))
  | n, j, notices, octets, hn, hj, hc, ho => by
    rw [engine.Ip.aging_due_loop]
    have hl := h.1
    have hH := h.2.1
    by_cases lt : j < self.paths.len
    · have lt' : j.val < ys.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have dropj : ys.drop j.val = ys[j.val] :: ys.drop (j.val + 1) := List.drop_eq_getElem_cons lt'
      rw [dropj] at hc ho
      rw [dropj]
      have pa := path_at_spec inst self h j lt'
      obtain ⟨a, ha, hav⟩ := octets_addr ys[j.val].source
      obtain ⟨a1, ha1, ha1v⟩ := add_ok 1#u64 a (by have := addr_length_le ys[j.val].source; simp; omega)
      obtain ⟨b, hb, hbv⟩ := octets_addr ys[j.val].destination
      obtain ⟨sz, hsz, hszv⟩ := add_ok a1 b (by
        have := addr_length_le ys[j.val].source; have := addr_length_le ys[j.val].destination
        simp at ha1v; omega)
      have age := age_due_from_spec inst self ys[j.val] self.now now m hm
      obtain ⟨j2, hj2, hj2v⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      rw [show engine.Ip.path_at inst self j = ok (true, ys[j.val]) from pa, bind_ok]
      have szv : sz.val = 1 + ((path ys[j.val]).source.length + (path ys[j.val]).destination.length) := by
        simp only [path]; simp at ha1v; omega
      have hmax : U64.max = 2 ^ 64 - 1 := by scalar_tac
      have umax : ys.length ≤ Usize.max := by scalar_tac
      simp at hj2v
      by_cases d : IpSpec.pmtuAgeDue (conf self.config Q S F H) m now.val (path ys[j.val]) = true
      · have cons : agingDue (conf self.config Q S F H) m now.val (ys[j.val] :: ys.drop (j.val + 1)) =
            ys[j.val] :: agingDue (conf self.config Q S F H) m now.val (ys.drop (j.val + 1)) := by
          unfold agingDue; rw [List.filter_cons]; simp only [d, ↓reduceIte]
        have chg : pathCharges (ys[j.val] :: agingDue (conf self.config Q S F H) m now.val
            (ys.drop (j.val + 1))) = sz.val + pathCharges (agingDue (conf self.config Q S F H) m
              now.val (ys.drop (j.val + 1))) := by
          rw [szv]; simp [pathCharges, IpSpec.storageList, Admission.charge]
        rw [cons] at hc ho ⊢
        rw [chg] at ho ⊢
        simp only [List.length_cons] at hc ⊢
        obtain ⟨n2, hn2, hn2v⟩ := ok_of_spec (Usize.add_spec (x := notices) (y := 1#usize)
          (by scalar_tac))
        obtain ⟨o2, ho2, ho2v⟩ := add_ok octets sz (by omega)
        simp at hn2v
        obtain ⟨r, run, r1, r2⟩ := aging_due_loop_spec inst self h now m hm (n - 1) j2 n2 o2
          (by omega) (by omega) (by rw [hj2v, hn2v]; omega) (by rw [hj2v, ho2v]; omega)
        refine ⟨r, by simp [ha, ha1, hb, hsz, age, d, hn2, ho2, hj2, run], ?_, ?_⟩
        · rw [r1, hj2v, hn2v]; omega
        · rw [r2, hj2v, ho2v]; omega
      · have cons : agingDue (conf self.config Q S F H) m now.val (ys[j.val] :: ys.drop (j.val + 1)) =
            agingDue (conf self.config Q S F H) m now.val (ys.drop (j.val + 1)) := by
          unfold agingDue; rw [List.filter_cons]; simp only [d, ↓reduceIte, Bool.false_eq_true]
        rw [cons] at hc ho ⊢
        obtain ⟨r, run, r1, r2⟩ := aging_due_loop_spec inst self h now m hm (n - 1) j2 notices octets
          (by omega) (by omega) (by rw [hj2v]; exact hc) (by rw [hj2v]; exact ho)
        refine ⟨r, by simp [ha, ha1, hb, hsz, age, d, hj2, run], ?_, ?_⟩
        · rw [r1, hj2v]
        · rw [r2, hj2v]
    · have ge : ys.length ≤ j.val := by
        have := Nat.le_of_not_lt (fun h' => lt ((UScalar.lt_equiv _ _).mpr (by omega))); omega
      have nil : ys.drop j.val = [] := List.drop_eq_nil_of_le ge
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, nil]
      exact ⟨(notices, octets), rfl, by simp [agingDue], by simp [agingDue, pathCharges,
        IpSpec.storageList]⟩


/-- The count and charge of the due notices, from the start. -/
theorem aging_due_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (self : engine.Ip B Q S F H) {ys : List engine.PathMtu} (h : RowsHolds self.paths ys)
    (now : U64) (m : IpSpec.Machine) (hm : m.now = self.now.val)
    (small : pathCharges (agingDue (conf self.config Q S F H) m now.val ys) ≤ U64.max) :
    ∃ r : Usize × U64, engine.Ip.aging_due inst self now = ok r ∧
      r.1.val = (agingDue (conf self.config Q S F H) m now.val ys).length ∧
      r.2.val = pathCharges (agingDue (conf self.config Q S F H) m now.val ys) := by
  have le : (agingDue (conf self.config Q S F H) m now.val ys).length ≤ ys.length :=
    List.length_filter_le _ _
  obtain ⟨r, run, r1, r2⟩ := aging_due_loop_spec inst self h now m hm _ 0#usize 0#usize 0#u64
    rfl (by simp) (by simp; omega) (by simp; omega)
  exact ⟨r, run, by simpa using r1, by simpa using r2⟩

/-- The due notices are among the entries: their charge is at most the
entries' (`Machine.storage` counts the entries, so it fits). -/
theorem agingDue_charge_le (cfg : IpSpec.Config) (m : IpSpec.Machine) (now : Nat)
    (ys : List engine.PathMtu) :
    (agingDue cfg m now ys).length ≤ ys.length ∧ pathCharges (agingDue cfg m now ys) ≤ pathCharges ys := by
  have sub : (agingDue cfg m now ys).Sublist ys := List.filter_sublist
  refine ⟨sub.length_le, ?_⟩
  unfold pathCharges IpSpec.storageList Admission.charge
  rw [List.map_map, List.map_map]
  exact (sub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- The aging notice of a Path MTU entry (`announce_aging`). -/
def agingNotice (e : engine.PathMtu) : engine.Output B :=
  .PathMtuProbeDue { source := e.source, destination := e.destination, tos := e.tos, mtu := e.mtu }

/-- The spec's notice for the entry's view (`Machine.tick`). -/
theorem output_agingNotice (bytes : B → List U8) (e : engine.PathMtu) :
    output bytes (agingNotice e) =
      .pathMtuProbeDue (path e).ipv6 (path e).source (path e).destination (path e).tos
        (path e).mtu := rfl

/-- `announce_aging`'s loop from row `j`: it queues the notice of every entry
from `j` on that is due from `old` to `now`, in row order, and charges each. -/
theorem announce_aging_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {ys : List engine.PathMtu} (old now : U64) (m : IpSpec.Machine) (hm : m.now = old.val) :
    ∀ n (self : engine.Ip B Q S F H) (j : Usize) (xs : List (engine.Output B)),
      RowsHolds self.paths ys → QueueProofs.Holds self.received xs →
      ys.length - j.val = n → j.val ≤ ys.length →
      xs.length + (agingDue (conf self.config Q S F H) m now.val (ys.drop j.val)).length ≤ Q.val →
      self.storage.val + pathCharges (agingDue (conf self.config Q S F H) m now.val (ys.drop j.val)) ≤
        U64.max →
      ∃ q v, engine.Ip.announce_aging_loop inst self old now j =
          ok (fieldsOf { self with received := q, storage := v }) ∧
        QueueProofs.Holds q (xs ++ (agingDue (conf self.config Q S F H) m now.val (ys.drop j.val)).map
          agingNotice) ∧
        v.val = self.storage.val +
          pathCharges (agingDue (conf self.config Q S F H) m now.val (ys.drop j.val))
  | n, self, j, xs, h, hq, hn, hj, room, small => by
    rw [engine.Ip.announce_aging_loop]
    have hl := h.1
    have hmax : U64.max = 2 ^ 64 - 1 := by scalar_tac
    by_cases lt : j < self.paths.len
    · have lt' : j.val < ys.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have dropj : ys.drop j.val = ys[j.val] :: ys.drop (j.val + 1) := List.drop_eq_getElem_cons lt'
      rw [dropj] at room small
      rw [dropj]
      have pa := path_at_spec inst self h j lt'
      have age := age_due_from_spec inst self ys[j.val] old now m hm
      obtain ⟨j2, hj2, hj2v⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      simp at hj2v
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      rw [show engine.Ip.path_at inst self j = ok (true, ys[j.val]) from pa, bind_ok]
      by_cases d : IpSpec.pmtuAgeDue (conf self.config Q S F H) m now.val (path ys[j.val]) = true
      · have cons : agingDue (conf self.config Q S F H) m now.val (ys[j.val] :: ys.drop (j.val + 1)) =
            ys[j.val] :: agingDue (conf self.config Q S F H) m now.val (ys.drop (j.val + 1)) := by
          unfold agingDue; rw [List.filter_cons]; simp only [d, ↓reduceIte]
        rw [cons] at room small ⊢
        have dl := length_addr ys[j.val].source
        have gl := length_addr ys[j.val].destination
        obtain ⟨c, hc, hcv⟩ := address_pair ys[j.val].source ys[j.val].destination (by
          rw [dl, gl]; split <;> split <;> simp)
        have charge : engine.output_storage inst.coreconvertAsRefSelfSliceU8Inst
            (agingNotice ys[j.val]) = ok c := by
          simp only [engine.output_storage, agingNotice]; exact hc
        obtain ⟨c1, hc1, hc1v⟩ := add_ok 1#u64 c (by
          rw [hcv, dl, gl]; split <;> split <;> simp)
        have chg : pathCharges (ys[j.val] :: agingDue (conf self.config Q S F H) m now.val
            (ys.drop (j.val + 1))) = c1.val + pathCharges (agingDue (conf self.config Q S F H) m
              now.val (ys.drop (j.val + 1))) := by
          rw [hc1v, hcv]; simp [pathCharges, IpSpec.storageList, Admission.charge, path]
        rw [chg] at small ⊢
        simp only [List.length_cons] at room
        obtain ⟨res, q, push, cases⟩ := QueueProofs.push_spec self.received xs hq (agingNotice ys[j.val])
        rcases cases with ⟨_, rfl, hq'⟩ | ⟨long, -, -⟩
        · obtain ⟨st, hst, hstv⟩ := add_ok self.storage c1 (by omega)
          obtain ⟨q2, v2, run, hq2, hv2⟩ := announce_aging_loop_spec inst old now m hm (n - 1)
            { self with storage := st, received := q } j2 (xs ++ [agingNotice ys[j.val]]) h hq'
            (by omega) (by omega) (by rw [hj2v]; simp; omega) (by rw [hj2v]; simp only; omega)
          rw [hj2v] at hq2 hv2
          simp only at hv2
          refine ⟨q2, v2, ?_, by simpa using hq2, by rw [hv2, hstv]; omega⟩
          have run' := run
          simp only [agingNotice] at charge push run'
          simp [age, d, charge, hc1, push, core.result.Result.is_ok, hst, hj2, run']
        · omega
      · have cons : agingDue (conf self.config Q S F H) m now.val (ys[j.val] :: ys.drop (j.val + 1)) =
            agingDue (conf self.config Q S F H) m now.val (ys.drop (j.val + 1)) := by
          unfold agingDue; rw [List.filter_cons]; simp only [d, ↓reduceIte, Bool.false_eq_true]
        rw [cons] at room small ⊢
        obtain ⟨q2, v2, run, hq2, hv2⟩ := announce_aging_loop_spec inst old now m hm (n - 1)
          { self with storage := self.storage, received := self.received } j2 xs h hq
          (by omega) (by omega) (by rw [hj2v]; exact room) (by rw [hj2v]; exact small)
        refine ⟨q2, v2, ?_, by rw [← hj2v]; exact hq2, by rw [hv2, hj2v]⟩
        simp [age, d, hj2]
        exact run
    · have ge : ys.length ≤ j.val := by
        have := Nat.le_of_not_lt (fun h' => lt ((UScalar.lt_equiv _ _).mpr (by omega))); omega
      have nil : ys.drop j.val = [] := List.drop_eq_nil_of_le ge
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, nil]
      exact ⟨self.received, self.storage, rfl, by simpa [agingDue] using hq,
        by simp [agingDue, pathCharges, IpSpec.storageList]⟩


/-! ## Due reassemblies -/

/-- `slot_due` is the spec's `due` (`r.first + timeout ≤ now`) for a
reassembly that started below 2^62 (`Rel.freshSlots` and `Rel.clock`): the
u64 add cannot overflow. -/
theorem slot_due_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (r : engine.Reassembly B) (now : U64) (small : r.first.val < 2 ^ 62) :
    engine.Ip.slot_due inst s r now =
      ok (decide (r.first.val + IpSpec.timeout (conf s.config Q S F H) (key r.key) ≤ now.val)) := by
  unfold engine.Ip.slot_due
  have t4 : s.config.timeout4.val < 2 ^ 32 := by scalar_tac
  have cv : (UScalar.cast .U64 s.config.timeout4).val = s.config.timeout4.val := by
    simp [UScalar.cast_val_eq]; omega
  cases hk : r.key with
  | V4 a b c d =>
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := r.first)
      (y := UScalar.cast .U64 s.config.timeout4) (by rw [cv]; scalar_tac))
    simp only [hi, bind_ok]
    have e : (i ≤ now) ↔ r.first.val + IpSpec.timeout (conf s.config Q S F H) (key (.V4 a b c d)) ≤
        now.val := by
      rw [UScalar.le_equiv, hiv, cv]; rfl
    simp only [ok.injEq]
    exact decide_eq_decide.mpr e
  | V6 a b c =>
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := r.first) (y := 60000#u64) (by scalar_tac))
    simp only [hi, bind_ok]
    have e : (i ≤ now) ↔ r.first.val + IpSpec.timeout (conf s.config Q S F H) (key (.V6 a b c)) ≤
        now.val := by
      rw [UScalar.le_equiv, hiv]; rfl
    simp only [ok.injEq]
    exact decide_eq_decide.mpr e

/-- Under `Rel`, every held reassembly started below 2^62: `Rel.freshSlots`
puts its start at or before the clock, and `Rel.clock` the clock below 2^62. -/
theorem slot_first_small {bytes : B → List U8} {Q S F H : Usize} {s : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) {xs : List (engine.Reassembly B)}
    (hx : List.Forall₂ (fun r e => ∃ fs, ChainHolds s.fragments r.fragments fs ∧
        Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f) xs m.slots) :
    ∀ r ∈ xs, r.first.val < 2 ^ 62 := by
  intro r hr
  obtain ⟨e, he, ⟨fs, -, ar, -⟩⟩ := IpSpec.forall₂_mem_left hx hr
  obtain ⟨-, gs, -, -, -, he'⟩ := ar
  have f := (rel.freshSlots e he).1
  rw [he'] at f
  have c := rel.clock
  simp only [slot] at f
  omega

end IpRust

/-! ## Reassembly progress over the clock the caller offers

`IpSpec.reassembly_ends` assumes the clock passes every bound, which no
related run meets (`Rel.clock` keeps it below 2^62). These state it for the
one tick the caller offers instead: whatever `now` a tick takes, every
reassembly whose deadline is at or before it is gone after the tick, on
either side of `Transition.tick`/`tickFull`. -/

namespace IpSpec

/-- A tick sets the clock to the time offered, whether its reports fit or
not. -/
theorem tick_now {cfg : Config} {s s' : Machine} {n : Nat} (h : Transition cfg s (.tick n) s') :
    s'.now = n := by
  cases h with
  | tick =>
    rename_i handled
    rw [(icmpDrain_keeps handled).1]; rfl
  | tickFull => rfl

/-- RFC 1122 3.3.2 ("MUST be discarded"), RFC 8200 4.5: after a tick to `n`,
no reassembly whose deadline is at or before `n` is held. -/
theorem tick_discards {cfg : Config} (valid : cfg.Valid) {s s' : Machine} {n : Nat}
    (fresh : Fresh cfg s) (h : Transition cfg s (.tick n) s') (e : Key × Reassembly)
    (late : e.2.first + timeout cfg e.1 ≤ n) : e ∉ s'.slots :=
  expired_absent (transition_fresh valid h fresh) e (by rw [tick_now h]; exact late)

end IpSpec
