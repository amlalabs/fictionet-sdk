import IpRustIds
import IpRustValid
import IpRustCommit

/-! # The Fragment Identification the engine draws is free

`fresh_id6_spec`: under `Rel` and the stream's room for `ID_DRAWS` draws,
`fresh_id6` (`src/send6.rs`) always finds an Identification, after at most
eight draws, that no live row of `recent` holds for the pair (RFC 8200 4.5:
"Identification ... different than that of any other fragmented packet sent
recently with the same Source Address and Destination Address"). Eight draws
come from the stream (RFC 7739 5); when all eight are live, `first_free6`
searches upward from the last, trying `recent.len() + 1` values, and at most
`recent.len()` of them can be live (`free_among`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

variable {B : Type}

/-- The spec's test that Identification `id` is live for the pair: a row of
`recent` with its key whose lifetime is not over. -/
def Taken6 (m : IpSpec.Machine) (src dst : List UInt8) (id : Nat) : Bool :=
  m.recent.any (fun e => decide (e.1 = IpSpec.Key.v6 src dst id) && decide (m.now < e.2))

theorem taken6_false {m : IpSpec.Machine} {src dst : List UInt8} {id : Nat}
    (h : Taken6 m src dst id = false) :
    ∀ e ∈ m.recent, e.1 = IpSpec.Key.v6 src dst id → e.2 ≤ m.now := by
  intro e mem ek
  unfold Taken6 at h
  have := List.any_eq_false.mp h e mem
  simp only [ek, decide_true, Bool.true_and, decide_eq_true_eq] at this
  omega

/-- Entry `e` of `recent` makes Identification `id` live for the pair, as
`id_taken6` tests it. -/
def hit6 (now life : Nat) (source destination : U128) (id : Nat) (e : engine.Recent) : Bool :=
  match e.key with
  | .V4 .. => false
  | .V6 s d i => decide (s = source) && decide (d = destination) && decide (i.val = id) &&
      decide (now < e.at.val + life)

theorem hit6_spec (now life : Nat) (source destination : U128) (id : Nat) (e : engine.Recent) :
    hit6 now life source destination id e =
      (decide ((recentRow life e).1 = IpSpec.Key.v6 (a16 source) (a16 destination) id) &&
        decide (now < (recentRow life e).2)) := by
  rcases e with ⟨k, x⟩
  cases k with
  | V4 => simp [hit6, recentRow, key]
  | V6 s d i =>
    have e1 : a16 s = a16 source ↔ s = source := ⟨a16_inj, fun h => h ▸ rfl⟩
    have e2 : a16 d = a16 destination ↔ d = destination := ⟨a16_inj, fun h => h ▸ rfl⟩
    simp only [hit6, recentRow, key, IpSpec.Key.v6.injEq, e1, e2]
    by_cases c1 : s = source <;> by_cases c2 : d = destination <;> by_cases c3 : i.val = id <;>
      (simp [c1, c2, c3]; try rfl)

/-- One entry hits at most one Identification. -/
theorem hit6_unique {now life : Nat} {source destination : U128} {v w : Nat} {e : engine.Recent}
    (hv : hit6 now life source destination v e = true)
    (hw : hit6 now life source destination w e = true) : v = w := by
  rcases e with ⟨k, x⟩
  cases k with
  | V4 => simp [hit6] at hv
  | V6 s d i =>
    simp only [hit6, Bool.and_eq_true, decide_eq_true_eq] at hv hw
    omega

/-- The `id_taken6` loop from entry `k`, with what it found so far. -/
theorem id_taken6_loop_spec {H : Usize} (now : U64)
    {r : fictionet_core.deque.Deque engine.Recent H} {xs : List engine.Recent}
    (h : DequeProofs.Holds r xs) (source destination : U128) (id : U32) (life : U64) :
    ∀ n (k : Usize) (taken : Bool), xs.length - k.val = n → k.val ≤ xs.length →
      send6.Ip.id_taken6_loop now r source destination id life k taken =
        ok (taken || (xs.drop k.val).any (hit6 now.val life.val source destination id.val))
  | n, k, taken, hn, hk => by
    rw [send6.Ip.id_taken6_loop]
    have hl := h.1
    by_cases lt : k < r.len
    · have lt' : k.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get : fictionet_core.deque.Deque.get r k = ok (some xs[k.val]) := by
        rw [DequeProofs.get_spec _ _ h, List.getElem?_eq_getElem lt']
      have drop : xs.drop k.val = xs[k.val] :: xs.drop (k.val + 1) :=
        List.drop_eq_getElem_cons lt'
      obtain ⟨k2, hk2, hv⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp at hv
      have step : ∀ t : Bool, send6.Ip.id_taken6_loop now r source destination id life k2 t =
          ok (t || (xs.drop (k.val + 1)).any (hit6 now.val life.val source destination id.val)) :=
        fun t => by
          have := id_taken6_loop_spec now h source destination id life (n - 1) k2 t
            (by omega) (by omega)
          rw [hv] at this; exact this
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, get, drop,
        List.any_cons, hk2]
      rcases xs[k.val] with ⟨key, x⟩
      cases key with
      | V4 => simp only [bind_ok, step, hit6, Bool.false_or]
      | V6 s' d i =>
        have iv : i.val = id.val ↔ i = id := ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩
        simp only [passed_spec, bind_ok, step, hit6, iv]
        by_cases e1 : s' = source <;> by_cases e2 : d = destination <;>
          by_cases e4 : i = id <;> by_cases e5 : now.val < x.val + life.val <;>
          cases taken <;> simp [e1, e2, e4, e5]
    · have ge : xs.length ≤ k.val := by
        have : ¬ r.len.val > k.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte,
        List.drop_eq_nil_of_le ge, List.any_nil, Bool.or_false]
  termination_by n => n
  decreasing_by omega

/-- `id_taken6` on any engine with the related engine's clock, `recent` and
configuration is the spec's `Taken6`. -/
theorem id_taken6_spec (bytes : B → List U8) {Q S F H : Usize} (s t : engine.Ip B Q S F H)
    (m : IpSpec.Machine) (rel : Rel bytes s m) (tnow : t.now = s.now)
    (trecent : t.recent = s.recent) (tconfig : t.config = s.config)
    (source destination : U128) (id : U32) :
    send6.Ip.id_taken6 t source destination id =
      ok (Taken6 m (a16 source) (a16 destination) id.val) := by
  obtain ⟨xs, ⟨hf, -⟩, hm, -, -⟩ := rel.recent
  obtain ⟨L, hL, hLv⟩ := recent_life_spec s.config Q S F H
  have loop := id_taken6_loop_spec s.now hf source destination id L xs.length 0#usize false
    (by simp) (by simp)
  unfold send6.Ip.id_taken6
  rw [tnow, trecent, tconfig, hL, bind_ok, loop]
  simp only [Bool.false_or, show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  unfold Taken6
  rw [hm, List.any_map, rel.now, hLv]
  refine congrArg ok (congrArg (List.any xs) (funext fun e => ?_))
  rw [Function.comp_apply, hit6_spec]

/-- `id_taken6_spec` on the engine a loop rebuilds from its fields. -/
theorem id_taken6_mk (bytes : B → List U8) {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (m : IpSpec.Machine) (rel : Rel bytes s m) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 (h1 : a1 = s.now) (h22 : a22 = s.recent)
    (h28 : a28 = s.config) (source destination : U128) (id : U32) :
    send6.Ip.id_taken6 (@engine.Ip.mk B Q S F H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
      a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28) source destination id =
      ok (Taken6 m (IpRust.a16 source) (IpRust.a16 destination) id.val) :=
  id_taken6_spec bytes s _ m rel h1 h22 h28 source destination id

/-- Among `L.length + 1` consecutive 32-bit values after `id`, one is hit by
no entry of `L` when each entry hits at most one value. -/
theorem free_among {α : Type} (L : List α) (hit : α → Nat → Bool)
    (uniq : ∀ a v w, hit a v = true → hit a w = true → v = w)
    (small : L.length < 2 ^ 32) (id : Nat) :
    ∃ j, 1 ≤ j ∧ j ≤ L.length + 1 ∧ L.any (fun a => hit a ((id + j) % 2 ^ 32)) = false := by
  by_contra none
  simp only [not_exists, not_and, Bool.not_eq_false] at none
  have all : ∀ j ∈ Finset.Icc 1 (L.length + 1),
      L.findIdx (fun a => hit a ((id + j) % 2 ^ 32)) ∈ Finset.range L.length := by
    intro j hj
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hj
    have any := none j lo hi
    obtain ⟨a, mem, ha⟩ := List.any_eq_true.mp any
    exact Finset.mem_range.mpr (List.findIdx_lt_length_of_exists ⟨a, mem, ha⟩)
  obtain ⟨x, hx, y, hy, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) all
  obtain ⟨xlo, xhi⟩ := Finset.mem_Icc.mp hx
  obtain ⟨ylo, yhi⟩ := Finset.mem_Icc.mp hy
  have lx := List.findIdx_lt_length_of_exists
    (List.any_eq_true.mp (none x xlo xhi))
  have px := List.findIdx_getElem (w := lx)
  have ly := List.findIdx_lt_length_of_exists
    (List.any_eq_true.mp (none y ylo yhi))
  have py := List.findIdx_getElem (w := ly)
  have e : L[L.findIdx (fun a => hit a ((id + x) % 2 ^ 32))] =
      L[L.findIdx (fun a => hit a ((id + y) % 2 ^ 32))] := by
    simp only [same]
  rw [e] at px
  have := uniq _ _ _ px py
  omega

/-- The `first_free6` loop at step `step`: when a value from `step` to
`bound` after `id` is free, it returns a free one. -/
theorem first_free6_loop_spec (bytes : B → List U8) {Q S F H : Usize}
    (s t : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (tnow : t.now = s.now) (trecent : t.recent = s.recent) (tconfig : t.config = s.config)
    (source destination : U128) (id : U32) (bound : U64) (bsmall : bound.val < 2 ^ 32) :
    ∀ n (step : U64), bound.val + 1 - step.val = n →
      (∃ j, step.val ≤ j ∧ j ≤ bound.val ∧
        Taken6 m (a16 source) (a16 destination) ((id.val + j) % 2 ^ 32) = false) →
      ∃ v : U32, send6.first_free6_loop t.now t.storage t.ttl t.hop_limit t.ids t.error_credit
          t.error_send_credit t.received t.outputs t.transmitted t.icmp t.delivered t.delivered_chain
          t.serials t.charges t.next_serial t.handed t.parked t.slots t.slot_chain t.fragments t.recent t.id_stamps t.sent t.paths
          t.routes t.failed t.config source destination id step bound = ok (some v) ∧
        Taken6 m (a16 source) (a16 destination) v.val = false
  | n, step, hn, ⟨j, jlo, jhi, jfree⟩ => by
    rw [send6.first_free6_loop]
    have le : step ≤ bound := (UScalar.le_equiv _ _).mpr (by omega)
    simp only [le, ↓reduceIte]
    have sv : (UScalar.cast .U32 step).val = step.val := by
      rw [UScalar.cast_val_eq]; simp; omega
    have nv : (core.num.U32.wrapping_add id (UScalar.cast .U32 step)).val =
        (id.val + step.val) % 2 ^ 32 := by
      have hsz : UScalar.size UScalarTy.U32 = 2 ^ 32 := by
        rw [UScalar.size_UScalarTyU32, U32.size_def]; simp [U32.numBits]
      rw [core.num.U32.wrapping_add_val_eq, sv, hsz]
    have tk := id_taken6_spec bytes s
      { now := t.now, storage := t.storage, ttl := t.ttl, hop_limit := t.hop_limit,
        ids := t.ids, error_credit := t.error_credit, error_send_credit := t.error_send_credit,
        received := t.received, outputs := t.outputs, transmitted := t.transmitted, icmp := t.icmp,
        delivered := t.delivered, delivered_chain := t.delivered_chain, serials := t.serials,
        charges := t.charges, next_serial := t.next_serial, handed := t.handed, parked := t.parked,
        slots := t.slots, slot_chain := t.slot_chain,
        fragments := t.fragments, recent := t.recent, id_stamps := t.id_stamps, sent := t.sent, paths := t.paths,
        routes := t.routes, failed := t.failed, config := t.config }
      m rel tnow trecent tconfig source destination
      (core.num.U32.wrapping_add id (UScalar.cast .U32 step))
    rw [nv] at tk
    simp only [lift, bind_ok, tk]
    by_cases hit : Taken6 m (a16 source) (a16 destination) ((id.val + step.val) % 2 ^ 32) = true
    · simp only [hit, ↓reduceIte]
      have jne : j ≠ step.val := fun e => by rw [e, hit] at jfree; cases jfree
      obtain ⟨s2, hs2, hsv⟩ := ok_of_spec (U64.add_spec (x := step) (y := 1#u64)
        (by scalar_tac))
      simp at hsv
      obtain ⟨v, hv, vfree⟩ := first_free6_loop_spec bytes s t m rel tnow trecent tconfig
        source destination id bound bsmall (n - 1) s2 (by omega) ⟨j, by omega, jhi, jfree⟩
      exact ⟨v, by simp only [hs2, bind_ok, hv], vfree⟩
    · simp only [Bool.not_eq_true] at hit
      simp only [hit, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, by rw [nv]; exact hit⟩
  termination_by n => n
  decreasing_by omega

/-- `first_free6` from any value finds a free one: it tries
`recent.len() + 1` values and at most `recent.len()` are live. -/
theorem first_free6_spec (bytes : B → List U8) {Q S F H : Usize}
    (s t : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (tnow : t.now = s.now) (trecent : t.recent = s.recent) (tconfig : t.config = s.config)
    (source destination : U128) (id : U32) :
    ∃ v : U32, send6.first_free6 t source destination id = ok (some v) ∧
      Taken6 m (a16 source) (a16 destination) v.val = false := by
  obtain ⟨xs, ⟨hf, -⟩, hm, -, -⟩ := rel.recent
  obtain ⟨L, hL, hLv⟩ := recent_life_spec s.config Q S F H
  have rows : xs.length ≤ 65536 := by
    have := rel.fits.2.2.2.2.2.2.1
    rw [hm, List.length_map] at this
    exact le_trans this (Nat.min_le_right _ _)
  have tl : t.recent.len.val = xs.length := by rw [trecent]; exact hf.1
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec t.recent xs (trecent ▸ hf)
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 n) (y := 1#u64)
    (by rw [cast_u64_usize, hnv]; scalar_tac))
  have bv : b.val = xs.length + 1 := by rw [hbv, cast_u64_usize, hnv]; rfl
  -- One of the values tried is free.
  obtain ⟨j, jlo, jhi, jfree⟩ := free_among xs (fun e v => hit6 s.now.val L.val source
    destination v e) (fun e v w hv hw => hit6_unique hv hw) (by omega) id.val
  have tk : ∀ v, Taken6 m (a16 source) (a16 destination) v =
      xs.any (hit6 s.now.val L.val source destination v) := by
    intro v
    unfold Taken6
    rw [hm, List.any_map, rel.now, hLv]
    refine congrArg (List.any xs) (funext fun e => ?_)
    rw [Function.comp_apply, hit6_spec]
  obtain ⟨v, hv, vfree⟩ := first_free6_loop_spec bytes s t m rel tnow trecent tconfig source
    destination id b (by omega) _ 1#u64 rfl ⟨j, by simpa using jlo, by omega, by rw [tk]; exact jfree⟩
  refine ⟨v, ?_, vfree⟩
  unfold send6.first_free6
  rw [hn, bind_ok]
  simp only [lift, bind_ok]
  rw [hb, bind_ok]
  exact hv

/-- The `fresh_id6` redraw loop at draw count `draws`, its stream `4 * draws`
octets past `base`: it returns a free Identification and at most eight
draws. -/
theorem fresh_id6_loop_spec (bytes : B → List U8) {Q S F H : Usize}
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (source destination : U128) (base : EntropySpec.Stream)
    (room : base.pos + 32 ≤ EntropySpec.keystreamLength) :
    ∀ n (draws id : U32) (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20),
      8 - draws.val = n → draws.val ≤ 8 →
      EntropyProofs.Inv EntropySpec.Generator.chacha20 () ids →
      EntropyProofs.view ids = base.skip (4 * draws.val) →
      ∃ v k : U32, send6.Ip.fresh_id6_loop s.now s.storage s.ttl s.hop_limit s.ids
          s.error_credit s.error_send_credit s.received s.outputs s.transmitted s.icmp s.delivered
          s.delivered_chain s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain s.fragments s.recent s.id_stamps
          s.sent s.paths s.routes s.failed s.config source destination ids draws id =
          ok (some (v, k)) ∧
        Taken6 m (a16 source) (a16 destination) v.val = false ∧ k.val ≤ 8
  | n, draws, id, ids, hn, hd, hi, at_ => by
    rw [send6.Ip.fresh_id6_loop, id_draws_eq]
    by_cases lt : draws < 8#u32
    · have lt' : draws.val < 8 := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨i, ids', hr, -, hi', at'⟩ := draw_spec ids hi (by
        rw [at_, EntropyFacts.pos_skip]; omega)
      obtain ⟨d2, hd2, hdv⟩ := ok_of_spec (U32.add_spec (x := draws) (y := 1#u32)
        (by scalar_tac))
      simp at hdv
      simp only [lt, ↓reduceIte, hr, bind_ok, hd2, id_taken6_mk bytes s m rel]
      show ∃ v k, (if Taken6 m (a16 source) (a16 destination) i.val = true then _
        else ok (some (i, d2))) = ok (some (v, k)) ∧ _
      by_cases hit : Taken6 m (a16 source) (a16 destination) i.val = true
      · simp only [hit, ↓reduceIte]
        exact fresh_id6_loop_spec bytes s m rel source destination base room (n - 1) d2 i ids'
          (by omega) (by omega) hi' (by
            rw [at', at_, EntropySpec.Stream.skip_skip, hdv]; congr 1)
      · simp only [Bool.not_eq_true] at hit
        simp only [hit, Bool.false_eq_true, ↓reduceIte]
        exact ⟨i, d2, rfl, hit, by omega⟩
    · have ge : draws.val = 8 := by
        have : ¬ draws.val < 8 := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [lt, ↓reduceIte]
      obtain ⟨v, hv, vfree⟩ := first_free6_spec bytes s s m rel rfl rfl rfl source destination id
      rw [show ∀ t : engine.Ip B Q S F H, t = s → send6.first_free6 t source destination id =
        ok (some v) from fun t e => e ▸ hv]
      · simp only [bind_ok]
        exact ⟨v, draws, rfl, vfree, by omega⟩
      · rfl
  termination_by n => n
  decreasing_by omega

/-- RFC 8200 4.5 for the translated engine: under `Rel` and the stream's room
for `ID_DRAWS` draws, `fresh_id6` returns an Identification no live row of
the spec's `recent` holds for the pair, after at most eight draws. -/
theorem fresh_id6_spec (bytes : B → List U8) {Q S F H : Usize}
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (source destination : U128)
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ v k : U32, send6.Ip.fresh_id6 s source destination = ok (some (v, k)) ∧
      Taken6 m (a16 source) (a16 destination) v.val = false ∧ k.val ≤ 8 := by
  obtain ⟨v, k, hl, free, k8⟩ := fresh_id6_loop_spec bytes s m rel source destination
    (EntropyProofs.view s.ids) room 8 0#u32 0#u32 s.ids rfl (by simp) rel.ids.1
    (by simp [skip_zero])
  refine ⟨v, k, ?_, free, k8⟩
  unfold send6.Ip.fresh_id6
  simp only [id_octets_spec, EntropyProofs.can_draw_spec, id_octets_val, decide_eq_true room,
    bind_ok, ↓reduceIte, EntropyProofs.clone_spec, hl]

end IpRust

#print axioms IpRust.taken6_false
#print axioms IpRust.id_taken6_spec
#print axioms IpRust.free_among
#print axioms IpRust.first_free6_spec
#print axioms IpRust.fresh_id6_spec
