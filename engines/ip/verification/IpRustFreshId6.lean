import IpRustIds
import IpRustValid

/-! # The Fragment Identification `fresh_id6` draws

`fresh_id6_spec`: under `Rel`, with the stream's room for an
Identification's eight draws, the translated `fresh_id6` (`src/send6.rs`)
finds a 32-bit Identification that no live row of the spec state's
`recent` holds for the IPv6 pair (RFC 8200 4.5: "the same 32-bit
Identification cannot be reused for the same source and destination
during the configured maximum lifetime", `Fragments6`), after at most
eight draws. It never finds none there: after the draws, `first_free6`
tries the `recent.len() + 1` values after the last draw, which are
distinct (`recent` holds at most 65,536 rows), and a live value takes a
row of its own. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

variable {B : Type}

/-- Entry `e` of `recent` makes `id` live for the IPv6 pair, as
`id_taken6` tests it. -/
def liveHit6 (now life : Nat) (source destination : U128) (id : Nat) (e : engine.Recent) :
    Bool :=
  match e.key with
  | .V4 .. => false
  | .V6 s d i => decide (s = source) && decide (d = destination) && decide (i.val = id) &&
      decide (now < e.at.val + life)

/-- The spec's test: a row of `recent` holds the pair and `id` and its
lifetime is not over. -/
def idLive6 (m : IpSpec.Machine) (src dst : List UInt8) (id : Nat) : Bool :=
  m.recent.any (fun e => decide (e.1 = IpSpec.Key.v6 src dst id) && decide (m.now < e.2))

theorem a16_iff (x y : U128) : a16 x = a16 y ↔ x = y := ⟨a16_inj, fun h => h ▸ rfl⟩

/-- `liveHit6` is the spec's test on the entry's view. -/
theorem liveHit6_spec (now life : Nat) (source destination : U128) (id : Nat)
    (e : engine.Recent) :
    liveHit6 now life source destination id e =
      (decide ((recentRow life e).1 = IpSpec.Key.v6 (a16 source) (a16 destination) id) &&
        decide (now < (recentRow life e).2)) := by
  rcases e with ⟨k, x⟩
  cases k with
  | V4 s d p i => simp [liveHit6, recentRow, key]
  | V6 s d i =>
    simp only [liveHit6, recentRow, key, IpSpec.Key.v6.injEq, a16_iff]
    by_cases e1 : s = source <;> by_cases e2 : d = destination <;>
      (simp [e1, e2]; try rfl)

/-- The `id_taken6` loop from entry `k`, with what it found so far. -/
theorem id_taken6_loop_spec {H : Usize} (now : U64) {r : fictionet_core.deque.Deque engine.Recent H}
    {xs : List engine.Recent} (h : DequeProofs.Holds r xs) (source destination : U128)
    (id : U32) (life : U64) :
    ∀ n (k : Usize) (taken : Bool), xs.length - k.val = n → k.val ≤ xs.length →
      send6.Ip.id_taken6_loop now r source destination id life k taken =
        ok (taken || (xs.drop k.val).any (liveHit6 now.val life.val source destination id.val))
  | n, k, taken, hn, hk => by
    rw [send6.Ip.id_taken6_loop]
    have hl := h.1
    by_cases lt : k < r.len
    · have lt' : k.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get : fictionet_core.deque.Deque.get r k = ok (some xs[k.val]) := by
        rw [DequeProofs.get_spec _ _ h, List.getElem?_eq_getElem lt']
      have drop : xs.drop k.val = xs[k.val] :: xs.drop (k.val + 1) := List.drop_eq_getElem_cons lt'
      obtain ⟨k2, hk2, hv⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp at hv
      have rest := fun t => id_taken6_loop_spec now h source destination id life (n - 1) k2 t
        (by omega) (by omega)
      rw [hv] at rest
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, get, drop,
        List.any_cons]
      rcases e : xs[k.val] with ⟨key, x⟩
      cases key with
      | V4 s' d p i =>
        simp only [hk2, bind_ok, rest]
        simp [liveHit6]
      | V6 s' d i =>
        simp only [passed_spec, bind_ok, hk2, rest]
        have iv : i.val = id.val ↔ i = id := ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩
        simp only [liveHit6, iv]
        by_cases e1 : s' = source <;> by_cases e2 : d = destination <;>
          by_cases e4 : i = id <;> by_cases e5 : now.val < x.val + life.val <;>
          simp [e1, e2, e4, e5]
    · have ge : xs.length ≤ k.val := by
        have : ¬ r.len.val > k.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte,
        List.drop_eq_nil_of_le ge, List.any_nil, Bool.or_false]
  termination_by n => n
  decreasing_by omega

/-- `id_taken6` is true exactly when a live row of the spec's `recent`
holds the pair and the Identification (`idLive6`). -/
theorem id_taken6_spec {Q S F H : Usize} (bytes : B → List U8) (s : engine.Ip B Q S F H)
    (m : IpSpec.Machine) (rel : Rel bytes s m) (source destination : U128) (id : U32) :
    send6.Ip.id_taken6 s source destination id =
      ok (idLive6 m (a16 source) (a16 destination) id.val) := by
  obtain ⟨xs, hf, hm, -, -⟩ := rel.recent
  obtain ⟨L, hL, hLv⟩ := recent_life_spec s.config Q S F H
  have loop := id_taken6_loop_spec s.now hf source destination id L xs.length 0#usize false
    (by simp) (by simp)
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Bool.false_or] at loop
  unfold send6.Ip.id_taken6
  simp only [hL, bind_ok, loop]
  congr 1
  unfold idLive6
  rw [hm, List.any_map, rel.now, hLv]
  congr 1
  funext e
  rw [Function.comp_apply, liveHit6_spec]

/-- `id_taken6` on any engine with the same clock, identification history
and configuration as a related one. -/
theorem id_taken6_at {Q S F H : Usize} (bytes : B → List U8) (s : engine.Ip B Q S F H)
    (m : IpSpec.Machine) (rel : Rel bytes s m) {t : engine.Ip B Q S F H} (hn : t.now = s.now)
    (hr : t.recent = s.recent) (hc : t.config = s.config) (source destination : U128) (id : U32) :
    send6.Ip.id_taken6 t source destination id =
      ok (idLive6 m (a16 source) (a16 destination) id.val) := by
  have h := id_taken6_spec bytes s m rel source destination id
  unfold send6.Ip.id_taken6 at h ⊢
  rw [hn, hr, hc]
  exact h

private theorem cast64_usize (n : Usize) : (UScalar.cast .U64 n).val = n.val := by
  have bits : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all
  have bound := n.hBounds
  have power : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 :=
    Nat.pow_le_pow_right (by omega) bits
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]

/-! ## A free value after the last draw -/

/-- The values of the live rows' Identifications for the pair. -/
def liveIds6 (m : IpSpec.Machine) (src dst : List UInt8) : List Nat :=
  m.recent.filterMap (fun e => match e.1 with
    | .v6 a b i => if a = src ∧ b = dst ∧ m.now < e.2 then some i else none
    | _ => none)

theorem mem_liveIds6 {m : IpSpec.Machine} {src dst : List UInt8} {id : Nat}
    (h : idLive6 m src dst id = true) : id ∈ liveIds6 m src dst := by
  unfold idLive6 at h
  obtain ⟨e, he, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  unfold liveIds6
  refine List.mem_filterMap.mpr ⟨e, he, ?_⟩
  rw [hk.1]
  simp [hk.2]

theorem liveIds6_length (m : IpSpec.Machine) (src dst : List UInt8) :
    (liveIds6 m src dst).length ≤ m.recent.length :=
  List.length_filterMap_le _ _

/-- Of the `n + 1` values after `id` (going round at 2^32), with `n` below
2^32 and at most `n` live Identifications for the pair, one is not live. -/
theorem free_after6 (m : IpSpec.Machine) (src dst : List UInt8) (id n : Nat)
    (hn : n < 2 ^ 32) (few : m.recent.length ≤ n) :
    ∃ j, 1 ≤ j ∧ j ≤ n + 1 ∧ idLive6 m src dst ((id + j) % 2 ^ 32) = false := by
  by_contra all
  simp only [not_exists, not_and, Bool.not_eq_false] at all
  let cand := (List.range (n + 1)).map (fun j => (id + (j + 1)) % 2 ^ 32)
  have nodup : cand.Nodup := by
    apply List.Nodup.map_on _ (List.nodup_range)
    intro a ha b hb e
    simp only [List.mem_range] at ha hb
    have : (id + (a + 1)) % 2 ^ 32 = (id + (b + 1)) % 2 ^ 32 := e
    omega
  have sub : cand ⊆ liveIds6 m src dst := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    simp only [List.mem_range] at hj
    have live := all (j + 1) (by omega) (by omega)
    exact mem_liveIds6 live
  have le := (nodup.subperm sub).length_le
  have := liveIds6_length m src dst
  simp only [cand, List.length_map, List.length_range] at le
  omega

set_option maxHeartbeats 1000000 in
/-- The search of `first_free6` from step `step` to `bound`: with a value
not live among the steps left, it finds a value not live. -/
theorem first_free6_loop_spec {Q S F H : Usize} (bytes : B → List U8) (s : engine.Ip B Q S F H)
    (m : IpSpec.Machine) (rel : Rel bytes s m) (source destination : U128) (id : U32)
    (bound : U64) (hb : bound.val < 2 ^ 32) :
    ∀ n (step : U64), bound.val + 1 - step.val = n → 1 ≤ step.val →
      (∃ j, step.val ≤ j ∧ j ≤ bound.val ∧
        idLive6 m (a16 source) (a16 destination) ((id.val + j) % 2 ^ 32) = false) →
      ∃ v : U32, send6.first_free6_loop s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.next_serial s.slots s.slot_chain s.fragments s.recent s.sent s.paths
          s.routes s.failed s.config source destination id step bound = ok (some v) ∧
        idLive6 m (a16 source) (a16 destination) v.val = false
  | n, step, hn, lo, ⟨j, hj1, hj2, hfree⟩ => by
    rw [send6.first_free6_loop]
    have le : step ≤ bound := by
      have : step.val ≤ bound.val := by omega
      exact (UScalar.le_equiv _ _).mpr this
    have sv : (UScalar.cast .U32 step).val = step.val := by
      rw [UScalar.cast_val_eq]; simp; omega
    have nv : (core.num.U32.wrapping_add id (UScalar.cast .U32 step)).val =
        (id.val + step.val) % 2 ^ 32 := by
      have hsz : UScalar.size UScalarTy.U32 = 2 ^ 32 := by
        rw [UScalar.size_UScalarTyU32, U32.size_def]; simp [U32.numBits]
      rw [core.num.U32.wrapping_add_val_eq, sv, hsz]
    have tk := id_taken6_spec bytes s m rel source destination
      (core.num.U32.wrapping_add id (UScalar.cast .U32 step))
    rw [nv] at tk
    simp only [le, ↓reduceIte, lift, bind_ok, tk]
    by_cases live : idLive6 m (a16 source) (a16 destination) ((id.val + step.val) % 2 ^ 32) = true
    · have later : step.val < j := by
        by_contra c
        have : j = step.val := by omega
        rw [this, live] at hfree
        cases hfree
      obtain ⟨s2, hs2, hsv⟩ := ok_of_spec (U64.add_spec (x := step) (y := 1#u64) (by scalar_tac))
      simp at hsv
      obtain ⟨v, hv, vfree⟩ := first_free6_loop_spec bytes s m rel source destination id bound hb
        (n - 1) s2 (by omega) (by omega) ⟨j, by omega, hj2, hfree⟩
      exact ⟨v, by simp only [live, ↓reduceIte, hs2, bind_ok, hv], vfree⟩
    · simp only [Bool.not_eq_true] at live
      have l2 : idLive6 m (a16 source) (a16 destination) ((id.val + step.val) % 4294967296) =
          false := live
      exact ⟨core.num.U32.wrapping_add id (UScalar.cast .U32 step), by simp [l2],
        by rw [nv]; exact live⟩
  termination_by n => n
  decreasing_by omega

/-- `first_free6` finds a value not live: the `recent.len() + 1` values
after `id` cannot all be live. -/
theorem first_free6_spec {Q S F H : Usize} (bytes : B → List U8) (s : engine.Ip B Q S F H)
    (m : IpSpec.Machine) (rel : Rel bytes s m) (source destination : U128) (id : U32) :
    ∃ v : U32, send6.first_free6 s source destination id = ok (some v) ∧
      idLive6 m (a16 source) (a16 destination) v.val = false := by
  obtain ⟨xs, hf, hm, -, -⟩ := rel.recent
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.recent xs hf
  have rows : xs.length ≤ 65536 := by
    have fit := rel.fits.2.2.2.2.2.2.1
    rw [hm, List.length_map] at fit
    simp only [conf] at fit
    omega
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 n) (y := 1#u64)
    (by rw [cast64_usize, hnv]; scalar_tac))
  have bv : b.val = xs.length + 1 := by rw [hbv, cast64_usize, hnv]; rfl
  have mlen : m.recent.length = xs.length := by rw [hm, List.length_map]
  obtain ⟨j, j1, j2, free⟩ := free_after6 m (a16 source) (a16 destination) id.val xs.length
    (by omega) (by omega)
  obtain ⟨v, hv, vfree⟩ := first_free6_loop_spec bytes s m rel source destination id b
    (by omega) _ 1#u64 rfl (by simp) ⟨j, by simpa using j1, by omega, free⟩
  refine ⟨v, ?_, vfree⟩
  unfold send6.first_free6
  simp only [hn, lift, bind_ok, hb, hv]

set_option maxHeartbeats 1000000 in
/-- The draw loop of `fresh_id6` from draw `draws`: a draw not live, or,
after the eighth, `first_free6`'s value after the last draw; never none. -/
theorem fresh_id6_loop_spec {Q S F H : Usize} (bytes : B → List U8) (s : engine.Ip B Q S F H)
    (m : IpSpec.Machine) (rel : Rel bytes s m) (source destination : U128) :
    ∀ n (draws : U32) (id : U32) (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20),
      8 - draws.val = n → draws.val ≤ 8 →
      EntropyProofs.Inv EntropySpec.Generator.chacha20 () ids →
      (EntropyProofs.view ids).pos + 4 * (8 - draws.val) ≤ EntropySpec.keystreamLength →
      ∃ v d : U32, send6.Ip.fresh_id6_loop s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.next_serial s.slots s.slot_chain s.fragments s.recent s.sent s.paths
          s.routes s.failed s.config source destination ids draws id = ok (some (v, d)) ∧
        d.val ≤ 8 ∧ idLive6 m (a16 source) (a16 destination) v.val = false
  | n, draws, id, ids, hn, hd, inv, room => by
    rw [send6.Ip.fresh_id6_loop]
    by_cases lt : draws < send.ID_DRAWS
    · have lt' : draws.val < 8 := by
        have := (UScalar.lt_equiv _ _).mp lt
        rw [id_draws_eq] at this
        simpa using this
      obtain ⟨i, ids1, hr, -, inv1, view1⟩ := draw_spec ids inv (by omega)
      obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec (U32.add_spec (x := draws) (y := 1#u32) (by scalar_tac))
      simp at hd1v
      simp only [lt, ↓reduceIte, hr, bind_ok, hd1, id_taken6_at bytes s m rel]
      by_cases live : idLive6 m (a16 source) (a16 destination) i.val = true
      · obtain ⟨v, d, hv, dle, vfree⟩ := fresh_id6_loop_spec bytes s m rel source destination
          (n - 1) d1 i ids1 (by omega) (by omega) inv1 (by
            have p4 : ((EntropyProofs.view ids).skip 4).pos = (EntropyProofs.view ids).pos + 4 :=
              rfl
            rw [view1, hd1v, p4]
            omega)
        exact ⟨v, d, by simp [live, hv], dle, vfree⟩
      · simp only [Bool.not_eq_true] at live
        exact ⟨i, d1, by simp [live], by omega, live⟩
    · obtain ⟨v, hv, vfree⟩ := first_free6_spec bytes s m rel source destination id
      refine ⟨v, draws, ?_, hd, vfree⟩
      simp only [lt, ↓reduceIte, hv, bind_ok]
  termination_by n => n
  decreasing_by omega

/-- RFC 8200 4.5 at the source, for the translated engine: inside the
stream's room for eight draws, `fresh_id6` finds an Identification after
at most eight draws that no live row of the spec's `recent` holds for the
pair, so `Fragments6`'s freshness clause holds for it. -/
theorem fresh_id6_spec {Q S F H : Usize} (bytes : B → List U8) (s : engine.Ip B Q S F H)
    (m : IpSpec.Machine) (rel : Rel bytes s m) (source destination : U128)
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ id draws : U32, send6.Ip.fresh_id6 s source destination = ok (some (id, draws)) ∧
      draws.val ≤ 8 ∧
      ∀ e ∈ m.recent, e.1 = IpSpec.Key.v6 (a16 source) (a16 destination) id.val → e.2 ≤ m.now := by
  obtain ⟨v, d, hv, dle, vfree⟩ := fresh_id6_loop_spec bytes s m rel source destination 8 0#u32
    0#u32 s.ids rfl (by simp) rel.ids.1 (by simpa using room)
  refine ⟨v, d, ?_, dle, ?_⟩
  · unfold send6.Ip.fresh_id6
    simp only [id_octets_spec, EntropyProofs.can_draw_spec, id_octets_val, decide_eq_true room,
      bind_ok, ↓reduceIte, EntropyProofs.clone_spec, hv]
  · intro e he ek
    by_contra lt
    have : idLive6 m (a16 source) (a16 destination) v.val = true := by
      unfold idLive6
      exact List.any_eq_true.mpr ⟨e, he, by simp [ek]; omega⟩
    rw [vfree] at this
    cases this

end IpRust

#print axioms IpRust.id_taken6_spec
#print axioms IpRust.free_after6
#print axioms IpRust.first_free6_spec
#print axioms IpRust.fresh_id6_spec
