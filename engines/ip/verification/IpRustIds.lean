import IpRustView
import IpRustStarts
import IpRustLinks
import IpRustEncode
import IpIdentification

/-! # The Identification the engine draws is the engine spec's choice

`fresh_id_spec`: under `Rel`, the translated `fresh_id` (`src/send.rs`)
returns the engine spec's `IpSpec.idChoice .chacha20` at the engine's own
stream (`EntropyProofs.view s.ids`) and the spec state's live
Identifications for the tuple (`IpSpec.IdTaken m req`). It reads every
draw from the stream and every live Identification from `recent`, so an
engine that used a counter, or any rule other than the drawn one, fails it.
`skip_ids_spec`: once the datagram goes out, the stream is the one before
advanced by four octets per draw.

The one hypothesis besides `Rel` is the machine limit of owner decision 1:
the stream has the 32 octets of eight draws left before the end of its
2^64-block keystream. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

variable {B : Type}

/-! ## The bitmap of live Identifications -/

/-- Bit `id` of a map of 65536 bits in 1024 words. -/
def bitAt (taken : Std.Array U64 1024#usize) (id : Nat) : Bool :=
  (taken.val.getD (id / 64) 0#u64).val.testBit (id % 64)

theorem bit_spec (taken : Std.Array U64 1024#usize) (id : U16) :
    send.bit taken id = ok (bitAt taken id.val) := by
  have hid : id.val < 65536 := by scalar_tac
  unfold send.bit
  obtain ⟨i, hi, hiv⟩ := shr16 id 6#i32 (by decide) (by decide)
  have six : (6#i32).val.toNat = 6 := rfl
  rw [six] at hiv
  have iu : (UScalar.cast .Usize i).val = id.val / 64 := by
    rw [U16.cast_Usize_val_eq, hiv]; rfl
  obtain ⟨w, hw, e⟩ := index_ok taken (UScalar.cast .Usize i) (by rw [iu]; simp; omega)
  have and63 : (id &&& 63#u16).val = id.val % 64 := by
    rw [UScalar.val_and, show (63#u16).val = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have c32 : (UScalar.cast .U32 (id &&& 63#u16)).val = id.val % 64 := by
    rw [U16.cast_U32_val_eq, and63]
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (U64.ShiftRight_spec w (UScalar.cast .U32 (id &&& 63#u16))
    (by rw [c32]; omega))
  rw [c32] at hzv
  simp only [hi, lift, bind_ok, hw, hz]
  congr 1
  have get : taken.val.getD (id.val / 64) 0#u64 = w := by
    rw [← iu, List.getD_eq_getElem?_getD, e]; rfl
  unfold bitAt
  rw [get, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← hzv]
  have one : (z &&& 1#u64).val = z.val % 2 := by simp [Nat.and_one_is_mod]
  apply decide_eq_decide.mpr
  constructor
  · intro h; rw [h] at one; simp at one; omega
  · intro h; apply UScalar.eq_of_val_eq; rw [one]; simp; omega

/-! ## Draws of the stream -/

/-- One draw: `random_u32` on a well-formed ChaCha20 stream with four octets
left gives the spec's `randomU32` and advances the stream by four. -/
theorem draw_spec (m : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (hm : EntropyProofs.Inv EntropySpec.Generator.chacha20 () m)
    (room : (EntropyProofs.view m).pos + 4 ≤ EntropySpec.keystreamLength) :
    ∃ i m', fictionet_core.entropy.Stream.random_u32
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator m =
        ok (i, m') ∧
      i.val = (EntropySpec.randomU32 .chacha20 (EntropyProofs.view m)).1 ∧
      EntropyProofs.Inv EntropySpec.Generator.chacha20 () m' ∧
      EntropyProofs.view m' = (EntropyProofs.view m).skip 4 := by
  have h := EntropyProofs.random_u32_spec _ _ _ EntropyProofs.chacha20_computes m hm
  rw [EntropyProofs.Advances.iff_of_le room] at h
  obtain ⟨i, m', hr, hv, hi, hview⟩ := h
  exact ⟨i, m', hr, by rw [hv]; rfl, hi, hview⟩

/-- The draw of a stream at `4 * k` octets past `ids`, cut to 16 bits, is the
spec's `k`-th draw. -/
theorem draw16_spec (ids : EntropySpec.Stream) (k : Nat)
    (m : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (hm : EntropyProofs.Inv EntropySpec.Generator.chacha20 () m)
    (at_ : EntropyProofs.view m = ids.skip (4 * k))
    (room : ids.pos + 4 * k + 4 ≤ EntropySpec.keystreamLength) :
    ∃ i m', fictionet_core.entropy.Stream.random_u32
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator m =
        ok (i, m') ∧
      (UScalar.cast .U16 i).val = IpSpec.idDraw .chacha20 ids k ∧
      EntropyProofs.Inv EntropySpec.Generator.chacha20 () m' ∧
      EntropyProofs.view m' = ids.skip (4 * (k + 1)) := by
  obtain ⟨i, m', hr, hv, hi, hview⟩ := draw_spec m hm (by rw [at_]; exact room)
  refine ⟨i, m', hr, ?_, hi, ?_⟩
  · rw [cast16_val, hv, at_]; rfl
  · rw [hview, at_, EntropySpec.Stream.skip_skip]; congr 1

theorem skip_zero (ids : EntropySpec.Stream) : ids.skip 0 = ids := by
  cases ids; rfl

/-! ## Live Identifications -/

/-- Entry `e` of `recent` makes Identification `id` live for the tuple, as
`id_taken` and `taken_ids` test it. -/
def liveHit (now life : Nat) (source destination : U32) (protocol : U8) (id : Nat)
    (e : engine.Recent) : Bool :=
  match e.key with
  | .V4 s d p i => decide (s = source) && decide (d = destination) && decide (p = protocol) &&
      decide (i.val = id) && decide (now < e.at.val + life)
  | .V6 .. => false

theorem a4_iff (x y : U32) : a4 x = a4 y ↔ x = y := ⟨a4_inj, fun h => h ▸ rfl⟩

/-- `liveHit` is the spec's test on the entry's view. -/
theorem liveHit_spec (now life : Nat) (source destination : U32) (protocol : U8) (id : Nat)
    (e : engine.Recent) :
    liveHit now life source destination protocol id e =
      (decide ((recentRow life e).1 =
          IpSpec.Key.v4 (a4 source) (a4 destination) protocol.val id) &&
        decide (now < (recentRow life e).2)) := by
  rcases e with ⟨k, x⟩
  cases k with
  | V4 s d p i =>
    have pv : p.val = protocol.val ↔ p = protocol := ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩
    simp only [liveHit, recentRow, key, IpSpec.Key.v4.injEq, a4_iff, pv]
    by_cases e1 : s = source <;> by_cases e2 : d = destination <;> by_cases e3 : p = protocol <;>
      (simp [e1, e2, e3]; try rfl)
  | V6 s d i => simp [liveHit, recentRow, key]

/-- Under `Rel`, the spec's live Identifications of the tuple are the
entries of `recent` that `liveHit` finds. -/
theorem idTaken_eq {Q S F H : Usize} {s : engine.Ip B Q S F H}
    {m : IpSpec.Machine} {xs : List engine.Recent}
    {life : Nat} (hm : m.recent = xs.map (recentRow life))
    (now : m.now = s.now.val) (source destination : U32) (protocol : U8) (req : IpSpec.Send)
    (hs : req.source = a4 source) (hd : req.destination = a4 destination)
    (hp : req.protocol = protocol.val) (id : Nat) :
    IpSpec.IdTaken m req id = xs.any (liveHit s.now.val life source destination protocol id) := by
  unfold IpSpec.IdTaken
  rw [hm, List.any_map, now, hs, hd, hp]
  congr 1
  funext e
  rw [Function.comp_apply, liveHit_spec]

/-- The `id_taken` loop from entry `k`. -/
theorem id_taken_loop_spec {H : Usize} (now : U64) {r : fictionet_core.deque.Deque engine.Recent H}
    {xs : List engine.Recent}
    (h : DequeProofs.Holds r xs) (source destination : U32) (protocol : U8) (id : U16) (life : U64) :
    ∀ n (k : Usize), xs.length - k.val = n → k.val ≤ xs.length →
      send.Ip.id_taken_loop now r source destination protocol id life k =
        ok ((xs.drop k.val).any (liveHit now.val life.val source destination protocol id.val))
  | n, k, hn, hk => by
    rw [send.Ip.id_taken_loop]
    have hl := h.1
    by_cases lt : k < r.len
    · have lt' : k.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get : fictionet_core.deque.Deque.get r k = ok (some xs[k.val]) := by
        rw [DequeProofs.get_spec _ _ h, List.getElem?_eq_getElem lt']
      have drop : xs.drop k.val = xs[k.val] :: xs.drop (k.val + 1) := List.drop_eq_getElem_cons lt'
      obtain ⟨k2, hk2, hv⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp at hv
      have rest := id_taken_loop_spec now h source destination protocol id life (n - 1) k2
        (by omega) (by omega)
      rw [hv] at rest
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, get, drop, List.any_cons, hk2, rest]
      rcases xs[k.val] with ⟨key, x⟩
      cases key with
      | V4 s' d p i =>
        have iv : i.val = id.val ↔ i = id := ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩
        simp only [liveHit, iv]
        by_cases e1 : s' = source <;> by_cases e2 : d = destination <;>
          by_cases e3 : p = protocol <;> by_cases e4 : i = id <;>
          by_cases e5 : now.val < x.val + life.val <;>
          simp [e1, e2, e3, e4, e5, passed_spec]
      | V6 => simp [liveHit]
    · have ge : xs.length ≤ k.val := by
        have : ¬ r.len.val > k.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, List.drop_eq_nil_of_le ge,
        List.any_nil]
  termination_by n => n
  decreasing_by omega

/-! ## The bitmap `taken_ids` builds -/

theorem bitAt_set (taken : Std.Array U64 1024#usize) (w : Usize) (v : U64) (id : Nat)
    (hw : w.val < 1024) :
    bitAt (taken.set w v) id =
      if id / 64 = w.val then v.val.testBit (id % 64) else bitAt taken id := by
  have len : taken.val.length = 1024 := by simp
  unfold bitAt
  rw [Aeneas.Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_set]
  by_cases e : id / 64 = w.val
  · rw [ite_yes e, ite_yes e.symm, ite_yes (by omega)]; rfl
  · rw [ite_no e, ite_no (Ne.symm e)]

theorem bitAt_zero (id : Nat) : bitAt (Std.Array.repeat 1024#usize 0#u64) id = false := by
  unfold bitAt
  rw [List.getD_eq_getElem?_getD, Std.Array.repeat_val, List.getElem?_replicate]
  split <;> simp

/-- The `taken_ids` loop from entry `k` sets the bit of every Identification
an entry from `k` on makes live. -/
theorem taken_ids_loop_spec {H : Usize} (now : U64) {r : fictionet_core.deque.Deque engine.Recent H}
    {xs : List engine.Recent} (h : DequeProofs.Holds r xs) (source destination : U32)
    (protocol : U8) (life : U64) :
    ∀ n (k : Usize) (taken : Std.Array U64 1024#usize), xs.length - k.val = n →
      k.val ≤ xs.length →
      ∃ t, send.Ip.taken_ids_loop now r source destination protocol life taken k = ok t ∧
        ∀ id, id < 65536 → bitAt t id =
          (bitAt taken id || (xs.drop k.val).any (liveHit now.val life.val source destination protocol id))
  | n, k, taken, hn, hk => by
    rw [send.Ip.taken_ids_loop]
    have hl := h.1
    by_cases lt : k < r.len
    · have lt' : k.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get : fictionet_core.deque.Deque.get r k = ok (some xs[k.val]) := by
        rw [DequeProofs.get_spec _ _ h, List.getElem?_eq_getElem lt']
      have drop : xs.drop k.val = xs[k.val] :: xs.drop (k.val + 1) := List.drop_eq_getElem_cons lt'
      obtain ⟨k2, hk2, hv⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp at hv
      -- The rest of the loop, from the map after entry `k`.
      have tail : ∀ t1 : Std.Array U64 1024#usize,
          (∀ id, id < 65536 → bitAt t1 id =
            (bitAt taken id || liveHit now.val life.val source destination protocol id xs[k.val])) →
          ∃ t, send.Ip.taken_ids_loop now r source destination protocol life t1 k2 = ok t ∧
            ∀ id, id < 65536 → bitAt t id = (bitAt taken id ||
              (xs.drop k.val).any (liveHit now.val life.val source destination protocol id)) := by
        intro t1 bits1
        obtain ⟨t, ht, bits⟩ := taken_ids_loop_spec now h source destination protocol life (n - 1) k2 t1
          (by omega) (by omega)
        exact ⟨t, ht, fun id lt => by
          rw [bits id lt, bits1 id lt, hv, drop, List.any_cons, Bool.or_assoc]⟩
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, get, hk2]
      clear get drop
      revert tail
      rcases xs[k.val] with ⟨key, x⟩
      intro tail
      cases key with
      | V4 s' d p i1 =>
        by_cases match3 : s' = source ∧ d = destination ∧ p = protocol
        · obtain ⟨e1, e2, e3⟩ := match3
          by_cases live : now.val < x.val + life.val
          · have hi1 : i1.val < 65536 := by scalar_tac
            obtain ⟨i2, hi2, hi2v⟩ := shr16 i1 6#i32 (by decide) (by decide)
            have six : (6#i32).val.toNat = 6 := rfl
            rw [six] at hi2v
            have wv : (UScalar.cast .Usize i2).val = i1.val / 64 := by
              rw [U16.cast_Usize_val_eq, hi2v]; rfl
            have and63 : (i1 &&& 63#u16).val = i1.val % 64 := by
              rw [UScalar.val_and, show (63#u16).val = 2 ^ 6 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod]
            have c32 : (UScalar.cast .U32 (i1 &&& 63#u16)).val = i1.val % 64 := by
              rw [U16.cast_U32_val_eq, and63]
            obtain ⟨i5, hi5, hi5v, -⟩ := ok_of_spec (U64.ShiftLeft_spec 1#u64
              (UScalar.cast .U32 (i1 &&& 63#u16)) (by rw [c32]; omega))
            have i5v : i5.val = 2 ^ (i1.val % 64) := by
              have h1 : (1#u64).val = 1 := rfl
              have hp : 2 ^ (i1.val % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
              have hsz : U64.size = 2 ^ 64 := by scalar_tac
              rw [hi5v, h1, Nat.shiftLeft_eq, one_mul, hsz, c32]
              exact Nat.mod_eq_of_lt hp
            obtain ⟨i6, hi6, e6⟩ := index_ok taken (UScalar.cast .Usize i2) (by rw [wv]; simp; omega)
            have upd := update_ok taken (UScalar.cast .Usize i2) (i6 ||| i5) (by rw [wv]; simp; omega)
            have gt : engine.passed x life now = ok false := by
              rw [passed_spec]; simp only [ok.injEq, decide_eq_false_iff_not]; omega
            obtain ⟨t, ht, bits⟩ := tail (taken.set (UScalar.cast .Usize i2) (i6 ||| i5)) (by
              intro id lt
              rw [bitAt_set _ _ _ _ (by rw [wv]; omega), wv]
              simp only [liveHit, e1, e2, e3, decide_true, Bool.true_and, live, Bool.and_true]
              by_cases same : id / 64 = i1.val / 64
              · rw [ite_yes same, UScalar.val_or, Nat.testBit_or, i5v, Nat.testBit_two_pow]
                have get : bitAt taken id = i6.val.testBit (id % 64) := by
                  unfold bitAt
                  rw [same, ← wv, List.getD_eq_getElem?_getD, e6]; rfl
                rw [get]
                congr 1
                apply decide_eq_decide.mpr
                omega
              · rw [ite_no same]
                have : ¬ i1.val = id := fun e => same (by rw [e])
                simp [this])
            refine ⟨t, ?_, bits⟩
            simp only [e1, e2, e3, decide_true, Bool.and_self, ↓reduceIte, gt, Bool.false_eq_true,
              hi2, lift, bind_ok, hi5, hi6, upd, ht]
          · have : engine.passed x life now = ok true := by
              rw [passed_spec]; simp only [ok.injEq, decide_eq_true_eq]; omega
            obtain ⟨t, ht, bits⟩ := tail taken (fun id _ => by simp [liveHit, live])
            refine ⟨t, ?_, bits⟩
            simp only [e1, e2, e3, decide_true, Bool.and_self, ↓reduceIte, this, bind_ok, ht]
        · have miss : (decide (s' = source) && decide (d = destination) && decide (p = protocol)) =
              false := by
            by_cases e1 : s' = source <;> by_cases e2 : d = destination <;>
              by_cases e3 : p = protocol <;> simp_all
          obtain ⟨t, ht, bits⟩ := tail taken (fun id _ => by simp [liveHit, miss])
          refine ⟨t, ?_, bits⟩
          simp only [miss, Bool.false_eq_true, ↓reduceIte, bind_ok, ht]
      | V6 =>
        obtain ⟨t, ht, bits⟩ := tail taken (fun id _ => by simp [liveHit])
        exact ⟨t, by simp only [bind_ok, ht], bits⟩
    · have ge : xs.length ≤ k.val := by
        have : ¬ r.len.val > k.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      refine ⟨taken, ?_, fun id _ => by simp [List.drop_eq_nil_of_le ge]⟩
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte]
  termination_by n => n
  decreasing_by omega

/-! ## Draws after a collision, then the search upward -/

theorem id_draws_eq : send.ID_DRAWS = 8#u32 := by unfold send.ID_DRAWS; rfl

/-- `ID_OCTETS`, the keystream `fresh_id` may read: four octets for each of
`ID_DRAWS` draws. -/
theorem id_octets_spec : send.ID_OCTETS = ok 32#u64 := by
  unfold send.ID_OCTETS
  rw [id_draws_eq]
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (U64.mul_spec (x := 4#u64)
    (y := UScalar.cast .U64 8#u32) (by scalar_tac))
  simp only [lift, bind_ok, hp, ok.injEq]
  apply UScalar.eq_of_val_eq
  rw [hpv]
  simp

theorem id_octets_val : (32#u64 : U64).val = 32 := rfl

/-- The redraw loop at draw count `draws`, holding the last draw `id`: the
spec's `drawFrom` over the draws left, or, when all are taken, the eighth
draw. -/
theorem redraw_loop_spec (ids : EntropySpec.Stream)
    (room : ids.pos + 32 ≤ EntropySpec.keystreamLength)
    (taken : Std.Array U64 1024#usize) (t : Nat → Bool)
    (bits : ∀ id, id < 65536 → bitAt taken id = t id) :
    ∀ n (draws : U32) (id : U16) (m : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20),
      8 - draws.val = n → 1 ≤ draws.val → draws.val ≤ 8 →
      EntropyProofs.Inv EntropySpec.Generator.chacha20 () m →
      EntropyProofs.view m = ids.skip (4 * draws.val) →
      id.val = IpSpec.idDraw .chacha20 ids (draws.val - 1) →
      ∃ r, send.redraw_loop m taken draws id = ok r ∧
        match IpSpec.drawFrom (IpSpec.idDraw .chacha20 ids) t (8 - draws.val) draws.val with
        | some (x, k) => r.1.val = x ∧ r.2.1.val = k ∧ r.2.2.1 = true
        | none => r.1.val = IpSpec.idDraw .chacha20 ids 7 ∧ r.2.1.val = 8 ∧ r.2.2.1 = false
  | n, draws, id, m, hn, lo, hi, hm, at_, hid => by
    rw [send.redraw_loop, id_draws_eq]
    by_cases lt : draws < 8#u32
    · have lt' : draws.val < 8 := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨i, m', hr, hiv, hm', at'⟩ := draw16_spec ids draws.val m hm at_ (by omega)
      have hb := bit_spec taken (UScalar.cast .U16 i)
      rw [bits _ (by scalar_tac), hiv] at hb
      obtain ⟨d2, hd2, hdv⟩ := ok_of_spec (U32.add_spec (x := draws) (y := 1#u32) (by scalar_tac))
      simp at hdv
      have fuel : 8 - draws.val = (7 - draws.val) + 1 := by omega
      rw [fuel, IpSpec.drawFrom]
      simp only [lt, ↓reduceIte, hr, lift, bind_ok, hd2]
      by_cases tk : t (IpSpec.idDraw .chacha20 ids draws.val) = true
      · obtain ⟨r, hr2, out⟩ := redraw_loop_spec ids room taken t bits (n - 1) d2
          (UScalar.cast .U16 i) m' (by omega) (by omega) (by omega) hm' (by rw [hdv]; exact at')
          (by rw [hdv, hiv]; rfl)
        rw [hdv, show 8 - (draws.val + 1) = 7 - draws.val by omega] at out
        refine ⟨r, by simp [hb, tk, hr2], ?_⟩
        simp only [tk, ↓reduceIte]
        exact out
      · simp only [Bool.not_eq_true] at tk
        refine ⟨(UScalar.cast .U16 i, d2, true, m'), by simp [hb, tk], ?_⟩
        simp only [tk, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hiv, hdv, trivial⟩
    · have ge : draws.val = 8 := by
        have : ¬ draws.val < 8 := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [lt, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      rw [ge] at hid ⊢
      exact ⟨hid, rfl, rfl⟩
  termination_by n => n
  decreasing_by omega

/-- The search upward from `id` at step `step`: the spec's `freeAfter`. -/
theorem first_free_after_loop_spec (taken : Std.Array U64 1024#usize) (t : Nat → Bool)
    (bits : ∀ id, id < 65536 → bitAt taken id = t id) (id : U16) :
    ∀ n (step : U32), 65536 - step.val = n → 1 ≤ step.val → step.val ≤ 65536 →
      ∃ o, send.first_free_after_loop taken id step = ok o ∧
        o.map (·.val) = IpSpec.freeAfter t id.val (65536 - step.val) step.val
  | n, step, hn, lo, hi => by
    rw [send.first_free_after_loop]
    by_cases lt : step < 65536#u32
    · have lt' : step.val < 65536 := (UScalar.lt_equiv _ _).mp lt
      have sv : (UScalar.cast .U16 step).val = step.val := by rw [cast16_val]; omega
      have nv : (core.num.U16.wrapping_add id (UScalar.cast .U16 step)).val =
          (id.val + step.val) % 65536 := by
        have hsz : UScalar.size UScalarTy.U16 = 65536 := by
          rw [UScalar.size_UScalarTyU16, U16.size_def]; simp [U16.numBits]
        rw [core.num.U16.wrapping_add_val_eq, sv, hsz]
      have hb := bit_spec taken (core.num.U16.wrapping_add id (UScalar.cast .U16 step))
      rw [bits _ (by scalar_tac), nv] at hb
      have fuel : 65536 - step.val = (65535 - step.val) + 1 := by omega
      rw [fuel, IpSpec.freeAfter]
      simp only [lt, ↓reduceIte, lift, bind_ok, hb]
      by_cases tk : t ((id.val + step.val) % 65536) = true
      · obtain ⟨s2, hs2, hsv⟩ := ok_of_spec (U32.add_spec (x := step) (y := 1#u32) (by scalar_tac))
        simp at hsv
        obtain ⟨o, ho, out⟩ := first_free_after_loop_spec taken t bits id (n - 1) s2 (by omega)
          (by omega) (by omega)
        rw [hsv, show 65536 - (step.val + 1) = 65535 - step.val by omega] at out
        refine ⟨o, by simp only [tk, ↓reduceIte, hs2, bind_ok, ho], ?_⟩
        simp only [tk, ↓reduceIte]
        exact out
      · simp only [Bool.not_eq_true] at tk
        refine ⟨some (core.num.U16.wrapping_add id (UScalar.cast .U16 step)), by simp only [tk, Bool.false_eq_true, ↓reduceIte], ?_⟩
        simp only [tk, Bool.false_eq_true, ↓reduceIte, Option.map_some, nv]
    · have ge : step.val = 65536 := by
        have : ¬ step.val < 65536 := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [lt, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      rw [ge]
      rfl
  termination_by n => n
  decreasing_by omega

/-! ## The live Identifications of a tuple

`id_taken_spec` and `taken_ids_spec` are the only facts about `id_taken`
and `taken_ids` that `fresh_id_spec` and everything above it read: a change
to how the engine finds the live Identifications (a count table in place of
the walk over `recent`) changes these two proofs and no other. -/

/-- `id_taken` is true exactly when a live row of the spec's `recent` holds
the tuple and the Identification (`IpSpec.IdTaken`). -/
theorem id_taken_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (source destination : U32) (protocol : U8) (req : IpSpec.Send)
    (hs : req.source = a4 source) (hd : req.destination = a4 destination)
    (hp : req.protocol = protocol.val) (id : U16) :
    send.Ip.id_taken inst s source destination protocol id = ok (IpSpec.IdTaken m req id.val) := by
  obtain ⟨xs, hf, hm, -, -⟩ := rel.recent
  obtain ⟨L, hL, hLv⟩ := recent_life_spec s.config Q S F H
  have tk := idTaken_eq hm rel.now source destination protocol req hs hd hp id.val
  have loop := id_taken_loop_spec s.now hf source destination protocol id L xs.length 0#usize
    (by simp) (by simp)
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hLv, ← tk] at loop
  unfold send.Ip.id_taken
  simp only [hL, bind_ok, loop]

/-- `taken_ids` sets bit `id` exactly when `IpSpec.IdTaken` holds for `id`. -/
theorem taken_ids_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (source destination : U32) (protocol : U8) (req : IpSpec.Send)
    (hs : req.source = a4 source) (hd : req.destination = a4 destination)
    (hp : req.protocol = protocol.val) :
    ∃ taken, send.Ip.taken_ids inst s source destination protocol = ok taken ∧
      ∀ id, id < 65536 → bitAt taken id = IpSpec.IdTaken m req id := by
  obtain ⟨xs, hf, hm, -, -⟩ := rel.recent
  obtain ⟨L, hL, hLv⟩ := recent_life_spec s.config Q S F H
  have tk := idTaken_eq hm rel.now source destination protocol req hs hd hp
  obtain ⟨t, ht, bits⟩ := taken_ids_loop_spec s.now hf source destination protocol L xs.length
    0#usize (Std.Array.repeat 1024#usize 0#u64) (by simp) (by simp)
  refine ⟨t, ?_, fun id lt => ?_⟩
  · unfold send.Ip.taken_ids
    simp only [hL, bind_ok, ht]
  · rw [bits id lt, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, bitAt_zero,
      Bool.false_or, hLv, tk]

/-! ## `fresh_id` -/

/-- RFC 7739 5, the engine's choice (`IpSpec.IdDrawn`), for the translated
engine: under `Rel`, `fresh_id` returns exactly `IpSpec.idChoice` at the
engine's stream and the spec state's live Identifications of the tuple. -/
theorem fresh_id_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (source destination : U32) (protocol : U8) (req : IpSpec.Send)
    (hs : req.source = a4 source) (hd : req.destination = a4 destination)
    (hp : req.protocol = protocol.val)
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ o, send.Ip.fresh_id inst s source destination protocol = ok o ∧
      o.map (fun r => (r.1.val, r.2.val)) =
        IpSpec.idChoice .chacha20 (EntropyProofs.view s.ids) (IpSpec.IdTaken m req) := by
  have tk := id_taken_spec inst bytes s m rel source destination protocol req hs hd hp
  obtain ⟨tm, htm, tbits⟩ := taken_ids_spec inst bytes s m rel source destination protocol req
    hs hd hp
  have hm0 := rel.ids.1
  generalize IpSpec.IdTaken m req = t at tk tbits ⊢
  generalize hids : EntropyProofs.view s.ids = ids at room ⊢
  obtain ⟨first, m1, hr1, hfv, hm1, at1⟩ := draw16_spec ids 0 s.ids hm0
    (by rw [hids, Nat.mul_zero, skip_zero]) (by omega)
  have taken1 := tk (UScalar.cast .U16 first)
  rw [hfv] at taken1
  unfold send.Ip.fresh_id
  simp only [id_octets_spec, EntropyProofs.can_draw_spec, hids, id_octets_val,
    decide_eq_true room, bind_ok, ↓reduceIte, EntropyProofs.clone_spec, hr1]
  unfold IpSpec.idChoice IpSpec.choiceOf
  rw [show (8 : Nat) = 7 + 1 from rfl, IpSpec.drawFrom]
  by_cases hit : t (IpSpec.idDraw .chacha20 ids 0) = true
  · obtain ⟨r, hr, out⟩ := redraw_loop_spec ids room tm t tbits 7 1#u32
      (UScalar.cast .U16 first) m1 rfl (by simp) (by simp) hm1 at1 (by rw [hfv]; rfl)
    rw [show (8 : Nat) - (1#u32 : U32).val = 7 from rfl, show (1#u32 : U32).val = 1 from rfl]
      at out
    rcases r with ⟨rid, rdraws, rfree, rm⟩
    have red : send.redraw m1 tm (UScalar.cast .U16 first) =
        ok ({ id := rid, draws := rdraws, free := rfree }, rm) := by
      simp [send.redraw, hr]
    split at out
    · rename_i x k e
      obtain ⟨o1, o2, o3⟩ := out
      simp only at o1 o2 o3
      refine ⟨some (rid, rdraws), ?_, ?_⟩
      · simp [hit, lift, taken1, htm, red, o3]
      · simp [hit, e, o1, o2]
    · rename_i e
      obtain ⟨o1, o2, o3⟩ := out
      simp only at o1 o2 o3
      obtain ⟨o, ho, oout⟩ := first_free_after_loop_spec tm t tbits rid 65535 1#u32 rfl
        (by simp) (by simp)
      rw [o1, show 65536 - (1#u32 : U32).val = 65535 from rfl,
        show (1#u32 : U32).val = 1 from rfl] at oout
      refine ⟨o.map (fun v => (v, rdraws)), ?_, ?_⟩
      · cases o <;> simp [hit, lift, taken1, htm, red, o3,
          send.first_free_after, ho]
      · simp only [hit, ↓reduceIte, e, ← oout]
        cases o <;> simp [o2]
  · simp only [Bool.not_eq_true] at hit
    refine ⟨some (UScalar.cast .U16 first, 1#u32), ?_, ?_⟩
    · simp [hit, lift, taken1]
    · simp [hit, hfv]

/-- A non-atomic datagram carrying the Identification `fresh_id` chose meets
the engine spec's `IdDrawn` at the engine's stream, with the draws
`fresh_id` counted. -/
theorem fresh_id_drawn {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (source destination : U32) (protocol : U8) (req : IpSpec.Send)
    (hs : req.source = a4 source) (hd : req.destination = a4 destination)
    (hp : req.protocol = protocol.val)
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength)
    {id : U16} {draws : U32}
    (h : send.Ip.fresh_id inst s source destination protocol = ok (some (id, draws)))
    (pkt : List UInt8) (frag : FictionetSpec.Ip.v4DF pkt = false)
    (carried : FictionetSpec.Ip.v4Identification pkt = id.val) :
    IpSpec.IdDrawn .chacha20 (EntropyProofs.view s.ids) m req pkt draws.val := by
  obtain ⟨o, ho, out⟩ := fresh_id_spec inst bytes s m rel source destination protocol req hs hd hp
    room
  have e := h.symm.trans ho
  simp only [ok.injEq] at e
  subst e
  unfold IpSpec.IdDrawn
  rw [frag, carried, ← out]
  rfl

/-- `fresh_id` finds none only when all 65536 Identifications are live for
the tuple in the spec state (`IpSpec.idChoice_none`): the refusal RFC 6864
4.3 forces. -/
theorem fresh_id_none {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (source destination : U32) (protocol : U8) (req : IpSpec.Send)
    (hs : req.source = a4 source) (hd : req.destination = a4 destination)
    (hp : req.protocol = protocol.val)
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength)
    (h : send.Ip.fresh_id inst s source destination protocol = ok none) :
    ∀ id, id < 65536 → IpSpec.IdTaken m req id = true := by
  obtain ⟨o, ho, out⟩ := fresh_id_spec inst bytes s m rel source destination protocol req hs hd hp
    room
  have e := h.symm.trans ho
  simp only [ok.injEq] at e
  subst e
  exact IpSpec.idChoice_none out.symm

/-- Past the stream's room for `ID_DRAWS` draws (its end, 2^70 octets in),
`fresh_id` finds none and draws nothing: the run limit past which a
non-atomic send is refused with the engine as it was. -/
theorem fresh_id_past_end {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (source destination : U32) (protocol : U8)
    (past : ¬ (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    send.Ip.fresh_id inst s source destination protocol = ok none := by
  unfold send.Ip.fresh_id
  simp only [id_octets_spec, EntropyProofs.can_draw_spec, id_octets_val, decide_eq_false past,
    bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- Past the stream's room for `ID_DRAWS` draws, `fresh_id6` finds no
Fragment Identification and draws nothing, as `fresh_id` does: an IPv6 send
or ICMPv6 message that needs fragments is refused there with the engine as
it was. -/
theorem fresh_id6_past_end {Q S F H : Usize} (s : engine.Ip B Q S F H) (source destination : U128)
    (past : ¬ (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    send6.Ip.fresh_id6 s source destination = ok none := by
  unfold send6.Ip.fresh_id6
  simp only [id_octets_spec, EntropyProofs.can_draw_spec, id_octets_val, decide_eq_false past,
    bind_ok, Bool.false_eq_true, ↓reduceIte]

/-! ## The stream after the datagram goes out -/

/-- `skip_ids` from count `k`: the stream moves on by four octets per draw
left. -/
theorem skip_ids_loop_spec {Q S F H : Usize} (draws : U32) :
    ∀ n (k : U32) (s : engine.Ip B Q S F H), draws.val - k.val = n → k.val ≤ draws.val →
      EntropyProofs.Inv EntropySpec.Generator.chacha20 () s.ids →
      (EntropyProofs.view s.ids).pos + 4 * (draws.val - k.val) ≤ EntropySpec.keystreamLength →
      ∃ ids', send.Ip.skip_ids_loop s draws k = ok { s with ids := ids' } ∧
        EntropyProofs.Inv EntropySpec.Generator.chacha20 () ids' ∧
        EntropyProofs.view ids' = (EntropyProofs.view s.ids).skip (4 * (draws.val - k.val))
  | n, k, s, hn, hk, hm, room => by
    rw [send.Ip.skip_ids_loop]
    by_cases lt : k < draws
    · have lt' : k.val < draws.val := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨i, m', hr, -, hm', at'⟩ := draw_spec s.ids hm (by omega)
      obtain ⟨k2, hk2, hkv⟩ := ok_of_spec (U32.add_spec (x := k) (y := 1#u32) (by scalar_tac))
      simp at hkv
      obtain ⟨ids', h', hi', hv'⟩ := skip_ids_loop_spec draws (n - 1) k2 { s with ids := m' }
        (by omega) (by omega) hm' (by simp only; rw [at', EntropyFacts.pos_skip]; omega)
      refine ⟨ids', ?_, hi', ?_⟩
      · simp [lt, hr, hk2, h']
      · simp only at hv'
        rw [hv', at', EntropySpec.Stream.skip_skip, hkv]
        congr 1
        omega
    · have ge : k.val = draws.val := by
        have : ¬ k.val < draws.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      refine ⟨s.ids, by simp only [lt, ↓reduceIte], hm, ?_⟩
      rw [ge, Nat.sub_self, Nat.mul_zero, skip_zero]

/-- Once a datagram that took `draws` draws goes out, the stream is the one
before advanced by `4 * draws` octets: the next send draws after them. -/
theorem skip_ids_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (draws : U32)
    (hm : EntropyProofs.Inv EntropySpec.Generator.chacha20 () s.ids)
    (room : (EntropyProofs.view s.ids).pos + 4 * draws.val ≤ EntropySpec.keystreamLength) :
    ∃ ids', send.Ip.skip_ids inst s draws = ok { s with ids := ids' } ∧
      EntropyProofs.Inv EntropySpec.Generator.chacha20 () ids' ∧
      EntropyProofs.view ids' = (EntropyProofs.view s.ids).skip (4 * draws.val) := by
  have h := skip_ids_loop_spec draws draws.val 0#u32 s (by simp) (by simp) hm (by simpa using room)
  simpa using h

end IpRust
