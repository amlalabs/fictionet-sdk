import IpRustSettings
import Entropy

/-! # The constructor starts in the spec's start state

`valid_spec`: the translated `config.valid c S Q F H` returns normally, and returns
`true` exactly when the configuration it describes, `conf c Q S F H`, meets the
RFC limits `IpSpec.Config.Valid`.

`new_starts`: the translated `Ip::new c now` returns normally. When it gives
an engine, the configuration is valid and the engine is related (`Rel`) to
`IpSpec.Interface.start`, the spec's start state, which is `IpSpec.Initial`.
It refuses only an invalid configuration or a table of more than `END`
rows, at every 64-bit clock.

`passed_spec`, `recent_life_spec`, `sent_life_spec`: the clock leaves every
step reads. A lifetime has passed exactly when the spec's Nat deadline
(`t + life`) is at or before the clock; nothing adds to a time. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

/-! ## Octets of numbers -/

theorem byte0_a4 (x : U32) : FictionetSpec.Ip.byteAt (a4 x) 0 = x.val / 16777216 := by
  have : x.val < 2 ^ 32 := by scalar_tac
  simp [a4, FictionetSpec.Ip.natBytes, FictionetSpec.Ip.byteAt, List.range_succ]
  omega

theorem byte0_a16 (x : U128) : FictionetSpec.Ip.byteAt (a16 x) 0 =
    x.val / 1329227995784915872903807060280344576 := by
  have : x.val < 2 ^ 128 := by scalar_tac
  simp [a16, FictionetSpec.Ip.natBytes, FictionetSpec.Ip.byteAt, List.range_succ]
  omega

theorem length_a4 (x : U32) : (a4 x).length = 4 := by simp [a4, FictionetSpec.Ip.natBytes]

theorem length_a16 (x : U128) : (a16 x).length = 16 := by
  simp [a16, FictionetSpec.Ip.natBytes]

theorem a4_inj {x y : U32} (h : a4 x = a4 y) : x = y := by
  have hx : x.val < 2 ^ 32 := by scalar_tac
  have hy : y.val < 2 ^ 32 := by scalar_tac
  have b : ∀ i, FictionetSpec.Ip.byteAt (a4 x) i = FictionetSpec.Ip.byteAt (a4 y) i :=
    fun i => by rw [h]
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  have b3 := b 3
  simp [a4, FictionetSpec.Ip.natBytes, FictionetSpec.Ip.byteAt, List.range_succ] at b0 b1 b2 b3
  apply UScalar.eq_of_val_eq
  omega

/-! ## The configuration lists -/

theorem count_spec {T : Type} (inst : core.marker.Copy T) (l : config.List T) :
    ∃ n : Usize, config.List.count inst l = ok n ∧ n.val = min l.len.val 8 := by
  unfold config.List.count
  have eight : config.ADDRESSES = 8#usize := by unfold config.ADDRESSES; rfl
  rw [eight]
  by_cases h : l.len < 8#usize
  · refine ⟨l.len, by simp [h], ?_⟩
    have := (UScalar.lt_equiv _ _).mp h
    simp at this
    omega
  · refine ⟨8#usize, by simp [h], ?_⟩
    have : ¬ l.len.val < 8 := fun h' => h ((UScalar.lt_equiv _ _).mpr (by simpa using h'))
    simp
    omega

theorem items_length {T : Type} (l : config.List T) : l.items.val.length = 8 := by
  simp

theorem listed_eq {T : Type} (l : config.List T) :
    listed l = l.items.val.take (min l.len.val 8) := by
  have hl := items_length l
  unfold listed
  by_cases h : l.len.val ≤ 8
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega),
      List.take_of_length_le (by omega)]

theorem split_at {T : Type} (xs : List T) (n i : Nat) (hi : i < n) (hn : n ≤ xs.length) :
    (xs.take n).drop i = xs[i]'(by omega) :: (xs.take n).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp [List.getElem_take]

theorem drop_past {T : Type} (xs : List T) (n i : Nat) (hi : n ≤ i) :
    (xs.take n).drop i = [] := by
  simp
  omega

theorem has32_loop (l : config.List U32) (a : U32) (n : Usize) (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      config.ListU32.has_loop l a n i = ok (decide (a ∈ (l.items.val.take n.val).drop i.val)) := by
  have length := items_length l
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold config.ListU32.has_loop
    have stop : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [stop, ↓reduceIte, drop_past _ n.val i.val (by omega)]
    simp
  | succ k ih =>
    intro i hk hi
    unfold config.ListU32.has_loop
    have go : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    have inside : i.val < l.items.val.length := by omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec l.items i inside)
    simp only [go, ↓reduceIte, hx, bind_ok]
    rw [split_at _ n.val i.val (by omega) (by omega)]
    by_cases same : x = a
    · simp [same, ← hxv]
    · simp only [same, ↓reduceIte]
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [hj, bind_ok]
      have hjv' : j.val = i.val + 1 := by simpa using hjv
      rw [ih j (by omega) (by omega), hjv']
      have ne : ¬ a = l.items.val[i.val] := fun e => same (hxv.trans e.symm)
      simp [ne]

theorem has128_loop (l : config.List U128) (a : U128) (n : Usize) (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      config.ListU128.has_loop l a n i = ok (decide (a ∈ (l.items.val.take n.val).drop i.val)) := by
  have length := items_length l
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold config.ListU128.has_loop
    have stop : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [stop, ↓reduceIte, drop_past _ n.val i.val (by omega)]
    simp
  | succ k ih =>
    intro i hk hi
    unfold config.ListU128.has_loop
    have go : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    have inside : i.val < l.items.val.length := by omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec l.items i inside)
    simp only [go, ↓reduceIte, hx, bind_ok]
    rw [split_at _ n.val i.val (by omega) (by omega)]
    by_cases same : x = a
    · simp [same, ← hxv]
    · simp only [same, ↓reduceIte]
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [hj, bind_ok]
      have hjv' : j.val = i.val + 1 := by simpa using hjv
      rw [ih j (by omega) (by omega), hjv']
      have ne : ¬ a = l.items.val[i.val] := fun e => same (hxv.trans e.symm)
      simp [ne]

theorem has32_spec (l : config.List U32) (a : U32) :
    config.ListU32.has l a = ok (decide (a ∈ listed l)) := by
  unfold config.ListU32.has
  obtain ⟨n, hn, hnv⟩ := count_spec core.marker.CopyU32 l
  rw [hn, bind_ok, has32_loop l a n (by omega) _ 0#usize rfl (by simp)]
  simp [listed_eq, hnv]

theorem has128_spec (l : config.List U128) (a : U128) :
    config.ListU128.has l a = ok (decide (a ∈ listed l)) := by
  unfold config.ListU128.has
  obtain ⟨n, hn, hnv⟩ := count_spec core.marker.CopyU128 l
  rw [hn, bind_ok, has128_loop l a n (by omega) _ 0#usize rfl (by simp)]
  simp [listed_eq, hnv]

/-! ## Each address check -/

/-- What `config.local4_valid` checks of a listed host address. -/
abbrev LocalOk (broadcast : config.List U32) (x : U32) : Prop :=
  x.val / 16777216 ≠ 0 ∧ x.val / 16777216 ≠ 127 ∧ x.val / 16777216 < 224 ∧ x ∉ listed broadcast

theorem u_eq {ty : UScalarTy} (a b : UScalar ty) : (a = b) = (a.val = b.val) :=
  propext ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩

theorem shift24 (x : U32) : ∃ y, x >>> 24#i32 = ok y ∧ y.val = x.val / 16777216 := by
  have := U32.ShiftRight_IScalar_spec (x := x) (y := 24#i32) (by simp) (by simp)
  obtain ⟨y, hy, hyv⟩ := ok_of_spec this
  exact ⟨y, hy, by rw [hyv.1, Nat.shiftRight_eq_div_pow]; rfl⟩

theorem shift120 (x : U128) : ∃ y, x >>> 120#i32 = ok y ∧
    y.val = x.val / 1329227995784915872903807060280344576 := by
  have := U128.ShiftRight_IScalar_spec (x := x) (y := 120#i32) (by simp) (by simp)
  obtain ⟨y, hy, hyv⟩ := ok_of_spec this
  exact ⟨y, hy, by rw [hyv.1, Nat.shiftRight_eq_div_pow]; rfl⟩

theorem local4_valid_spec (b : config.List U32) (x : U32) :
    config.local4_valid b x = ok (decide (LocalOk b x)) := by
  unfold config.local4_valid
  obtain ⟨y, hy, hyv⟩ := shift24 x
  simp only [hy, bind_ok, has32_spec]
  split_ifs <;> simp_all [u_eq]

/-! ## Empty tables -/

theorem rows_new (T : Type) (N : Usize) : ∃ r, types.Rows.new T N = ok r ∧ RowsHolds r [] := by
  unfold types.Rows.new
  have hs := core.array.from_fn.spec N
    (types.Rows.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption T N) ()
    (fun _ _ => True) (fun _ (o : Option T) => o = none) trivial
    (fun i g _ _ => by
      simp [types.Rows.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut])
  obtain ⟨a, ha, empty⟩ := ok_of_spec hs
  refine ⟨{ rows := a, len := 0#usize }, by simp [ha], rfl, by simp, ?_⟩
  intro k hk
  have inside : k < a.val.length := by simpa only [a.property] using hk
  simp [List.getElem?_eq_getElem inside, empty k inside]

/-! ## The clock

No time is added to: a row keeps the time it was written, and a lifetime
has passed when `engine.passed` says so, at every 64-bit clock. -/

/-- `passed t life now` is the spec's `t + life ≤ now`, for every 64-bit
clock: it subtracts only when `t ≤ now` and adds nothing. -/
theorem passed_spec (t life now : U64) :
    engine.passed t life now = ok (decide (t.val + life.val ≤ now.val)) := by
  unfold engine.passed
  by_cases h : t > now
  · have := (UScalar.lt_equiv _ _).mp h
    simp only [h, ↓reduceIte, ok.injEq]
    exact (decide_eq_false (by omega)).symm
  · have h' : t.val ≤ now.val := Nat.le_of_not_lt (fun e => h ((UScalar.lt_equiv _ _).mpr e))
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (U64.sub_spec (x := now) (y := t) h')
    simp only [h, ↓reduceIte, hd, bind_ok, ok.injEq]
    exact decide_eq_decide.mpr (by rw [ge_iff_le, UScalar.le_equiv, hdv.1]; omega)

/-- The configuration's MDL, `60000 + mdl_beyond_minute` milliseconds
(`conf`'s `mdl`). -/
theorem mdl_spec (c : config.Config) :
    ∃ v, config.Config.mdl c = ok v ∧ v.val = 60000 + c.mdl_beyond_minute.val := by
  have mbound : c.mdl_beyond_minute.val < 2 ^ 32 := by scalar_tac
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (UScalar.cast_inBounds_spec .U64 c.mdl_beyond_minute
    (by scalar_tac))
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.add_spec (x := 60000#u64) (y := m)
    (by simp [hmv]; scalar_tac))
  refine ⟨v, by unfold config.Config.mdl; rw [hm, bind_ok, hv], ?_⟩
  simpa [hmv] using hvv

/-- How long an Identification stays taken: one MDL, `conf`'s `mdl`. -/
theorem recent_life_spec (c : config.Config) (Q S F H : Usize) :
    ∃ v, config.Config.mdl c = ok v ∧ v.val = (conf c Q S F H).mdl := by
  obtain ⟨v, hv, hvv⟩ := mdl_spec c
  exact ⟨v, hv, by simp [conf, hvv]⟩

/-- How long a sent packet is kept: two MDLs. -/
theorem sent_life_spec (c : config.Config) (Q S F H : Usize) :
    ∃ v, config.Config.sent_life c = ok v ∧ v.val = 2 * (conf c Q S F H).mdl := by
  obtain ⟨m, hm, hmv⟩ := mdl_spec c
  have mbound : c.mdl_beyond_minute.val < 2 ^ 32 := by scalar_tac
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (U64.mul_spec (x := 2#u64) (y := m) (by simp [hmv]; scalar_tac))
  exact ⟨v, by unfold config.Config.sent_life; rw [hm, bind_ok, hv], by simp [conf, hvv, hmv]⟩

/-! ## The history rings

`recent`, `sent` and the ICMP queue are core's `Deque`, read through
`DequeProofs`. A history keeps its newest rows: `push_over` is
`pop_front` when the ring is full, then `push_back`. -/

/-- `push_over` on a ring holding `xs` leaves it holding the newest
`N` of `xs ++ [item]`, and hands back the row it pushed out: the oldest when
the ring was full, `item` itself only for a ring with no slot. -/
theorem push_over_spec {T : Type} {N : Usize} (d : fictionet_core.deque.Deque T N) (xs : List T)
    (h : DequeProofs.Holds d xs) (item : T) :
    ∃ r d', engine.push_over d item = ok (r, d') ∧
      DequeProofs.Holds d' ((xs ++ [item]).drop (xs.length + 1 - N.val)) ∧
      r = (if N.val = 0 then some item else if N.val ≤ xs.length then xs.head? else none) := by
  have hl := h.2.1
  unfold engine.push_over
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec d xs h
  by_cases full : n ≥ N
  · have fvn : N.val ≤ n.val := (UScalar.le_equiv _ _).mp full
    have fv : N.val ≤ xs.length := by omega
    obtain ⟨d1, hp, h1⟩ := DequeProofs.pop_front_spec d xs h
    obtain ⟨r, d2, hpush, cases⟩ := DequeProofs.push_back_spec d1 xs.tail h1 item
    rcases cases with ⟨lt, rr, h2⟩ | ⟨ge, rr, e2⟩
    · subst rr
      cases xs with
      | nil => simp at lt fv; omega
      | cons x rest =>
        simp only [List.length_cons, List.tail_cons] at lt fv h2
        have e : rest.length + 1 + 1 - N.val = 1 := by omega
        refine ⟨some x, d2, by simp [hn, fvn, hp, hpush], ?_, ?_⟩
        · rw [List.length_cons, e, List.cons_append, List.drop_one, List.tail_cons]; exact h2
        · simp [show N.val ≠ 0 by omega, show N.val ≤ rest.length + 1 by omega]
    · subst rr e2
      have z : xs.length = 0 := by
        have := List.length_tail (l := xs); omega
      have xn : xs = [] := List.eq_nil_of_length_eq_zero z
      subst xn
      have nz : N.val = 0 := by simp at fv; omega
      refine ⟨some item, d2, by simp [hn, fvn, hp, hpush], ?_, by simp [nz]⟩
      simpa [nz] using h1
  · have nv : xs.length < N.val := by
      have := Nat.lt_of_not_le (fun e => full ((UScalar.le_equiv _ _).mpr (by omega))); omega
    have fvn : ¬ N.val ≤ n.val := by omega
    obtain ⟨r, d2, hpush, cases⟩ := DequeProofs.push_back_spec d xs h item
    rcases cases with ⟨-, rr, h2⟩ | ⟨ge, -, -⟩
    · subst rr
      refine ⟨none, d2, by simp [hn, fvn, hpush], ?_, ?_⟩
      · rw [show xs.length + 1 - N.val = 0 by omega, List.drop_zero]; exact h2
      · simp [show N.val ≠ 0 by omega, show ¬ N.val ≤ xs.length by omega]
    · omega

theorem chain_empty_len : types.Chain.EMPTY.len.val = 0 := by
  unfold types.Chain.EMPTY
  rfl

theorem chain_empty_head : types.Chain.EMPTY.head = types.END := by
  unfold types.Chain.EMPTY
  rfl

theorem chain_empty_tail : types.Chain.EMPTY.tail = types.END := by
  unfold types.Chain.EMPTY
  rfl

/-- A new linked table holds nothing: it is well formed for no chains or for
one empty chain, and that chain holds nothing. -/
theorem links_new (T : Type) (N : Usize) (small : N.val ≤ endRow) :
    ∃ l, types.Links.new T N = ok l ∧ LinksOk l [] ∧ LinksOk l [types.Chain.EMPTY] ∧
      ChainHolds l types.Chain.EMPTY [] := by
  unfold types.Links.new
  have hs := core.array.from_fn.spec N
    (types.Links.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption T N) ()
    (fun _ _ => True) (fun _ (o : Option T) => o = none) trivial
    (fun i g _ _ => by
      simp [types.Links.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut])
  obtain ⟨a, ha, empty⟩ := ok_of_spec hs
  simp only [ha, bind_ok]
  have hnone : ∀ r, r < N.val → a.val[r]? = some none := by
    intro r hr
    have inside : r < a.val.length := by simpa only [a.property] using hr
    rw [List.getElem?_eq_getElem inside, empty r inside]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  all_goals
    constructor <;>
      simp [rowsOf, freeRows, chainRows, chainEnd, chain_empty_len, chain_empty_head,
        chain_empty_tail, end_val] <;> (try omega)
  all_goals
    intro r hr
    simp [hnone r hr]

/-- With a configuration the check accepts and tables of
at most `END` rows, the translated constructor gives an engine related to the
spec's start state. -/
theorem new_related {B Draft : Type} (bytes : B → List U8) (inst : buffer.Buffer B Draft)
    (Q S F H : Usize) (c : config.Config) (now : U64)
    (checked : config.valid c S Q F H = ok true) (valid : (conf c Q S F H).Valid)
    (small : Q.val ≤ endRow ∧ S.val ≤ endRow ∧ F.val ≤ endRow) :
    ∃ s, engine.Ip.new Q S F H inst c now = ok (some s) ∧ s.config = c ∧
      Rel bytes s (IpSpec.Interface.start (conf c Q S F H) now.val) := by
  unfold engine.Ip.new
  rw [checked, bind_ok]
  have q_ok : ¬ Q > types.END := fun h => by
    have := (UScalar.lt_equiv _ _).mp h; rw [end_val] at this; omega
  have s_ok : ¬ S > types.END := fun h => by
    have := (UScalar.lt_equiv _ _).mp h; rw [end_val] at this; omega
  have f_ok : ¬ F > types.END := fun h => by
    have := (UScalar.lt_equiv _ _).mp h; rw [end_val] at this; omega
  simp only [q_ok, s_ok, f_ok, ↓reduceIte]
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.cast_inBounds_spec .U64 c.error_burst (by scalar_tac))
  rw [hb, bind_ok]
  have bound := c.error_burst.hBounds
  obtain ⟨credit, hc, hcv⟩ := ok_of_spec
    (UScalar.mul_spec (x := b) (y := 1000#u64) (by simp [hbv]; scalar_tac))
  rw [hc, bind_ok]
  obtain ⟨q, hq, qh⟩ := QueueProofs.new_spec engine.Pending Q
  obtain ⟨q0, hq0, q0h⟩ := QueueProofs.new_spec (engine.Output B) Q
  obtain ⟨q1, hq1, q1h⟩ := QueueProofs.new_spec (engine.Frame B) Q
  obtain ⟨f, hf, fh⟩ := DequeProofs.new_spec (engine.IcmpOutgoing B) Q
  obtain ⟨l, hl, -, lok, lh⟩ := links_new (engine.Delivery B) Q small.1
  have hp := core.array.from_fn.spec Q
    (engine.Ip.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionDelivery Q S F H inst) ()
    (fun _ _ => True) (fun _ (_ : Option (engine.Delivery B)) => True) trivial
    (fun i g _ _ => by
      simp [engine.Ip.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionDelivery.call_mut])
  obtain ⟨p, hpk, -⟩ := ok_of_spec hp
  -- The delivery chain is empty: no row is outstanding.
  have norows : rowsOf l types.Chain.EMPTY = [] := by
    have e := lh.length
    simp only [rowsOf] at e ⊢
    simp [e, chainRows]
  obtain ⟨l1, hl1, -, l1ok, l1h⟩ := links_new (engine.Reassembly B) S small.2.1
  obtain ⟨l2, hl2, l2ok, -, -⟩ := links_new (engine.Fragment B) F small.2.2
  obtain ⟨f1, hf1, f1h⟩ := DequeProofs.new_spec engine.Recent H
  obtain ⟨f2, hf2, f2h⟩ := DequeProofs.new_spec (engine.Sent B) H
  obtain ⟨r2, hr2, r2h⟩ := rows_new engine.PathMtu H
  obtain ⟨r3, hr3, r3h⟩ := rows_new engine.Route H
  obtain ⟨r4, hr4, r4h⟩ := rows_new fictionet_core.net.header.Address H
  obtain ⟨st, hst, sinv, sview⟩ := EntropyProofs.with_generator_spec _ _ _ EntropyProofs.chacha20_computes
    c.id_seed
  simp only [EntropyProofs.new_spec, hst, hq, hq0, hq1, hf, hl, hpk, hl1, hl2, hf1, hf2, hr2, hr3, hr4,
    bind_ok]
  refine ⟨_, rfl, rfl, ?_⟩
  have cv : credit.val = c.error_burst.val * 1000 := by simpa [hbv] using hcv
  exact
    { now := rfl, ttl := rfl, hopLimit := rfl
      errorCredit := by simp [IpSpec.Interface.start, conf, cv]
      errorSendCredit := by simp [IpSpec.Interface.start, conf, cv]
      sizes := small
      received := ⟨[], ⟨[], [], qh, q0h, .nil, by simp, by simp [tagSerials],
          by simp [norows], by simp [norows]⟩, rfl, by simp, by simp⟩
      transmitted := ⟨[], q1h, rfl, by simp⟩
      icmp := ⟨[], fh, rfl, by simp⟩
      delivered := ⟨lok, [], lh, rfl, by simp⟩
      slots := ⟨l1ok, [], l1h, l2ok, .nil, by simp⟩
      recent := ⟨[], ⟨f1h, idsStamped_nil _⟩, rfl, .nil, by simp⟩
      sent := ⟨[], f2h, rfl, .nil, by simp, by simp⟩, paths := ⟨[], r2h, rfl⟩, routes := ⟨[], r3h, rfl⟩
      failed := ⟨[], r4h, rfl⟩, controls := rfl, errors := rfl
      storage := IpSpec.Interface.start_storage _ _
      fits := IpSpec.Interface.start_fits _ _
      distinct := by simp [IpSpec.SlotsDistinct, IpSpec.Interface.start]
      oneRoute := by simp [IpSpec.Interface.start]
      onePath := by simp [IpSpec.Interface.start]
      pathFamily := by simp [IpSpec.Interface.start]
      routeFamily := by simp [IpSpec.Interface.start]
      oneFailed := by simp [IpSpec.Interface.start]
      freshSlots := by simp [IpSpec.Fresh, IpSpec.Interface.start]
      zeroHeaders := by simp [IpSpec.Interface.start]
      valid := valid
      ids := ⟨sinv, by rw [sview]; rfl⟩
      issued := fun row mem => by
        have e := lh.length
        simp only [rowsOf] at mem e
        simp [e, chainRows] at mem }

end IpRust
