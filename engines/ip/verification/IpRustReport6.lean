import IpRustReport

/-! # The ICMPv6 error a report raises

The IPv6 half of `IpRustReport.lean`: an IPv6 report (`engine.Report` with
`ipv6 = true`) goes out through `error_action`, which checks the
configuration and the rate limit, picks a source, and queues one message
(`IpSpec.ErrorAction`, RFC 4443 2.2 and 2.4).

* `be128_spec`: sixteen octets read most significant first are the address
  whose octets they are.
* `error_source6_spec`: the source `error_source` picks for an IPv6 report
  is one `ErrorSource` permits, none exactly when there is none (RFC 4443
  2.2).
* `error_goes6_spec`: what `error_goes` charges for an IPv6 report, for
  any credit, with no premise on the state.
* `error_action6_run`: on a ring with room, with credit and storage to
  spare, `error_action` queues `ErrorAction.send`'s message, charges it and
  debits the credit by 1000; the rest of the state is unchanged. For
  callers outside `Rel` (the tick's loop).
* `error_action6_spec`: under `Rel`, `error_action` is `ErrorAction`;
  `error_goes` with the state's credit is the octets that effect charges,
  none exactly when it charges nothing; when the result fits, `Rel` holds
  after. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

/-! ## Sixteen octets -/

/-- Two lists of sixteen octets with the same octet at every position are
equal. -/
theorem eq_of_byteAt16 (a b : List UInt8) (ha : a.length = 16) (hb : b.length = 16)
    (h : ∀ j, j < 16 → byteAt a j = byteAt b j) : a = b := by
  apply List.ext_getElem (by rw [ha, hb])
  intro j ja jb
  have e := h j (by omega)
  simp only [byteAt, List.getElem?_eq_getElem ja, List.getElem?_eq_getElem jb, Option.map_some,
    Option.getD_some] at e
  exact UInt8.toNat_inj.mp e

/-- `be128` reads the sixteen octets at `i` most significant first: the
address they are the octets of. -/
theorem be128_spec (p : Slice U8) (i : Usize) (hi : i.val ≤ 52)
    (len : i.val + 16 ≤ p.val.length) :
    ∃ x, wire.be128 p i = ok x ∧ a16 x = FictionetSpec.Ip.slice (octets p.val) i.val 16 := by
  have b : ∀ k, byteAt (octets p.val) k < 256 := fun k => by
    unfold byteAt; cases (octets p.val)[k]? <;> simp; exact UInt8.toNat_lt _
  obtain ⟨w0, h0, v0⟩ := ok_of_spec (be32_val p i (by omega))
  obtain ⟨i4, hi4, vi4⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 4#usize) (by scalar_tac))
  obtain ⟨w1, h1, v1⟩ := ok_of_spec (be32_val p i4 (by simp at vi4; omega))
  obtain ⟨i8, hi8, vi8⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 8#usize) (by scalar_tac))
  obtain ⟨w2, h2, v2⟩ := ok_of_spec (be32_val p i8 (by simp at vi8; omega))
  obtain ⟨i12, hi12, vi12⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 12#usize) (by scalar_tac))
  obtain ⟨w3, h3, v3⟩ := ok_of_spec (be32_val p i12 (by simp at vi12; omega))
  have w0b : w0.val < 2 ^ 32 := by scalar_tac
  have w1b : w1.val < 2 ^ 32 := by scalar_tac
  have w2b : w2.val < 2 ^ 32 := by scalar_tac
  have w3b : w3.val < 2 ^ 32 := by scalar_tac
  obtain ⟨s0, hs0, vs0⟩ := ok_of_spec (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 w0)
    (y := 32#i32) (by decide) (by decide))
  obtain ⟨s2, hs2, vs2⟩ := ok_of_spec (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 w2)
    (y := 32#i32) (by decide) (by decide))
  have t32 : (32#i32).toNat = 32 := by decide
  have t64 : (64#i32).toNat = 64 := by decide
  have size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  have s0v : s0.val = w0.val * 2 ^ 32 := by
    rw [vs0.1, U32.cast_U64_val_eq, t32, Nat.shiftLeft_eq, size64]
    exact Nat.mod_eq_of_lt (by omega)
  have s2v : s2.val = w2.val * 2 ^ 32 := by
    rw [vs2.1, U32.cast_U64_val_eq, t32, Nat.shiftLeft_eq, size64]
    exact Nat.mod_eq_of_lt (by omega)
  have highv : (s0 ||| UScalar.cast .U64 w1).val = w0.val * 2 ^ 32 + w1.val := by
    rw [UScalar.val_or, s0v, U32.cast_U64_val_eq]
    have e := shift_or w0.val w1.val 32 w1b
    rwa [Nat.shiftLeft_eq] at e
  have lowv : (s2 ||| UScalar.cast .U64 w3).val = w2.val * 2 ^ 32 + w3.val := by
    rw [UScalar.val_or, s2v, U32.cast_U64_val_eq]
    have e := shift_or w2.val w3.val 32 w3b
    rwa [Nat.shiftLeft_eq] at e
  obtain ⟨t, ht, vt⟩ := ok_of_spec (U128.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U128 (s0 ||| UScalar.cast .U64 w1)) (y := 64#i32) (by decide) (by decide))
  have tv : t.val = (w0.val * 2 ^ 32 + w1.val) * 2 ^ 64 := by
    rw [vt.1, U64.cast_U128_val_eq, highv, t64, Nat.shiftLeft_eq, size128]
    exact Nat.mod_eq_of_lt (by omega)
  let x : U128 := t ||| UScalar.cast .U128 (s2 ||| UScalar.cast .U64 w3)
  have xv : x.val = w0.val * 2 ^ 96 + w1.val * 2 ^ 64 + w2.val * 2 ^ 32 + w3.val := by
    simp only [x]
    rw [UScalar.val_or, tv, U64.cast_U128_val_eq, lowv,
      show (w0.val * 2 ^ 32 + w1.val) * 2 ^ 64 = (w0.val * 2 ^ 32 + w1.val) <<< 64 from
        (Nat.shiftLeft_eq _ _).symm, shift_or _ _ _ (by omega)]
    ring
  refine ⟨x, ?_, ?_⟩
  · unfold wire.be128
    simp only [h0, hi4, h1, hi8, h2, hi12, h3, hs0, hs2, ht, lift, bind_ok]
    rfl
  · have v48 : (4#usize).val = 4 ∧ (8#usize).val = 8 ∧ (12#usize).val = 12 := ⟨rfl, rfl, rfl⟩
    rw [v48.1] at vi4; rw [v48.2.1] at vi8; rw [v48.2.2] at vi12
    have olen : (octets p.val).length = p.val.length := octets_length _
    apply eq_of_byteAt16 _ _ (length_a16 x) (by simp [FictionetSpec.Ip.slice]; omega)
    intro j hj
    have sl : byteAt (FictionetSpec.Ip.slice (octets p.val) i.val 16) j =
        byteAt (octets p.val) (i.val + j) := by
      simp [byteAt, FictionetSpec.Ip.slice, hj, List.getElem?_drop]
    rw [sl, a16, byteAt_natBytes 16 x.val j hj, xv]
    rw [vi4] at v1; rw [vi8] at v2; rw [vi12] at v3
    simp only [Nat.add_assoc, Nat.reduceAdd] at v1 v2 v3
    have := b i.val; have := b (i.val + 1); have := b (i.val + 2); have := b (i.val + 3)
    have := b (i.val + 4); have := b (i.val + 5); have := b (i.val + 6); have := b (i.val + 7)
    have := b (i.val + 8); have := b (i.val + 9); have := b (i.val + 10); have := b (i.val + 11)
    have := b (i.val + 12); have := b (i.val + 13); have := b (i.val + 14)
    have := b (i.val + 15)
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
        j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases js with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp only [Nat.add_zero, Nat.reduceSub, Nat.reducePow] <;> omega


/-! ## The source -/

/-- The scan of `first_source6` from position `i`: the first listed own
address that can be a source (`Usable`), or none when none from `i` can. -/
theorem first_source6_loop_spec (l a : config.List U128) (n : Usize) (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      ∃ o, config.first_source6_loop l a n i = ok o ∧
        match o with
        | some x => x ∈ (l.items.val.take n.val).drop i.val ∧ Usable a x
        | none => ∀ x ∈ (l.items.val.take n.val).drop i.val, ¬ Usable a x := by
  have length := items_length l
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold config.first_source6_loop
    have stop : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [stop, ↓reduceIte, drop_past _ n.val i.val (by omega)]
    exact ⟨none, rfl, by simp⟩
  | succ k ih =>
    intro i hk hi
    unfold config.first_source6_loop
    have go : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    have inside : i.val < l.items.val.length := by omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec l.items i inside)
    simp only [go, ↓reduceIte, hx, bind_ok, usable_spec]
    rw [split_at _ n.val i.val (by omega) (by omega), ← hxv]
    by_cases good : Usable a x
    · simp only [decide_eq_true good, ↓reduceIte]
      exact ⟨some x, rfl, List.mem_cons_self .., good⟩
    · simp only [decide_eq_false good, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [hj, bind_ok]
      have hjv' : j.val = i.val + 1 := by simpa using hjv
      obtain ⟨o, ho, out⟩ := ih j (by omega) (by omega)
      rw [hjv'] at out
      refine ⟨o, ho, ?_⟩
      cases o with
      | some y => exact ⟨List.mem_cons_of_mem _ out.1, out.2⟩
      | none =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact good
        · exact out y hy

/-- `first_source6`: the first own address that can be a source, or none
when no own address can. -/
theorem first_source6_spec (c : config.Config) :
    ∃ o, config.first_source6 c = ok o ∧
      match o with
      | some x => x ∈ listed c.own6 ∧ Usable c.anycast6 x
      | none => ∀ x ∈ listed c.own6, ¬ Usable c.anycast6 x := by
  obtain ⟨n, hn, hnv⟩ := count_spec core.marker.CopyU128 c.own6
  obtain ⟨o, ho, out⟩ := first_source6_loop_spec c.own6 c.anycast6 n (by omega) _ 0#usize rfl
    (by simp)
  refine ⟨o, by unfold config.first_source6; rw [hn, bind_ok, ho], ?_⟩
  have hl : listed c.own6 = c.own6.items.val.take n.val := by rw [listed_eq, hnv]
  cases o with
  | some x => rw [hl]; simpa using out
  | none => rw [hl]; simpa using out

/-- An address of the host's own list, read as the spec reads it. -/
theorem own6_listed (c : config.Config) (Q S F H : Usize) (x : U128) :
    (conf c Q S F H).own6 (a16 x) = true ↔ x ∈ listed c.own6 := by
  simp only [conf, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨y, m, e⟩ => by rw [a16_inj e]; exact m, fun m => ⟨x, m, rfl⟩⟩

theorem anycast6_listed (c : config.Config) (Q S F H : Usize) (x : U128) :
    (conf c Q S F H).anycast6 (a16 x) = true ↔ x ∈ listed c.anycast6 := by
  simp only [conf, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨y, m, e⟩ => by rw [a16_inj e]; exact m, fun m => ⟨x, m, rfl⟩⟩

/-- RFC 4443 2.2: the address `a16 x` can be the source of an ICMPv6 error
(an own unicast address, not anycast, unspecified or loopback) exactly when
`x` is listed as own and `usable_source6` holds of it. -/
theorem source6_iff (c : config.Config) (Q S F H : Usize) (x : U128) :
    ((conf c Q S F H).own6 (a16 x) = true ∧ IpSpec.multicast6 (a16 x) = false ∧
      (conf c Q S F H).anycast6 (a16 x) = false ∧ IpSpec.unspecified6 (a16 x) = false ∧
      IpSpec.loopback6 (a16 x) = false) ↔ x ∈ listed c.own6 ∧ Usable c.anycast6 x := by
  rw [own6_listed]
  have mc : IpSpec.multicast6 (a16 x) = false ↔
      x.val / 1329227995784915872903807060280344576 ≠ 255 := by
    simp [IpSpec.multicast6, byte0_a16]
  have un : IpSpec.unspecified6 (a16 x) = false ↔ x.val ≠ 0 := by
    unfold IpSpec.unspecified6
    have := a16_zero (x := x)
    cases h : (a16 x).all (· == 0) <;> simp_all
  have lo : IpSpec.loopback6 (a16 x) = false ↔ x.val ≠ 1 := by
    unfold IpSpec.loopback6
    have := a16_loopback (x := x)
    by_cases h : a16 x = List.replicate 15 0 ++ [1] <;> simp_all
  have an : (conf c Q S F H).anycast6 (a16 x) = false ↔ x ∉ listed c.anycast6 := by
    rw [← anycast6_listed c Q S F H x]; simp
  rw [mc, un, lo, an]
  unfold Usable
  tauto

/-- RFC 4443 2.2: the source `error_source` picks for an IPv6 report whose
invoking packet holds its 40-octet header: the invoking destination when it
is an own unicast address that can be a source, else the first own address
that can, and none exactly when the spec permits none. -/
theorem error_source6_spec {B Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    (bytes : B → List U8) {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (r : engine.Report B) (v6 : r.ipv6 = true)
    (hin : HeldIn bytes r.invoking) (long : 40 ≤ (held bytes r.invoking).length) :
    ∃ o, engine.Ip.error_source inst s r = ok o ∧
      match o with
      | some a => ∃ x, a = .V6 x ∧
          IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) (a16 x)
      | none => ∀ a, ¬ IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a := by
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws r.invoking hin
  have sllen : 40 ≤ sl.val.length := by rw [← octets_length, hslv]; exact long
  obtain ⟨d, hd, hdv⟩ := be128_spec sl 24#usize (by simp) (by simp; omega)
  have dst : IpSpec.destination6 (held bytes r.invoking) = a16 d := by
    rw [hdv, hslv]; rfl
  have rv6 : (reportView bytes r).ipv6 = true := by simp [reportView, v6]
  have es : ∀ a, IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a ↔
      a.length = 16 ∧ (conf s.config Q S F H).own6 a = true ∧ IpSpec.multicast6 a = false ∧
      (conf s.config Q S F H).anycast6 a = false ∧ IpSpec.unspecified6 a = false ∧
      IpSpec.loopback6 a = false ∧
      ((conf s.config Q S F H).own6 (a16 d) = true ∧
        (conf s.config Q S F H).anycast6 (a16 d) = false → a = a16 d) := by
    intro a
    simp only [IpSpec.ErrorSource, reportView, v6, ↓reduceIte, dst]
  -- Every permitted source is an own listed address that can be a source.
  have listedOf : ∀ a, IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a →
      ∃ x, a = a16 x ∧ x ∈ listed s.config.own6 ∧ Usable s.config.anycast6 x := by
    intro a h
    obtain ⟨-, own, mc, an, un, lo, -⟩ := (es a).mp h
    have own' := own
    simp only [conf, List.any_eq_true, beq_iff_eq] at own'
    obtain ⟨x, -, rfl⟩ := own'
    exact ⟨x, rfl, (source6_iff s.config Q S F H x).mp ⟨own, mc, an, un, lo⟩⟩
  unfold engine.Ip.error_source
  simp only [v6, ↓reduceIte, hsl, bind_ok, hd]
  unfold engine.Config.own6 engine.Config.anycast6
  simp only [has128_spec, bind_ok]
  by_cases mine : d ∈ listed s.config.own6 ∧ d ∉ listed s.config.anycast6
  · have dOwn : (conf s.config Q S F H).own6 (a16 d) = true := (own6_listed ..).mpr mine.1
    have dAny : (conf s.config Q S F H).anycast6 (a16 d) = false := by
      have := (anycast6_listed s.config Q S F H d).not.mpr mine.2; simpa using this
    simp only [decide_eq_true mine.1, decide_eq_false mine.2, usable_spec, bind_ok]
    by_cases u : Usable s.config.anycast6 d
    · simp only [decide_eq_true u, ↓reduceIte]
      refine ⟨_, rfl, d, rfl, (es _).mpr ⟨length_a16 d, ?_⟩⟩
      have := (source6_iff s.config Q S F H d).mpr ⟨mine.1, u⟩
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, fun _ => rfl⟩
    · simp only [decide_eq_false u, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, fun a h => ?_⟩
      obtain ⟨-, -, -, -, -, -, same⟩ := (es a).mp h
      obtain ⟨x, rfl, -, ux⟩ := listedOf a h
      rw [a16_inj (same ⟨dOwn, dAny⟩)] at ux
      exact u ux
  · have gate : ¬ ((conf s.config Q S F H).own6 (a16 d) = true ∧
        (conf s.config Q S F H).anycast6 (a16 d) = false) := by
      rintro ⟨o1, o2⟩
      apply mine
      refine ⟨(own6_listed ..).mp o1, fun m => ?_⟩
      rw [(anycast6_listed ..).mpr m] at o2
      cases o2
    simp only [Bool.and_eq_true, decide_eq_true_eq, mine, ↓reduceIte]
    obtain ⟨o, ho, out⟩ := first_source6_spec s.config
    rw [ho, bind_ok]
    cases o with
    | none =>
      refine ⟨_, rfl, fun a h => ?_⟩
      obtain ⟨x, rfl, m, ux⟩ := listedOf a h
      exact out x m ux
    | some x =>
      refine ⟨_, rfl, x, rfl, (es _).mpr ⟨length_a16 x, ?_⟩⟩
      have := (source6_iff s.config Q S F H x).mpr out
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, fun g => absurd g gate⟩


/-! ## The report -/

section Report6

variable {B : Type} (bytes : B → List U8)

/-- The quote of an IPv6 error (`quote_length`): as much of the invoking
packet as fits the minimum MTU (RFC 4443 2.4(c)), whatever `quote` asks. -/
theorem quote_length6_spec (inst : core.convert.AsRef B (Slice U8)) (r : engine.Report B)
    (v6 : r.ipv6 = true) (hin : HeldIn bytes r.invoking) (quote : engine.Quote) :
    ∃ q, engine.quote_length inst r quote = ok q ∧
      q.val = min (held bytes r.invoking).length 1232 := by
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst r.invoking hin
  unfold engine.quote_length
  simp only [hn, bind_ok, v6, ↓reduceIte]
  by_cases lt : n < 1232#u64
  · have : n.val < 1232 := lt
    exact ⟨n, by simp [lt], by omega⟩
  · have : ¬ n.val < 1232 := lt
    exact ⟨1232#u64, by simp [lt], by simp; omega⟩

/-- The ICMPv6 message `ErrorAction.send` queues for `r` from `source`. -/
def errorOut6 (m : IpSpec.Machine) (r : IpSpec.Report) (source : List UInt8) :
    IpSpec.IcmpOutgoing :=
  ⟨source, IpSpec.source6 r.invoking, 0, m.hopLimit, [], IpSpec.errorMessage r (r.invoking.take 1232),
    false⟩

/-- `ErrorAction.send`'s effect for an IPv6 report: the message queued and
1000 taken from the error credit (RFC 4443 2.4(f)). -/
def effect6 (m : IpSpec.Machine) (r : IpSpec.Report) (source : List UInt8) : IpSpec.IcmpEffect :=
  { outgoing := [errorOut6 m r source], credit := some (m.errorCredit - 1000) }

/-- The machine after that effect. -/
def sent6 (m : IpSpec.Machine) (r : IpSpec.Report) (source : List UInt8) : IpSpec.Machine :=
  { m with icmpTransmitted := m.icmpTransmitted ++ [errorOut6 m r source]
           errorCredit := m.errorCredit - 1000 }

theorem effect6_apply (m : IpSpec.Machine) (r : IpSpec.Report) (source : List UInt8) :
    (effect6 m r source).apply m = sent6 m r source := by
  cases m
  simp [IpSpec.IcmpEffect.apply, effect6, sent6]

theorem sent6_storage (m : IpSpec.Machine) (r : IpSpec.Report) (source : List UInt8) :
    (sent6 m r source).storage =
      m.storage + (1 + (source.length + (IpSpec.source6 r.invoking).length +
        (r.invoking.take 1232).length)) := by
  simp only [IpSpec.Machine.storage, sent6, IpSpec.storageList, Admission.charge_append,
    Admission.charge_singleton, IpSpec.IcmpOutgoing.storage, errorOut6,
    IpSpec.errorMessage_storage, List.length_nil]
  omega

/-- `error_goes` for an IPv6 report whose invoking packet holds its header,
with any credit: none exactly when the report is disabled
(`ErrorAction.disabled`), the credit is short (`limited`) or no source is
permitted (`noSource`); otherwise the octets the queued message takes, the
two addresses and the quote. -/
theorem error_goes6_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (r : engine.Report B) (v6 : r.ipv6 = true)
    (hin : HeldIn bytes r.invoking) (long : 40 ≤ (held bytes r.invoking).length)
    (credit : U64) (quote : engine.Quote) :
    ∃ goes, engine.Ip.error_goes inst s r credit quote = ok goes ∧
      (goes = none ↔ (r.kind.val = 1 ∧ s.config.unreachable6 = false) ∨ credit.val < 1000 ∨
        ∀ a, ¬ IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a) ∧
      ∀ n, goes = some n → n.val = 33 + min (held bytes r.invoking).length 1232 := by
  obtain ⟨o, ho, hc⟩ := error_source6_spec bytes laws s r v6 hin long
  obtain ⟨q, hq, hqv⟩ := quote_length6_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r v6 hin quote
  unfold engine.Ip.error_goes
  simp only [v6, ↓reduceIte]
  by_cases off : r.kind = 1#u8 ∧ s.config.unreachable6 = false
  · have kv : r.kind.val = 1 := by rw [off.1]; rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, off, and_self, ↓reduceIte]
    exact ⟨none, rfl, by simp, by simp⟩
  · have off' : ¬ (r.kind.val = 1 ∧ s.config.unreachable6 = false) := fun ⟨k, u⟩ =>
      off ⟨UScalar.eq_of_val_eq (by rw [k]; rfl), u⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, off, ↓reduceIte]
    by_cases low : credit < 1000#u64
    · have lv : credit.val < 1000 := low
      simp only [low, ↓reduceIte]
      exact ⟨none, rfl, by simp [lv], by simp⟩
    · have lv : ¬ credit.val < 1000 := low
      simp only [low, ↓reduceIte, ho, bind_ok]
      cases o with
      | none => exact ⟨none, rfl, by simp [hc], by simp⟩
      | some a =>
        obtain ⟨x, rfl, valid⟩ := hc
        obtain ⟨n16, hn16, hn16v⟩ := octets_addr (.V6 x)
        have sixteen : n16.val = 16 := by rw [hn16v]; exact length_a16 x
        obtain ⟨i1, h1, v1⟩ := ok_of_spec (U64.mul_spec (x := 2#u64) (y := n16) (by scalar_tac))
        obtain ⟨i2, h2, v2⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := i1) (by scalar_tac))
        obtain ⟨n, hn, hnv⟩ := ok_of_spec (U64.add_spec (x := i2) (y := q) (by scalar_tac))
        simp only [hn16, h1, h2, hq, hn, bind_ok]
        refine ⟨some n, rfl, ?_, ?_⟩
        · simp only [reduceCtorEq, false_iff, not_or]
          exact ⟨off', lv, fun h => h _ valid⟩
        · intro n' e
          cases e
          rw [hnv, v2, v1, sixteen, hqv]; rfl

/-- `error_action` on an IPv6 report, from the source `a` that
`error_source` picks, enabled, with the credit for it, on a ring holding `xs`
with room for one more and storage that does not overflow: it queues one
message, whose view is `ErrorAction.send`'s (the field values only), charges
the two addresses and the quote, and takes 1000 from the credit; the rest of
the state is unchanged. -/
theorem error_action6_run {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (r : engine.Report B) (v6 : r.ipv6 = true)
    (hin : HeldIn bytes r.invoking) (long : 40 ≤ (held bytes r.invoking).length)
    (quote : engine.Quote) (a : U128)
    (source : engine.Ip.error_source inst s r = ok (some (.V6 a)))
    (enabled : ¬ (r.kind.val = 1 ∧ s.config.unreachable6 = false))
    (credit : 1000 ≤ s.error_credit.val)
    (xs : List (engine.IcmpOutgoing B)) (ring : DequeProofs.Holds s.icmp xs) (room : xs.length < Q.val)
    (budget : s.storage.val + (33 + min (held bytes r.invoking).length 1232) < 2 ^ 64) :
    ∃ o f v c, engine.Ip.error_action inst s r quote =
        ok { s with storage := v, error_credit := c, icmp := f } ∧
      DequeProofs.Holds f (xs ++ [o]) ∧ OutgoingIn bytes o ∧
      outgoing bytes o = ⟨a16 a, IpSpec.source6 (held bytes r.invoking), 0, s.hop_limit.val, [],
        IpSpec.errorMessage (reportView bytes r) ((held bytes r.invoking).take 1232), false⟩ ∧
      v.val = s.storage.val + (33 + min (held bytes r.invoking).length 1232) ∧
      c.val = s.error_credit.val - 1000 := by
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws r.invoking hin
  have sllen : 40 ≤ sl.val.length := by rw [← octets_length, hslv]; exact long
  obtain ⟨d, hd, hdv⟩ := be128_spec sl 8#usize (by simp) (by simp; omega)
  have dst : a16 d = IpSpec.source6 (held bytes r.invoking) := by
    rw [hdv, hslv]; rfl
  obtain ⟨q, hq, hqv⟩ := quote_length6_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r v6 hin quote
  have qsmall : q.val ≤ 1232 := by omega
  have lv : (UScalar.cast .Usize q).val = q.val := cast_usize_small q (by omega)
  obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := r.invoking.span.start)
    (y := UScalar.cast .Usize q) (by have := held_length bytes r.invoking hin; have := hin.2; scalar_tac))
  obtain ⟨t, ht, htv⟩ := laws.clone r.invoking.buf
  let data : types.Held B :=
    { buf := r.invoking.buf, span := { start := r.invoking.span.start, «end» := e } }
  obtain ⟨out, hout, outData, outKind, outRest, outMsg⟩ :=
    error_message_spec bytes true r.kind r.code r.pointer data (held bytes r.invoking)
  have on : ¬ (r.kind = 1#u8 ∧ s.config.unreachable6 = false) := fun ⟨k, u⟩ =>
    enabled ⟨by rw [k]; rfl, u⟩
  have enough : ¬ s.error_credit < 1000#u64 := fun h => by
    have : s.error_credit.val < 1000 := h
    omega
  unfold engine.Ip.error_action
  simp only [v6, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, on, enough,
    source, bind_ok, hsl, hd, hq, lift, he, ht]
  have hout' : engine.error_message true r.kind r.code r.pointer
      { r.invoking with span := { r.invoking.span with «end» := e } } = ok out := hout
  rw [hout', bind_ok]
  have ev : e.val = r.invoking.span.start.val + q.val := by rw [hev, lv]
  have span := held_length bytes r.invoking hin
  have endb := hin.2
  have dataIn : HeldIn bytes data := ⟨by simp only [data]; omega, by simp only [data]; omega⟩
  have optIn : HeldIn bytes
      ({ buf := t, span := { start := 0#usize, «end» := 0#usize } } : types.Held B) :=
    ⟨le_refl _, by simp⟩
  have optNil : held bytes
      ({ buf := t, span := { start := 0#usize, «end» := 0#usize } } : types.Held B) = [] := by
    simp [held, octets]
  have dataQ : held bytes data = (held bytes r.invoking).take 1232 := by
    rw [held_prefix bytes r.invoking e q.val ev (by omega), hqv, List.take_eq_take_iff]
    omega
  have qd : (held bytes data).length = q.val := by rw [dataQ, hqv]; simp [Nat.min_comm]
  let o : engine.IcmpOutgoing B :=
    { source := .V6 a, destination := .V6 d, tos := 0#u8, hop_limit := s.hop_limit,
      options := { buf := t, span := { start := 0#usize, «end» := 0#usize } },
      message := out, fragment := false }
  obtain ⟨n, hn, hnv⟩ := outgoing_charge bytes inst.coreconvertAsRefSelfSliceU8Inst o optIn
    (by simp only [o]; rw [outData]; exact dataIn)
    (by simp only [o, addr, length_a16, optNil, outData, qd, List.length_nil]; omega)
  simp only [o, addr, length_a16, optNil, outData, qd, List.length_nil] at hnv
  obtain ⟨charge, hc, hcv⟩ := add_ok 1#u64 n (by rw [show (1#u64).val = 1 from rfl]; omega)
  obtain ⟨res, f, hpush, cases⟩ := DequeProofs.push_back_spec s.icmp xs ring o
  rcases cases with ⟨_, rfl, ring'⟩ | ⟨full, -, -⟩
  · obtain ⟨v, hv, hvv⟩ := add_ok s.storage charge
      (by rw [show (1#u64).val = 1 from rfl] at hcv; omega)
    obtain ⟨c, hcr, hcrv⟩ := ok_of_spec (U64.sub_spec (x := s.error_credit) (y := 1000#u64)
      (by simpa using credit))
    refine ⟨o, f, v, c, ?_, ring', ?_, ?_, ?_, ?_⟩
    · simp only [o] at hn hpush
      simp [hn, hc, hpush, core.result.Result.is_ok, hv, hcr]
    · refine ⟨optIn, by simp only [o]; rw [outData]; exact dataIn, outKind, outRest, rfl, ?_⟩
      simp only [o]; rw [outData, qd]; unfold maxDraft; omega
    · have rv : reportView bytes r = ⟨true, r.kind.val, r.code.val, r.pointer.val,
          held bytes r.invoking⟩ := by simp [reportView, v6]
      simp only [o, outgoing, addr, isV6, dst, optNil, rv]
      rw [outData, outMsg, dataQ]
      rfl
    · rw [show (1#u64).val = 1 from rfl] at hcv
      omega
    · have := hcrv; simp at this; exact this.1
  · omega


set_option linter.unusedSimpArgs false in
/-- RFC 4443 2.2 and 2.4: `error_action` for an IPv6 report of any kind
whose invoking packet holds its 40-octet header, from any state under `Rel`.

There is an effect the spec's `ErrorAction` permits such that: `error_goes`
with the state's credit is none exactly when the effect is empty, and
otherwise the octets the effect adds to the machine's storage; an empty
effect (`disabled`, `limited` or `noSource`) leaves `error_action` changing
nothing; any other effect queues the message `ErrorAction.send` makes from a
valid source, with the quote that fits the minimum MTU, and takes 1000 from
the credit (`sent6`); and when the machine after the effect fits,
`error_action` returns a state related to it. -/
theorem error_action6_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (v6 : r.ipv6 = true) (hin : HeldIn bytes r.invoking)
    (long : 40 ≤ (held bytes r.invoking).length) (quote : engine.Quote) :
    ∃ effect goes, IpSpec.ErrorAction (conf s.config Q S F H) m (reportView bytes r) effect ∧
      engine.Ip.error_goes inst s r s.error_credit quote = ok goes ∧
      (goes = none ↔ effect = {}) ∧
      (∀ n, goes = some n → (effect.apply m).storage = m.storage + n.val) ∧
      (effect = {} → engine.Ip.error_action inst s r quote = ok s) ∧
      (effect ≠ {} → ∃ a, IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a ∧
        effect.apply m = sent6 m (reportView bytes r) a) ∧
      ((effect.apply m).Fits (conf s.config Q S F H) →
        ∃ s', engine.Ip.error_action inst s r quote = ok s' ∧ s'.config = s.config ∧
          HandlesStep s s' ∧ Rel bytes s' (effect.apply m)) := by
  have rv6 : (reportView bytes r).ipv6 = true := by simp [reportView, v6]
  obtain ⟨goes, hgoes, gnone, gsome⟩ :=
    error_goes6_spec bytes laws s r v6 hin long s.error_credit quote
  obtain ⟨o, ho, hc⟩ := error_source6_spec bytes laws s r v6 hin long
  -- The three ways no message goes out.
  have quiet : goes = none → ∃ effect, IpSpec.ErrorAction (conf s.config Q S F H) m
      (reportView bytes r) effect ∧ effect = {} := by
    intro h
    rcases gnone.mp h with ⟨k, u⟩ | low | none
    · exact ⟨_, .disabled rv6 (by simp [reportView, k]) (by simpa [conf] using u), rfl⟩
    · exact ⟨_, .limited rv6 (by rw [rel.errorCredit]; exact low), rfl⟩
    · exact ⟨_, .noSource none, rfl⟩
  have still : goes = none → engine.Ip.error_action inst s r quote = ok s := by
    intro h
    unfold engine.Ip.error_action
    simp only [v6, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true]
    rcases gnone.mp h with ⟨k, u⟩ | low | none
    · have k' : r.kind = 1#u8 := UScalar.eq_of_val_eq (by rw [k]; rfl)
      simp [k', u]
    · have low' : s.error_credit < 1000#u64 := low
      split
      · rfl
      · simp [low']
    · split
      · rfl
      · split
        · rfl
        · rw [ho, bind_ok]
          cases o with
          | none => rfl
          | some a =>
            obtain ⟨x, rfl, valid⟩ := hc
            exact absurd valid (none _)
  cases goes with
  | none =>
    obtain ⟨effect, act, rfl⟩ := quiet rfl
    refine ⟨{}, none, act, hgoes, ⟨fun _ => rfl, fun _ => rfl⟩, fun n h => (by simp at h),
      fun _ => still rfl, fun hne => absurd rfl hne,
      fun _ => ⟨s, still rfl, rfl, HandlesStep.refl s, by rw [empty_apply]; exact rel⟩⟩
  | some n =>
    have nv := gsome n rfl
    have loud : ¬ ((r.kind.val = 1 ∧ s.config.unreachable6 = false) ∨ s.error_credit.val < 1000 ∨
        ∀ a, ¬ IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a) :=
      fun h => by have := gnone.mpr h; simp at this
    simp only [not_or] at loud
    obtain ⟨enabled, credit, someSource⟩ := loud
    have credit' : 1000 ≤ s.error_credit.val := by omega
    cases o with
    | none => exact absurd hc someSource
    | some a' =>
      obtain ⟨a, rfl, valid⟩ := hc
      let quote6 := (held bytes r.invoking).take 1232
      have act : IpSpec.ErrorAction (conf s.config Q S F H) m (reportView bytes r)
          (effect6 m (reportView bytes r) (a16 a)) := by
        have e := IpSpec.ErrorAction.send (cfg := conf s.config Q S F H) (s := m)
          (r := reportView bytes r) (a16 a) quote6 valid
          (fun ⟨_, k⟩ => by
            cases h : s.config.unreachable6
            · exact absurd ⟨by simpa [reportView] using k, h⟩ enabled
            · simp [conf, h])
          (fun _ => by rw [rel.errorCredit]; exact credit')
          (by simp [quote6, reportView, v6]) (by simp [rv6])
        simpa [rv6, effect6, errorOut6, quote6, reportView, v6] using e
      have apply : (effect6 m (reportView bytes r) (a16 a)).apply m =
          sent6 m (reportView bytes r) (a16 a) := effect6_apply _ _ _
      have src6 : (IpSpec.source6 (held bytes r.invoking)).length = 16 := by
        simp [IpSpec.source6, FictionetSpec.Ip.slice]; omega
      have stor : (sent6 m (reportView bytes r) (a16 a)).storage =
          m.storage + (33 + min (held bytes r.invoking).length 1232) := by
        rw [sent6_storage, length_a16]
        simp only [reportView, src6, List.length_take]
        omega
      refine ⟨_, some n, act, hgoes, ⟨fun h => (by simp at h), fun h => (by simp [effect6] at h)⟩,
        fun n' h => ?_, fun h => (by simp [effect6] at h), fun _ => ⟨a16 a, valid, apply⟩, fun fit => ?_⟩
      · cases h
        rw [apply, stor, nv]
      · rw [apply] at fit ⊢
        obtain ⟨xs, ring, hm, hout⟩ := rel.icmp
        have room : xs.length < Q.val := by
          have := fit.2.2.2.1
          simp only [sent6, List.length_append, List.length_singleton, hm,
            List.length_map, conf] at this
          omega
        have budget : s.storage.val + (33 + min (held bytes r.invoking).length 1232) < 2 ^ 64 := by
          have := fit.1
          rw [stor, rel.storage] at this
          have := s.config.state_budget.hBounds
          simp only [conf] at *
          scalar_tac
        obtain ⟨o, f, v, c, run, ring', oin, hov, hv, hcv⟩ :=
          error_action6_run bytes laws s r v6 hin long quote a ho enabled credit' xs ring room budget
        refine ⟨_, run, rfl, HandlesStep.of_same rfl rfl rfl rfl, ?_⟩
        have storage : (sent6 m (reportView bytes r) (a16 a)).storage = v.val := by
          rw [stor, hv, rel.storage]
        exact
          { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
            errorCredit := by
              simp only [sent6]
              rw [hcv, rel.errorCredit]
            errorSendCredit := rel.errorSendCredit
            sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
            icmp := ⟨xs ++ [o], ring', by
              simp only [sent6, hm, List.map_append, List.map_cons,
                List.map_nil, hov, errorOut6, rel.hopLimit, reportView], by
              intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact hout y hy
              · rw [List.mem_singleton.mp hy]; exact oin⟩
            delivered := rel.delivered, slots := rel.slots, recent := rel.recent, sent := rel.sent
            paths := rel.paths, routes := rel.routes, failed := rel.failed
            controls := rel.controls, errors := rel.errors, storage := storage, fits := fit
            distinct := rel.distinct, oneRoute := rel.oneRoute, onePath := rel.onePath
            pathFamily := rel.pathFamily
            routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
            freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders
            valid := rel.valid, issued := rel.issued, ids := rel.ids }
end Report6

end IpRust

#print axioms IpRust.be128_spec
#print axioms IpRust.error_source6_spec
#print axioms IpRust.error_goes6_spec
#print axioms IpRust.error_action6_run
#print axioms IpRust.error_action6_spec
