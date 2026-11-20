import IpRustProbe

/-! # GET_MAXSIZES (`maxSizes`, RFC 1122 3.3.3 and 3.4)

`engine.Ip.max_sizes4` and `max_sizes6` queue `Sizes` with MMS_R and MMS_S
for a {source, destination, TOS} triplet. Under `Rel` the two numbers are
the spec's `maxSizes` of the related state:

* `local4_spec`, `mask4_spec`, `same_net4_spec`, `broadcast_to4_spec`,
  `connected4_spec`: the host's IPv4 addresses and masks are the
  configuration's view (`conf`).
* `known_mtu_spec`: the Path MTU lookup is `Machine.knownMtu`
  (`Rel.pathFamily` makes the engine's path test the spec's).
* `emtu_s4_spec`, `limit4_spec`, `sizes4_spec`: the IPv4 numbers.
* `on_link_to6_spec`, `emtu_s6_spec`, `max_message6_spec`, `sizes6_spec`:
  the IPv6 numbers.
* `max_sizes4_refines`, `max_sizes6_refines`: two-sided (`UpperStep`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

variable {B : Type}

/-! ## The host's IPv4 addresses and masks -/

theorem a4_beq (x y : U32) : (a4 x == a4 y) = (y == x) := by
  by_cases e : x = y
  · subst e; simp
  · have : a4 x ≠ a4 y := fun h => e (a4_inj h)
    simp [this, Ne.symm e]

theorem local4_loop_spec (l : config.List config.Local4) (a : U32) (n : Usize) (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      engine.Config.local4_loop l a n i =
        ok (((l.items.val.take n.val).drop i.val).any (fun x => x.address == a)) := by
  have length := items_length l
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold engine.Config.local4_loop
    have stop : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [stop, ↓reduceIte, drop_past _ n.val i.val (by omega)]
    simp
  | succ k ih =>
    intro i hk hi
    unfold engine.Config.local4_loop
    have go : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    have inside : i.val < l.items.val.length := by omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec l.items i inside)
    simp only [go, ↓reduceIte, hx, bind_ok]
    rw [split_at _ n.val i.val (by omega) (by omega)]
    by_cases same : x.address = a
    · simp [same, ← hxv]
    · simp only [same, ↓reduceIte]
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [hj, bind_ok]
      have hjv' : j.val = i.val + 1 := by simpa using hjv
      rw [ih j (by omega) (by omega), hjv']
      simp [← hxv, same]

theorem mask4_loop_spec (l : config.List config.Local4) (a : U32) (n : Usize) (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      engine.Config.mask4_loop l a n i =
        ok ((((l.items.val.take n.val).drop i.val).find? (fun x => x.address == a)).map
          (·.mask) |>.getD 0#u32) := by
  have length := items_length l
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold engine.Config.mask4_loop
    have stop : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [stop, ↓reduceIte, drop_past _ n.val i.val (by omega)]
    simp
  | succ k ih =>
    intro i hk hi
    unfold engine.Config.mask4_loop
    have go : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    have inside : i.val < l.items.val.length := by omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec l.items i inside)
    simp only [go, ↓reduceIte, hx, bind_ok]
    rw [split_at _ n.val i.val (by omega) (by omega)]
    by_cases same : x.address = a
    · simp [same, ← hxv]
    · simp only [same, ↓reduceIte]
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [hj, bind_ok]
      have hjv' : j.val = i.val + 1 := by simpa using hjv
      rw [ih j (by omega) (by omega), hjv']
      simp [← hxv, same]

theorem local4_spec (c : config.Config) (Q S F H : Usize) (a : U32) :
    engine.Config.local4 c a = ok ((conf c Q S F H).local4 (a4 a)) := by
  unfold engine.Config.local4
  obtain ⟨n, hn, hnv⟩ := count_spec config.Local4.Insts.CoreMarkerCopy c.local4
  rw [hn, bind_ok, local4_loop_spec c.local4 a n (by omega) _ 0#usize rfl (by simp)]
  simp [conf, listed_eq, hnv, a4_beq]

theorem mask4_spec (c : config.Config) (Q S F H : Usize) (a : U32) :
    ∃ k, engine.Config.mask4 c a = ok k ∧
      (conf c Q S F H).mask4 (a4 a) = BitVec.ofNat 32 k.val := by
  unfold engine.Config.mask4
  obtain ⟨n, hn, hnv⟩ := count_spec config.Local4.Insts.CoreMarkerCopy c.local4
  rw [hn, bind_ok, mask4_loop_spec c.local4 a n (by omega) _ 0#usize rfl (by simp)]
  refine ⟨_, rfl, ?_⟩
  have key : ∀ o : Option config.Local4, BitVec.ofNat 32 ((o.map (fun l => l.mask.val)).getD 0) =
      BitVec.ofNat 32 ((o.map (·.mask)).getD 0#u32).val := by
    intro o; cases o <;> rfl
  simp only [conf, listed_eq, hnv, a4_beq]
  exact key _

theorem be32_a4 (x : U32) : FictionetSpec.Ip.be32 (a4 x) 0 = x.val := by
  have : x.val < 2 ^ 32 := by scalar_tac
  simp [a4, FictionetSpec.Ip.natBytes, FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat,
    FictionetSpec.Ip.byteAt, List.range_succ]
  omega

theorem same_net4_spec (c : config.Config) (Q S F H : Usize) (a b : U32) :
    engine.Config.same_net4 c a b = ok (IpSpec.sameNet4 (conf c Q S F H) (a4 a) (a4 b)) := by
  obtain ⟨k, hk, hkv⟩ := mask4_spec c Q S F H a
  unfold engine.Config.same_net4
  have kb : k.val < 2 ^ 32 := by scalar_tac
  simp only [hk, bind_ok, lift, IpSpec.sameNet4, hkv, be32_a4, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt kb]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, u_eq]
  simp [UScalar.val_and]

theorem a4_max : a4 core.num.U32.MAX = [255, 255, 255, 255] := by
  simp [a4, FictionetSpec.Ip.natBytes, List.range_succ, core.num.U32.MAX, U32.rMax]

theorem a4_zero : a4 0#u32 = [0, 0, 0, 0] := by
  simp [a4, FictionetSpec.Ip.natBytes, List.range_succ]

theorem broadcast_to4_spec (c : config.Config) (Q S F H : Usize) (a : U32) :
    engine.Config.broadcast_to4 c a = ok (IpSpec.broadcastTo4 (conf c Q S F H) (a4 a)) := by
  unfold engine.Config.broadcast_to4
  simp only [IpSpec.broadcastTo4, IpSpec.limited4, IpSpec.zero4, ← a4_max, ← a4_zero,
    broadcast_conf, has32_spec]
  by_cases mx : a = core.num.U32.MAX
  · simp [mx]
  · have nmx : (a4 a == a4 core.num.U32.MAX) = false := by
      rw [a4_beq]; simpa using Ne.symm mx
    by_cases z : a = 0#u32
    · subst z; simp [mx]
    · have nz : (a4 a == a4 0#u32) = false := by
        rw [a4_beq]; simpa using Ne.symm z
      simp [mx, z, nmx, nz]

theorem connected4_spec (c : config.Config) (Q S F H : Usize) (src dst : U32) :
    engine.Config.connected4 c src dst =
      ok (IpSpec.connected4 (conf c Q S F H) (a4 src) (a4 dst)) := by
  unfold engine.Config.connected4
  simp only [local4_spec c Q S F H, same_net4_spec c Q S F H, broadcast_to4_spec c Q S F H,
    IpSpec.connected4, bind_ok]
  cases (conf c Q S F H).local4 (a4 src) <;>
    cases IpSpec.sameNet4 (conf c Q S F H) (a4 src) (a4 dst) <;> simp

theorem limit4_spec (c : config.Config) (Q S F H : Usize) :
    ∃ k, engine.Config.limit4 c = ok k ∧ k.val = IpSpec.limit4 (conf c Q S F H) := by
  unfold engine.Config.limit4
  simp only [IpSpec.limit4, conf]
  by_cases lt : c.emtu4 < 65535#u32
  · have := (UScalar.lt_equiv _ _).mp lt
    simp at this
    simp only [lt, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp; omega
  · have : ¬ c.emtu4.val < 65535 := fun h => lt ((UScalar.lt_equiv _ _).mpr h)
    simp only [lt, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp; omega

/-! ## The Path MTU lookup -/

theorem known_mtu_loop_spec {Q S F H : Usize} (s : engine.Ip B Q S F H)
    {xs : List engine.PathMtu} (h : RowsHolds s.paths xs)
    (fam : ∀ e ∈ xs, isV6 e.source = isV6 e.destination)
    (src dst : fictionet_core.net.header.Address) (tos : U8) :
    ∀ n (i : Usize), xs.length - i.val = n → i.val ≤ xs.length →
      ∃ o, engine.Ip.known_mtu_loop s src dst tos i = ok o ∧
        o.map (·.val) = (((xs.drop i.val).map path).find?
          (·.on (isV6 dst) (addr src) (addr dst) tos.val)).map (·.mtu)
  | n, i, hn, hi => by
    rw [engine.Ip.known_mtu_loop]
    have hl := h.1
    by_cases lt : i < s.paths.len
    · have lt' : i.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get := rows_get_spec h i
      rw [List.getElem?_eq_getElem lt'] at get
      have drop : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) := List.drop_eq_getElem_cons lt'
      have fe := fam xs[i.val] (List.getElem_mem lt')
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, get, drop, List.map_cons,
        List.find?_cons, path_on_spec _ fe]
      by_cases hit : (path xs[i.val]).on (isV6 dst) (addr src) (addr dst) tos.val = true
      · simp only [hit, ↓reduceIte]
        exact ⟨_, rfl, by simp [path]⟩
      · obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        simp at hv
        obtain ⟨o, ho, out⟩ := known_mtu_loop_spec s h fam src dst tos (n - 1) i2 (by omega)
          (by omega)
        rw [hv] at out
        simp only [hit, Bool.false_eq_true, ↓reduceIte, hi2, bind_ok]
        exact ⟨o, ho, out⟩
    · have ge : xs.length ≤ i.val := by
        have : ¬ s.paths.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      exact ⟨none, rfl, by simp [List.drop_eq_nil_of_le ge]⟩
  termination_by n => n
  decreasing_by omega

/-- The Path MTU lookup is the spec's `Machine.knownMtu`. -/
theorem known_mtu_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : fictionet_core.net.header.Address) (tos : U8) :
    ∃ o, engine.Ip.known_mtu inst s src dst tos = ok o ∧
      o.map (·.val) = m.knownMtu (isV6 dst) (addr src) (addr dst) tos.val := by
  obtain ⟨xs, h, hm⟩ := rel.paths
  obtain ⟨o, ho, out⟩ := known_mtu_loop_spec s h (paths_family rel hm) src dst tos _ 0#usize rfl
    (by simp)
  refine ⟨o, ho, ?_⟩
  rw [out, IpSpec.Machine.knownMtu, hm]
  simp

/-! ## IPv4 -/

theorem emtu_s4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : U32) (tos : U8) :
    ∃ e, engine.Ip.emtu_s4 inst s src dst tos = ok e ∧
      e.val = IpSpec.emtuS4 (conf s.config Q S F H) m (a4 src) (a4 dst) tos.val := by
  obtain ⟨o, ho, out⟩ := known_mtu_spec inst bytes s m rel (.V4 src) (.V4 dst) tos
  unfold engine.Ip.emtu_s4
  rw [ho, bind_ok]
  simp only [IpSpec.emtuS4]
  change o.map (·.val) = m.knownMtu false (a4 src) (a4 dst) tos.val at out
  cases o with
  | some v =>
    rw [← out]
    exact ⟨_, rfl, by simp⟩
  | none =>
    rw [← out]
    simp only [connected4_spec s.config Q S F H, bind_ok]
    by_cases first : (s.config.discover4 || IpSpec.connected4 (conf s.config Q S F H) (a4 src)
        (a4 dst)) = true
    · have : (conf s.config Q S F H).discover4 = s.config.discover4 := rfl
      simp only [first, Bool.true_or, ↓reduceIte, Option.map_none, this]
      exact ⟨_, rfl, by simp [conf]⟩
    · have : (conf s.config Q S F H).discover4 = s.config.discover4 := rfl
      simp only [Bool.not_eq_true] at first
      simp only [first, Bool.false_or, Option.map_none, this, Bool.false_eq_true, ↓reduceIte]
      by_cases small : s.config.mtu4 < 576#u32
      · have := (UScalar.lt_equiv _ _).mp small
        simp at this
        simp only [small, decide_true, ↓reduceIte]
        exact ⟨_, rfl, by simp [conf]; omega⟩
      · have : ¬ s.config.mtu4.val < 576 := fun h => small ((UScalar.lt_equiv _ _).mpr h)
        simp only [small, decide_false]
        exact ⟨_, rfl, by simp [conf]; omega⟩

theorem sizes4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : U32) (tos : U8) :
    ∃ r t, engine.Ip.sizes4 inst s src dst tos = ok (r, t) ∧
      IpSpec.Output.sizes r.val t.val =
        IpSpec.maxSizes (conf s.config Q S F H) m (a4 src) (a4 dst) tos.val false := by
  obtain ⟨k, hk, hkv⟩ := limit4_spec s.config Q S F H
  obtain ⟨e, he, hev⟩ := emtu_s4_spec inst bytes s m rel src dst tos
  unfold engine.Ip.sizes4
  simp only [hk, he, bind_ok, IpSpec.maxSizes, Bool.false_eq_true, ↓reduceIte]
  rw [← hkv, ← hev]
  have kb : k.val < 2 ^ 64 := by scalar_tac
  have eb : e.val < 2 ^ 64 := by scalar_tac
  -- MMS_S before the header.
  obtain ⟨send, hs, hsv⟩ : ∃ send : U64, (if e < 65535#u64 then ok e else ok 65535#u64) =
      (ok send : Result U64) ∧ send.val = min e.val 65535 := by
    by_cases lt : e < 65535#u64
    · have := (UScalar.lt_equiv _ _).mp lt
      exact ⟨e, by simp [lt], by simp at this; omega⟩
    · have : ¬ e.val < 65535 := fun h => lt ((UScalar.lt_equiv _ _).mpr (by simpa using h))
      exact ⟨65535#u64, by simp [lt], by simp; omega⟩
  rw [hs, bind_ok]
  -- MMS_R.
  obtain ⟨recv, hr, hrv⟩ : ∃ recv : U64, (if k > 20#u64 then k - 20#u64 else ok 0#u64) =
      (ok recv : Result U64) ∧ recv.val = k.val - 20 := by
    by_cases gt : k > 20#u64
    · have := (UScalar.lt_equiv _ _).mp gt
      simp at this
      obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := k) (y := 20#u64) (by simp; omega))
      exact ⟨d, by simp [gt, hd], by simp at hdv; exact hdv.1⟩
    · have : ¬ 20 < k.val := fun h => gt ((UScalar.lt_equiv _ _).mpr (by simpa using h))
      exact ⟨0#u64, by simp [gt], by simp; omega⟩
  rw [hr, bind_ok]
  by_cases gt : send > 20#u64
  · have := (UScalar.lt_equiv _ _).mp gt
    simp at this
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := send) (y := 20#u64) (by simp; omega))
    simp only [gt, ↓reduceIte, hd, bind_ok]
    refine ⟨recv, d, rfl, ?_⟩
    rw [hrv, ← hsv]
    simp at hdv
    rw [hdv.1]
  · have : ¬ 20 < send.val := fun h => gt ((UScalar.lt_equiv _ _).mpr (by simpa using h))
    simp only [gt, ↓reduceIte]
    refine ⟨recv, 0#u64, rfl, ?_⟩
    rw [hrv, ← hsv]
    simp
    omega

/-! ## The steps -/

/-- `maxSizes` has one result, and none is admitted when it does not fit. -/
theorem maxSizes_none {cfg : IpSpec.Config} {m : IpSpec.Machine} {l r : List UInt8} {t : Nat}
    {v : Bool} (full : ¬ (m.emit (IpSpec.maxSizes cfg m l r t v)).Fits cfg) :
    ¬ ∃ m', IpSpec.Admitted cfg m (.maxSizes l r t v) m' := by
  rintro ⟨m', h⟩
  cases h with
  | accept t room =>
    cases t with
    | maxSizes => exact full room
  | congested lower => exact (lower : False)

/-- A `Sizes` output the engine queues as the spec's `maxSizes`: two-sided. -/
theorem sizes_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r t : U64) (l d : List UInt8) (tos : Nat) (v : Bool)
    (same : IpSpec.Output.sizes r.val t.val = IpSpec.maxSizes (conf s.config Q S F H) m l d tos v) :
    ∃ b s', engine.Ip.emit inst s (.Sizes r t) = ok (b, s') ∧
      UpperStep bytes s m (.maxSizes l d tos v) b s' := by
  obtain ⟨b, s', run, cfg, kept, out⟩ := emit_spec bytes inst s m rel (.Sizes r t) 0#u64
    (by simp [engine.output_storage]) (by simp [output, IpSpec.Output.storage]) (by simp)
    trivial trivial
  simp only [output] at out
  rw [same] at out
  refine ⟨b, s', run, cfg, kept, ?_⟩
  by_cases taken : b = true
  · rw [ite_yes taken] at out ⊢
    exact ⟨_, .accept (.maxSizes m _ _ _ _) out.1, out.2⟩
  · rw [ite_no taken] at out ⊢
    exact ⟨out.1, maxSizes_none out.2⟩

/-- GET_MAXSIZES for IPv4, two-sided (`UpperStep`): the engine queues the
spec's MMS_R and MMS_S exactly when the spec admits `maxSizes` from the
related state; otherwise nothing changes and no step is admitted. -/
theorem max_sizes4_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : U32) (tos : U8) :
    ∃ b s', engine.Ip.max_sizes4 inst s src dst tos = ok (b, s') ∧
      UpperStep bytes s m (.maxSizes (a4 src) (a4 dst) tos.val false) b s' := by
  obtain ⟨r, t, hs, same⟩ := sizes4_spec inst bytes s m rel src dst tos
  obtain ⟨b, s', run, up⟩ := sizes_refines inst bytes s m rel r t _ _ _ _ same
  refine ⟨b, s', ?_, up⟩
  unfold engine.Ip.max_sizes4
  rw [hs, bind_ok]
  exact run

/-! ## IPv6 -/

/-- Octet `j` of `natBytes n x`. -/
theorem byteAt_natBytes (n x j : Nat) (h : j < n) :
    FictionetSpec.Ip.byteAt (FictionetSpec.Ip.natBytes n x) j = x / 256 ^ (n - 1 - j) % 256 := by
  simp [FictionetSpec.Ip.byteAt, FictionetSpec.Ip.natBytes, h]

/-- The first `k` octets of `natBytes n x`, read big-endian. -/
theorem beNat_natBytes_prefix (n x : Nat) :
    ∀ k, k ≤ n → (List.range k).foldl
        (fun acc j => acc * 256 + FictionetSpec.Ip.byteAt (FictionetSpec.Ip.natBytes n x) (0 + j))
        0 = x / 256 ^ (n - k) % 256 ^ k
  | 0, _ => by simp [Nat.mod_one]
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, beNat_natBytes_prefix n x k (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
    rw [byteAt_natBytes n x k (by omega)]
    have e : n - k = (n - (k + 1)) + 1 := by omega
    have e2 : n - 1 - k = n - (k + 1) := by omega
    rw [e, e2, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    generalize x / 256 ^ (n - (k + 1)) = y
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]
    omega

theorem be128_a16 (x : U128) : FictionetSpec.Ip.beNat (a16 x) 0 16 = x.val := by
  have : x.val < 2 ^ 128 := by scalar_tac
  unfold FictionetSpec.Ip.beNat a16
  rw [beNat_natBytes_prefix 16 x.val 16 (le_refl _)]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt (by simpa using this)

theorem byte1_a16 (x : U128) :
    FictionetSpec.Ip.byteAt (a16 x) 1 = x.val / 5192296858534827628530496329220096 % 256 := by
  unfold a16
  rw [byteAt_natBytes 16 x.val 1 (by decide)]
  rfl

theorem shr128_u32 (x : U128) (k : U32) (h : k.val < 128) :
    ∃ y, x >>> k = ok y ∧ y.val = x.val / 2 ^ k.val := by
  obtain ⟨y, hy, hyv, -⟩ := ok_of_spec (UScalar.ShiftRight_spec x k (by simpa using h))
  exact ⟨y, hy, by rw [hyv, Nat.shiftRight_eq_div_pow]⟩

theorem shift118 (x : U128) : ∃ y, x >>> 118#i32 = ok y ∧ y.val = x.val / 2 ^ 118 := by
  have := U128.ShiftRight_IScalar_spec (x := x) (y := 118#i32) (by simp) (by simp)
  obtain ⟨y, hy, hyv⟩ := ok_of_spec this
  exact ⟨y, hy, by rw [hyv.1, Nat.shiftRight_eq_div_pow]; rfl⟩

theorem shift112 (x : U128) : ∃ y, x >>> 112#i32 = ok y ∧ y.val = x.val / 2 ^ 112 := by
  have := U128.ShiftRight_IScalar_spec (x := x) (y := 112#i32) (by simp) (by simp)
  obtain ⟨y, hy, hyv⟩ := ok_of_spec this
  exact ⟨y, hy, by rw [hyv.1, Nat.shiftRight_eq_div_pow]; rfl⟩

theorem inPrefix_zero (p : config.Prefix6) (a : U128) (z : p.bits = 0#u8) :
    inPrefix (a16 a) p = true := by
  have : p.bits.val = 0 := by rw [z]; rfl
  simp [inPrefix, length_a16, this]

theorem inPrefix_wide (p : config.Prefix6) (a : U128) (gt : ¬ p.bits ≤ 128#u8) :
    inPrefix (a16 a) p = false := by
  have : ¬ p.bits.val ≤ 128 := fun h => gt ((UScalar.le_equiv _ _).mpr (by simpa using h))
  have nz : p.bits.val ≠ 0 := by omega
  simp [inPrefix, this, nz]

/-- A prefix of 1 to 128 bits: the engine's shifts and the comparison
`inPrefix` makes. -/
theorem inPrefix_shift (p : config.Prefix6) (a : U128) (z : ¬ p.bits = 0#u8)
    (le : p.bits ≤ 128#u8) :
    ∃ sh y1 y2, 128#u32 - UScalar.cast .U32 p.bits = ok sh ∧ a >>> sh = ok y1 ∧
      p.prefix >>> sh = ok y2 ∧ inPrefix (a16 a) p = decide (y1 = y2) := by
  have nz : p.bits.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
  have lev : p.bits.val ≤ 128 := by have := (UScalar.le_equiv _ _).mp le; simpa using this
  have cv : (UScalar.cast .U32 p.bits).val = p.bits.val := by rw [U8.cast_U32_val_eq]
  obtain ⟨sh, hsh, hshv⟩ := ok_of_spec (UScalar.sub_spec (x := 128#u32)
    (y := UScalar.cast .U32 p.bits) (by rw [cv]; simpa using lev))
  have shv : sh.val = 128 - p.bits.val := by rw [cv] at hshv; simpa using hshv.1
  obtain ⟨y1, hy1, hy1v⟩ := shr128_u32 a sh (by omega)
  obtain ⟨y2, hy2, hy2v⟩ := shr128_u32 p.prefix sh (by omega)
  refine ⟨sh, y1, y2, hsh, hy1, hy2, ?_⟩
  unfold inPrefix
  rw [length_a16, be128_a16, Bool.eq_iff_iff]
  simp [u_eq, hy1v, hy2v, shv, nz, lev]

theorem on_link6_loop_spec (l : config.List config.Prefix6) (a : U128) (n : Usize)
    (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      engine.Config.on_link6_loop l a n i =
        ok (((l.items.val.take n.val).drop i.val).any (inPrefix (a16 a))) := by
  have length := items_length l
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold engine.Config.on_link6_loop
    have stop : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [stop, ↓reduceIte, drop_past _ n.val i.val (by omega)]
    simp
  | succ k ih =>
    intro i hk hi
    unfold engine.Config.on_link6_loop
    have go : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    have inside : i.val < l.items.val.length := by omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec l.items i inside)
    simp only [go, ↓reduceIte, hx, bind_ok]
    rw [split_at _ n.val i.val (by omega) (by omega), ← hxv]
    obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hjv' : j.val = i.val + 1 := by simpa using hjv
    have rest := ih j (by omega) (by omega)
    rw [hjv'] at rest
    simp only [List.any_cons]
    by_cases z : x.bits = 0#u8
    · simp [z, inPrefix_zero x a z]
    · by_cases le : x.bits ≤ 128#u8
      · obtain ⟨sh, y1, y2, hsh, hy1, hy2, hp⟩ := inPrefix_shift x a z le
        simp only [z, le, ↓reduceIte, lift, bind_ok, hsh, hy1, hy2, hp]
        by_cases e : y1 = y2
        · simp [e]
        · simp [e, hj, rest]
      · simp [z, le, inPrefix_wide x a le, hj, rest]

theorem on_link_to6_spec (c : config.Config) (Q S F H : Usize) (a : U128) :
    engine.Config.on_link_to6 c a = ok (IpSpec.onLinkTo6 (conf c Q S F H) (a16 a)) := by
  have ol : engine.Config.on_link6 c a = ok ((conf c Q S F H).onLink6 (a16 a)) := by
    unfold engine.Config.on_link6
    obtain ⟨n, hn, hnv⟩ := count_spec config.Prefix6.Insts.CoreMarkerCopy c.on_link6
    rw [hn, bind_ok, on_link6_loop_spec c.on_link6 a n (by omega) _ 0#usize rfl (by simp)]
    simp [conf, listed_eq, hnv]
  have av : a.val < 2 ^ 128 := by scalar_tac
  obtain ⟨y118, h118, v118⟩ := shift118 a
  obtain ⟨y120, h120, v120⟩ := shift120 a
  obtain ⟨y112, h112, v112⟩ := shift112 a
  have mc : engine.multicast6 a = ok (IpSpec.multicast6 (a16 a)) := by
    unfold engine.multicast6
    simp only [h120, bind_ok, IpSpec.multicast6, byte0_a16]
    congr 1
    rw [Bool.eq_iff_iff]
    simp [u_eq, v120]
  have and15 : (y112 &&& 15#u128).val = y112.val % 16 := by
    rw [UScalar.val_and, show (15#u128).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold engine.Config.on_link_to6
  simp only [ol, bind_ok, IpSpec.onLinkTo6, h118, mc, h112, lift, byte0_a16, byte1_a16]
  cases (conf c Q S F H).onLink6 (a16 a)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    by_cases fe : y118 = 1018#u128
    · have : a.val / 2 ^ 118 = 1018 := by rw [← v118, fe]; rfl
      have b : (a.val / 1329227995784915872903807060280344576 == 254 &&
          a.val / 5192296858534827628530496329220096 % 256 / 64 == 2) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]; omega
      simp [fe, b]
    · have : a.val / 2 ^ 118 ≠ 1018 := fun h => fe (UScalar.eq_of_val_eq (by rw [v118, h]; rfl))
      have b : (a.val / 1329227995784915872903807060280344576 == 254 &&
          a.val / 5192296858534827628530496329220096 % 256 / 64 == 2) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      simp only [fe, ↓reduceIte, b, Bool.false_or]
      congr 1
      congr 1
      rw [Bool.eq_iff_iff]
      have le : (y112 &&& 15#u128 ≤ 2#u128) ↔ (y112 &&& 15#u128).val ≤ 2 := by
        rw [UScalar.le_equiv]; rfl
      simp only [decide_eq_true_iff, le, and15, v112]
      omega
  · simp

theorem emtu_s6_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : U128) :
    ∃ e, engine.Ip.emtu_s6 inst s src dst = ok e ∧
      e.val = IpSpec.emtuS6 (conf s.config Q S F H) m (a16 src) (a16 dst) := by
  obtain ⟨o, ho, out⟩ := known_mtu_spec inst bytes s m rel (.V6 src) (.V6 dst) 0#u8
  unfold engine.Ip.emtu_s6
  rw [ho, bind_ok]
  simp only [IpSpec.emtuS6]
  change o.map (·.val) = m.knownMtu true (a16 src) (a16 dst) 0 at out
  cases o with
  | some v =>
    rw [← out]
    exact ⟨_, rfl, by simp⟩
  | none =>
    rw [← out]
    have d6 : (conf s.config Q S F H).discover6 = s.config.discover6 := rfl
    simp only [on_link_to6_spec s.config Q S F H, bind_ok, Option.map_none, d6]
    cases (s.config.discover6 || IpSpec.onLinkTo6 (conf s.config Q S F H) (a16 dst)) <;>
      exact ⟨_, rfl, by simp [conf]⟩

/-- EMTU_S for IPv6 is below 2 ^ 32: a Path MTU estimate the engine keeps
(32 bits), the configured link MTU (32 bits) or 1280. So an IPv6 packet
that fits it has a payload a Jumbo Payload Length can carry (RFC 2675). -/
theorem emtuS6_lt {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : U128) :
    IpSpec.emtuS6 (conf s.config Q S F H) m (a16 src) (a16 dst) < 2 ^ 32 := by
  obtain ⟨o, -, out⟩ := known_mtu_spec inst bytes s m rel (.V6 src) (.V6 dst) 0#u8
  simp only [IpSpec.emtuS6]
  change o.map (·.val) = m.knownMtu true (a16 src) (a16 dst) 0 at out
  rw [← out]
  cases o with
  | some v =>
    simp only [Option.map_some]
    scalar_tac
  | none =>
    simp only [Option.map_none]
    split
    · simp only [conf]
      scalar_tac
    · omega

theorem max_message6_spec (b : U64) :
    ∃ r, engine.max_message6 b = ok r ∧ r.val = IpSpec.maxMessage6 b.val := by
  unfold engine.max_message6 IpSpec.maxMessage6
  have bb : b.val < 2 ^ 64 := by scalar_tac
  obtain ⟨body, hb, hbv⟩ : ∃ body : U64, (if b > 40#u64 then b - 40#u64 else ok 0#u64) =
      (ok body : Result U64) ∧ body.val = b.val - 40 := by
    by_cases gt : b > 40#u64
    · have := (UScalar.lt_equiv _ _).mp gt
      simp at this
      obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := b) (y := 40#u64) (by simp; omega))
      exact ⟨d, by simp [gt, hd], by simp at hdv; exact hdv.1⟩
    · have : ¬ 40 < b.val := fun h => gt ((UScalar.lt_equiv _ _).mpr (by simpa using h))
      exact ⟨0#u64, by simp [gt], by simp; omega⟩
  rw [hb, bind_ok]
  obtain ⟨ord, ho, hov⟩ : ∃ y : U64, (if body < 65535#u64 then ok body else ok 65535#u64) =
      (ok y : Result U64) ∧ y.val = min body.val 65535 := by
    by_cases lt : body < 65535#u64
    · have := (UScalar.lt_equiv _ _).mp lt
      simp at this
      exact ⟨body, by simp [lt], by omega⟩
    · have : ¬ body.val < 65535 := fun h => lt ((UScalar.lt_equiv _ _).mpr (by simpa using h))
      exact ⟨65535#u64, by simp [lt], by simp; omega⟩
  obtain ⟨cap, hc, hcv⟩ : ∃ y : U64,
      (if body < 4294967295#u64 then ok body else ok 4294967295#u64) =
      (ok y : Result U64) ∧ y.val = min body.val 4294967295 := by
    by_cases lt : body < 4294967295#u64
    · have := (UScalar.lt_equiv _ _).mp lt
      simp at this
      exact ⟨body, by simp [lt], by omega⟩
    · have : ¬ body.val < 4294967295 := fun h =>
        lt ((UScalar.lt_equiv _ _).mpr (by simpa using h))
      exact ⟨4294967295#u64, by simp [lt], by simp; omega⟩
  rw [ho, bind_ok, hc, bind_ok]
  obtain ⟨jumbo, hj, hjv⟩ : ∃ jumbo : U64, (if cap > 8#u64 then cap - 8#u64 else ok 0#u64) =
      (ok jumbo : Result U64) ∧ jumbo.val = cap.val - 8 := by
    by_cases gt : cap > 8#u64
    · have := (UScalar.lt_equiv _ _).mp gt
      simp at this
      obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := cap) (y := 8#u64) (by simp; omega))
      exact ⟨d, by simp [gt, hd], by simp at hdv; exact hdv.1⟩
    · have : ¬ 8 < cap.val := fun h => gt ((UScalar.lt_equiv _ _).mpr (by simpa using h))
      exact ⟨0#u64, by simp [gt], by simp; omega⟩
  rw [hj, bind_ok]
  by_cases lt : ord < jumbo
  · have := (UScalar.lt_equiv _ _).mp lt
    exact ⟨jumbo, by simp [lt], by omega⟩
  · have : ¬ ord.val < jumbo.val := fun h => lt ((UScalar.lt_equiv _ _).mpr h)
    exact ⟨ord, by simp [lt], by omega⟩

theorem sizes6_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : U128) (tos : Nat) :
    ∃ r t, engine.Ip.sizes6 inst s src dst = ok (r, t) ∧
      IpSpec.Output.sizes r.val t.val =
        IpSpec.maxSizes (conf s.config Q S F H) m (a16 src) (a16 dst) tos true := by
  obtain ⟨r, hr, hrv⟩ := max_message6_spec (UScalar.cast .U64 s.config.emtu6)
  obtain ⟨e, he, hev⟩ := emtu_s6_spec inst bytes s m rel src dst
  obtain ⟨t, ht, htv⟩ := max_message6_spec e
  unfold engine.Ip.sizes6
  simp only [lift, bind_ok, hr, he, ht, IpSpec.maxSizes, ↓reduceIte]
  refine ⟨r, t, rfl, ?_⟩
  rw [hrv, htv, hev]
  simp [conf]

/-- GET_MAXSIZES for IPv6, two-sided (`UpperStep`). The IPv6 sizes read no
TOS (RFC 8201 5.2 names a path by its addresses). -/
theorem max_sizes6_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : U128) (tos : U8) :
    ∃ b s', engine.Ip.max_sizes6 inst s src dst tos = ok (b, s') ∧
      UpperStep bytes s m (.maxSizes (a16 src) (a16 dst) tos.val true) b s' := by
  obtain ⟨r, t, hs, same⟩ := sizes6_spec inst bytes s m rel src dst tos.val
  obtain ⟨b, s', run, up⟩ := sizes_refines inst bytes s m rel r t _ _ _ _ same
  refine ⟨b, s', ?_, up⟩
  unfold engine.Ip.max_sizes6
  rw [hs, bind_ok]
  exact run

/-- `step` runs `max_sizes4` for its message. -/
theorem step_max_sizes4 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (src dst : U32) (tos : U8) :
    engine.Ip.step inst s (.MaxSizes4 src dst tos) = engine.Ip.max_sizes4 inst s src dst tos :=
  rfl

/-- `step` runs `max_sizes6` for its message. -/
theorem step_max_sizes6 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (src dst : U128) (tos : U8) :
    engine.Ip.step inst s (.MaxSizes6 src dst tos) = engine.Ip.max_sizes6 inst s src dst tos :=
  rfl

/-- A GET_MAXSIZES the engine took is a call of a run. -/
theorem CallStep.of_max_sizes4 {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} {bytes : B → List U8} {s s' : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) {src dst : U32} {tos : U8}
    (runs : engine.Ip.max_sizes4 inst s src dst tos = ok (true, s')) :
    ∃ m', CallStep bytes inst (.step (.MaxSizes4 src dst tos))
      (.maxSizes (a4 src) (a4 dst) tos.val false) s m s' m' := by
  obtain ⟨r, s2, go, up⟩ := max_sizes4_refines inst bytes s m rel src dst tos
  rw [runs] at go
  simp only [ok.injEq, Prod.mk.injEq] at go
  obtain ⟨hr, hs⟩ := go
  subst hr hs
  exact CallStep.of_upper bytes rel (Call.next_step (by rw [step_max_sizes4]; exact runs)) up

/-- A GET_MAXSIZES for IPv6 the engine took is a call of a run. -/
theorem CallStep.of_max_sizes6 {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} {bytes : B → List U8} {s s' : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) {src dst : U128} {tos : U8}
    (runs : engine.Ip.max_sizes6 inst s src dst tos = ok (true, s')) :
    ∃ m', CallStep bytes inst (.step (.MaxSizes6 src dst tos))
      (.maxSizes (a16 src) (a16 dst) tos.val true) s m s' m' := by
  obtain ⟨r, s2, go, up⟩ := max_sizes6_refines inst bytes s m rel src dst tos
  rw [runs] at go
  simp only [ok.injEq, Prod.mk.injEq] at go
  obtain ⟨hr, hs⟩ := go
  subst hr hs
  exact CallStep.of_upper bytes rel (Call.next_step (by rw [step_max_sizes6]; exact runs)) up

end IpRust
