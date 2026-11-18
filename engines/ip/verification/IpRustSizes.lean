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
    (src dst : types.Address) (tos : U8) :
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
    (src dst : types.Address) (tos : U8) :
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

end IpRust
