import DhcpEngine.Lemmas.Server.PoolsD

/-! # The server's tables as the spec's database

The searches of `engines/dhcp/src/server/table.rs` the receive path makes,
each against the view `dbOf` gives the spec:

* `same_key` is `ClientKey` equality of the keys' readings (`keyOf`);
* `active` is the spec's current binding test (not released, expiry not
  come);
* `binding_for` finds the row `dbOf`'s `binding` reads: the first row of the
  scoped key (on a sound configuration no two pools share a subnet number,
  so the pool row and the subnet name the same rows);
* `declined_row` and `bound_elsewhere` failing to find a row is the spec's
  `mayGive` (`may_give`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerPoolsD

namespace DhcpServerTableD

variable {M B O D J : Type}

/-! ## Slices -/

/-- The slice an arena shows is its `viewOf`. -/
theorem as_ref_view {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (hl : Machines.Storage.SliceLawful r m) (x : X) :
    ∃ s, core.convert.AsRef.as_ref r x = ok s ∧ viewOf r x = s.val := by
  obtain ⟨s, back, hs, ⟨_, _⟩⟩ := hl x
  exact ⟨s, hs, by simp [viewOf, hs]⟩

/-- The first `n` rows of a slice. -/
theorem index_to {T : Type} (s : Slice T) (n : Usize) (h : n.val ≤ s.val.length) :
    ∃ s1, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s
      { «end» := n } = ok s1 ∧ s1.val = s.val.take n.val := by
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst]
  obtain ⟨s1, h1, h1v, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s
      (by scalar_tac))
  exact ⟨s1, h1, by simpa using h1v⟩

theorem add_one (i j : Usize) (h : i.val < j.val) :
    ∃ i2, i + 1#usize = ok i2 ∧ i2.val = i.val + 1 := by
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨i2, hi2, by simpa using hi2v⟩

/-! ## Keys -/

theorem oct_inj {x y : U8} (h : oct x = oct y) : x = y :=
  (UScalar.eq_equiv_bv_eq x y).mpr (congrArg UInt8.toBitVec h)

theorem octs_inj {a b : List U8} (h : octs a = octs b) : a = b :=
  (List.map_injective_iff.mpr (fun _ _ => oct_inj)) h

theorem same_octets_loop_spec (a b : Slice U8) (hl : a.val.length = b.val.length) :
    ∀ n (i : Usize), a.val.length - i.val = n → i.val ≤ a.val.length →
      server.table.same_octets_loop a b i =
        ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    rw [server.table.same_octets_loop]
    have hnot : ¬ (i < Slice.len a) := by rw [len_lt]; omega
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    simp
  | succ n ih =>
    intro i hn hi
    have hlt : i.val < a.val.length := by omega
    have hlt' : i.val < b.val.length := by omega
    rw [server.table.same_octets_loop]
    simp only [(len_lt a i).mpr hlt, ↓reduceIte]
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Slice.index_usize_spec a i hlt)
    obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (Slice.index_usize_spec b i hlt')
    rw [hx, bind_ok, hy, bind_ok, List.drop_eq_getElem_cons hlt,
      List.drop_eq_getElem_cons hlt', ← hxv, ← hyv]
    by_cases hxy : x = y
    · obtain ⟨i2, hi2, hi2v⟩ := add_one i (Slice.len a) (by rw [Slice.len_val]; exact hlt)
      simp only [hxy, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hi2, bind_ok]
      rw [ih i2 (by omega) (by omega), hi2v]
      simp
    · have hb : (x != y) = true := by simpa using hxy
      simp only [hb, ↓reduceIte]
      simp [hxy]

theorem same_octets_spec (a b : Slice U8) :
    server.table.same_octets a b = ok (decide (a.val = b.val)) := by
  unfold server.table.same_octets
  by_cases hl : a.val.length = b.val.length
  · have he : Slice.len a = Slice.len b :=
      UScalar.eq_of_val_eq (by simp only [Slice.len_val]; exact hl)
    simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [same_octets_loop_spec a b hl _ 0#usize rfl (by simp)]
    simp
  · have he : (Slice.len a != Slice.len b) = true := by
      rw [bne_iff_ne]
      intro h
      apply hl
      have := congrArg UScalar.val h
      rw [Slice.len_val, Slice.len_val] at this
      exact this
    simp only [he, ↓reduceIte, Result.ok.injEq]
    symm
    simp only [decide_eq_false_iff_not]
    intro h
    exact hl (h ▸ rfl)

/-- The first `n` octets of a key's octets. -/
theorem key_octets (k : server.Key) (h : k.length.val ≤ 255) :
    ∃ s1, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) k.octets { «end» := k.length } =
      ok s1 ∧ s1.val = k.octets.val.take k.length.val := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  have hlen : k.octets.to_slice.val.length = 255 := by
    have := k.octets.property
    simp [Array.to_slice]
  obtain ⟨s1, h1, h1v⟩ := index_to k.octets.to_slice k.length (by omega)
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst] at h1
  exact ⟨s1, h1, by rw [h1v]; simp [Array.to_slice]⟩

theorem getElem_mem_take {α : Type} (l : List α) (n i : Nat) (hi : i < n)
    (hl : i < l.length) : l[i] ∈ l.take n :=
  List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

theorem take_eq_iff (a b : List U8) (la lb : Nat) (ha : la ≤ a.length) (hb : lb ≤ b.length) :
    octs (a.take la) = octs (b.take lb) ↔ la = lb ∧ a.take la = b.take lb := by
  constructor
  · intro h
    have h' := octs_inj h
    refine ⟨?_, h'⟩
    have := congrArg List.length h'
    simp only [List.length_take] at this
    omega
  · rintro ⟨_, h⟩
    rw [h]

/-- `same_key`: the two keys' readings are one `ClientKey`. -/
theorem same_key_spec (a b : server.Key) (ha : a.length.val ≤ 255) (hb : b.length.val ≤ 255) :
    server.table.same_key a b = ok (decide (keyOf a = keyOf b)) := by
  have hla : a.octets.val.length = 255 := by have := a.octets.property; scalar_tac
  have hlb : b.octets.val.length = 255 := by have := b.octets.property; scalar_tac
  have core_eq : (if a.length != b.length then ok false else do
      let s ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a.octets { «end» := a.length }
      let s1 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) b.octets { «end» := b.length }
      server.table.same_octets s s1) =
      ok (decide (octs (a.octets.val.take a.length.val) =
        octs (b.octets.val.take b.length.val))) := by
    simp only [take_eq_iff a.octets.val b.octets.val a.length.val b.length.val (by omega)
      (by omega)]
    by_cases hl : a.length = b.length
    · have hne : (a.length != b.length) = false := by simp [hl]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨sa, hsa, hsav⟩ := key_octets a ha
      obtain ⟨sb, hsb, hsbv⟩ := key_octets b hb
      rw [hsa, bind_ok, hsb, bind_ok, same_octets_spec, hsav, hsbv]
      simp [hl]
    · have hne : (a.length != b.length) = true := by simpa using hl
      simp only [hne, ↓reduceIte, Result.ok.injEq]
      symm
      simp only [decide_eq_false_iff_not, not_and]
      intro h
      exact (hl (UScalar.eq_of_val_eq h)).elim
  unfold server.table.same_key
  cases hka : a.kind <;> cases hkb : b.kind
  · simp only [server.table.same_kind, bind_ok, ↓reduceIte, Bool.false_and,
      Bool.false_eq_true]
    rw [core_eq]
    simp [keyOf, hka, hkb]
  · simp [server.table.same_kind, keyOf, hka, hkb]
  · simp [server.table.same_kind, keyOf, hka, hkb]
  · simp only [server.table.same_kind, bind_ok, ↓reduceIte, Bool.true_and]
    by_cases hh : a.htype = b.htype
    · simp only [hh, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [core_eq]
      simp [keyOf, hka, hkb, hh]
    · have hne : (a.htype != b.htype) = true := by simpa using hh
      simp only [hne, ↓reduceIte, Result.ok.injEq]
      symm
      simp only [keyOf, hka, hkb, decide_eq_false_iff_not, Dhcp.ClientKey.hw.injEq, not_and]
      intro h
      exact (hh (oct_inj h)).elim

/-! ## Binding rows -/

/-- `ServerDb.active` of a row: live, its expiry not come at `now`. -/
def activeB (b : server.Binding) (now : Nat) : Bool :=
  match b.state with
  | .Live =>
    match b.expires_s with
    | none => true
    | some t => decide (now < t.val)
  | .Released => false

theorem active_spec (b : server.Binding) (n : U64) :
    server.table.active b n = ok (activeB b n.val) := by
  unfold server.table.active activeB
  cases b.state <;> cases b.expires_s <;> simp

/-- A row is active as the spec reads it. -/
theorem activeB_iff (b : server.Binding) (now : Nat) :
    activeB b now = true ↔
      ((bindingOf b).released = false ∧ Dhcp.ltT (some now) (bindingOf b).expiry = true) := by
  unfold activeB bindingOf
  cases b.state <;> cases b.expires_s <;> simp [Dhcp.ltT]

/-- Whether row `b` is the binding of `key` on pool row `p`. -/
def clientB (p : Usize) (key : server.Key) (b : server.Binding) : Bool :=
  decide (b.pool = p) && decide (keyOf b.key = keyOf key)

theorem is_client_spec (b : server.Binding) (p : Usize) (key : server.Key)
    (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_client b p key = ok (clientB p key b) := by
  unfold server.table.is_client clientB
  by_cases hp : b.pool = p
  · simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_true,
      Bool.true_and]
    exact same_key_spec _ _ hb hk
  · have hne : (b.pool != p) = true := by simpa using hp
    simp [hne, hp]

/-- The binding of `key` on pool row `p` reads as the spec's scoped key. -/
theorem clientB_scoped {pools : List server.config.Pool} {p : Usize} {key : server.Key}
    {b : server.Binding} (h : clientB p key b = true) :
    scopedOf pools b.pool b.key = scopedOf pools p key := by
  simp only [clientB, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [scopedOf, h.1, h.2]

/-- On a sound configuration, a row on a pool reads as the scoped key of
pool row `p` only when it is the binding of `key` on `p`. -/
theorem scoped_clientB {c : server.config.Config} (hs : server.config.sound c = ok true)
    {p : Usize} {key : server.Key} (hp : p.val < c.pools.val.length) {b : server.Binding}
    (hb : b.pool.val < c.pools.val.length) :
    (scopedOf c.pools.val b.pool b.key == scopedOf c.pools.val p key) = clientB p key b := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  constructor
  · intro h
    simp only [scopedOf, Dhcp.ClientKey.scoped.injEq] at h
    have := networkOf_inj hs b.pool p hb hp h.1
    simp [clientB, this, h.2]
  · exact clientB_scoped

theorem binding_for_loop_spec (rows : Slice server.Binding) (len : Usize) (p : Usize)
    (key : server.Key) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ b ∈ rows.val.take len.val, b.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∀ n (i : Usize), len.val - i.val = n → i.val ≤ len.val →
      ∃ r, server.table.binding_for_loop rows len p key i = ok r ∧
        (r.bind fun j => rows.val[j.val]?) =
          ((rows.val.take len.val).drop i.val).find? (clientB p key) ∧
        ∀ j, r = some j → j.val < len.val := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    refine ⟨none, ?_, ?_, by simp⟩
    · rw [server.table.binding_for_loop]
      have : ¬ (i < len) := by show ¬ (i.val < len.val); omega
      simp only [this, ↓reduceIte]
    · rw [List.drop_eq_nil_of_le (by simp; omega)]
      rfl
  | succ n ih =>
    intro i hn hi
    have hlt : i.val < len.val := by omega
    have hilt : i < len := hlt
    have hrl : i.val < rows.val.length := by omega
    have htl : i.val < (rows.val.take len.val).length := by simp; omega
    obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Slice.index_usize_spec rows i hrl)
    have hdrop : (rows.val.take len.val).drop i.val =
        rows.val[i.val] :: (rows.val.take len.val).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons htl, List.getElem_take]
    have hbk : b.key.length.val ≤ 255 := by
      rw [hbv]
      exact hrows _ (getElem_mem_take _ _ _ hlt hrl)
    rw [server.table.binding_for_loop]
    simp only [hilt, ↓reduceIte, hb, bind_ok, is_client_spec b p key hbk hk]
    cases hc : clientB p key b with
    | true =>
      refine ⟨some i, by simp, ?_, fun j hj => by cases hj; exact hlt⟩
      rw [hdrop, ← hbv, List.find?_cons_of_pos hc]
      simp [hbv, hrl]
    | false =>
      obtain ⟨i2, hi2, hi2v⟩ := add_one i len hlt
      obtain ⟨r, hr, hrv, hrl'⟩ := ih i2 (by omega) (by omega)
      refine ⟨r, by simp [hi2, hr], ?_, hrl'⟩
      rw [hdrop, ← hbv, List.find?_cons_of_neg (by simp [hc]), hrv, hi2v]

/-- `binding_for` finds the first binding row of `key` on pool row `p`. -/
theorem binding_for_spec (rows : Slice server.Binding) (len : Usize) (p : Usize)
    (key : server.Key) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ b ∈ rows.val.take len.val, b.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∃ r, server.table.binding_for rows len p key = ok r ∧
      (r.bind fun j => rows.val[j.val]?) = (rows.val.take len.val).find? (clientB p key) ∧
      ∀ j, r = some j → j.val < len.val := by
  obtain ⟨r, hr, hrv, hrl⟩ := binding_for_loop_spec rows len p key hlen hrows hk _ 0#usize rfl
    (by simp)
  exact ⟨r, hr, by simpa using hrv, hrl⟩

/-! ## The declined rows and other clients' leases -/

theorem declined_row_loop_spec (rows : Slice server.Declined) (len : Usize) (a : U32)
    (hlen : len.val ≤ rows.val.length) :
    ∀ n (i : Usize), len.val - i.val = n → i.val ≤ len.val →
      ∃ r, server.table.declined_row_loop rows len a i = ok r ∧
        (r = none → ∀ d ∈ (rows.val.take len.val).drop i.val, d.address ≠ a) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    refine ⟨none, ?_, fun _ d hd => ?_⟩
    · rw [server.table.declined_row_loop]
      have : ¬ (i < len) := by show ¬ (i.val < len.val); omega
      simp only [this, ↓reduceIte]
    · rw [List.drop_eq_nil_of_le (by simp; omega)] at hd
      simp at hd
  | succ n ih =>
    intro i hn hi
    have hlt : i.val < len.val := by omega
    have hilt : i < len := hlt
    have hrl : i.val < rows.val.length := by omega
    have htl : i.val < (rows.val.take len.val).length := by simp; omega
    obtain ⟨d, hd, hdv⟩ := Library.ok_of_spec (Slice.index_usize_spec rows i hrl)
    have hdrop : (rows.val.take len.val).drop i.val =
        rows.val[i.val] :: (rows.val.take len.val).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons htl, List.getElem_take]
    rw [server.table.declined_row_loop]
    simp only [hilt, ↓reduceIte, hd, bind_ok]
    by_cases ha : d.address = a
    · exact ⟨some i, by simp [ha], by simp⟩
    · obtain ⟨i2, hi2, hi2v⟩ := add_one i len hlt
      obtain ⟨r, hr, hrv⟩ := ih i2 (by omega) (by omega)
      refine ⟨r, by simp [ha, hi2, hr], fun hn d' hd' => ?_⟩
      rw [hdrop, ← hdv, List.mem_cons] at hd'
      rcases hd' with rfl | hd'
      · exact ha
      · exact hrv hn d' (by rw [hi2v]; exact hd')

/-- `declined_row` finds no row: no declined row holds `a`. -/
theorem declined_row_spec (rows : Slice server.Declined) (len : Usize) (a : U32)
    (hlen : len.val ≤ rows.val.length) :
    ∃ r, server.table.declined_row rows len a = ok r ∧
      (r = none → ∀ d ∈ rows.val.take len.val, d.address ≠ a) := by
  obtain ⟨r, hr, hrv⟩ := declined_row_loop_spec rows len a hlen _ 0#usize rfl (by simp)
  exact ⟨r, hr, by simpa using hrv⟩

/-- Whether row `b` is a live lease of `a` to a client other than `key` on
pool row `p`. -/
def boundToOther (p : Usize) (key : server.Key) (a : U32) (now : Nat) (b : server.Binding) :
    Bool :=
  activeB b now && decide (b.address = a) && !clientB p key b

theorem bound_to_other_spec (b : server.Binding) (p : Usize) (key : server.Key) (a : U32)
    (n : U64) (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.bound_to_other b p key a n = ok (boundToOther p key a n.val b) := by
  unfold server.table.bound_to_other boundToOther
  rw [active_spec, bind_ok]
  cases activeB b n.val with
  | false => simp
  | true =>
    by_cases ha : b.address = a
    · simp [ha, is_client_spec b p key hb hk]
    · have hne : (b.address != a) = true := by simpa using ha
      simp [hne, ha]

theorem bound_elsewhere_loop_spec (rows : Slice server.Binding) (len : Usize) (p : Usize)
    (key : server.Key) (a : U32) (n : U64) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ b ∈ rows.val.take len.val, b.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∀ k (i : Usize), len.val - i.val = k → i.val ≤ len.val →
      ∃ v, server.table.bound_elsewhere_loop rows len p key a n i = ok v ∧
        (v = false → ∀ b ∈ (rows.val.take len.val).drop i.val,
          boundToOther p key a n.val b = false) := by
  intro k
  induction k with
  | zero =>
    intro i hk' hi
    refine ⟨false, ?_, fun _ b hb => ?_⟩
    · rw [server.table.bound_elsewhere_loop]
      have : ¬ (i < len) := by show ¬ (i.val < len.val); omega
      simp only [this, ↓reduceIte]
    · rw [List.drop_eq_nil_of_le (by simp; omega)] at hb
      simp at hb
  | succ k ih =>
    intro i hk' hi
    have hlt : i.val < len.val := by omega
    have hilt : i < len := hlt
    have hrl : i.val < rows.val.length := by omega
    have htl : i.val < (rows.val.take len.val).length := by simp; omega
    obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Slice.index_usize_spec rows i hrl)
    have hdrop : (rows.val.take len.val).drop i.val =
        rows.val[i.val] :: (rows.val.take len.val).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons htl, List.getElem_take]
    have hbk : b.key.length.val ≤ 255 := by
      rw [hbv]
      exact hrows _ (getElem_mem_take _ _ _ hlt hrl)
    rw [server.table.bound_elsewhere_loop]
    simp only [hilt, ↓reduceIte, hb, bind_ok, bound_to_other_spec b p key a n hbk hk]
    cases hc : boundToOther p key a n.val b with
    | true => exact ⟨true, by simp, by simp⟩
    | false =>
      obtain ⟨i2, hi2, hi2v⟩ := add_one i len hlt
      obtain ⟨r, hr, hrv⟩ := ih i2 (by omega) (by omega)
      refine ⟨r, by simp [hi2, hr], fun hn b' hb' => ?_⟩
      rw [hdrop, ← hbv, List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · exact hc
      · exact hrv hn b' (by rw [hi2v]; exact hb')

/-! ## The tables of a server -/

/-- Result of `Server::tables`: the slice views of rows in use and the clock. -/
structure TablesResult (inst : server.Memory M B O D J) (s : server.Server M B O D J) where
  tables : server.receive.Tables
  result : server.receive.Server.tables inst s = ok tables
  bindings : tables.bindings.val = rowsOf inst s
  offers : tables.offers.val = offersOf inst s
  declined : tables.declined.val = declinedOf inst s
  now_ms : tables.now_ms = s.now_ms

/-- `tables`: the rows in use and the clock. -/
theorem tables_spec (inst : server.Memory M B O D J) (config : server.config.Config)
    (s : server.Server M B O D J) (laws : Laws inst) (inv : Inv inst config s) :
    Nonempty (TablesResult inst s) := by
  obtain ⟨sb, hsb, hvb⟩ := as_ref_view laws.bindings s.arenas.bindings
  obtain ⟨so, hso, hvo⟩ := as_ref_view laws.offers s.arenas.offers
  obtain ⟨sd, hsd, hvd⟩ := as_ref_view laws.declined s.arenas.declined
  obtain ⟨tb, htb, htbv⟩ := index_to sb s.bindings_len (by rw [← hvb]; exact inv.blen)
  obtain ⟨tof, hto, htov⟩ := index_to so s.offers_len (by rw [← hvo]; exact inv.olen)
  obtain ⟨td, htd, htdv⟩ := index_to sd s.declined_len (by rw [← hvd]; exact inv.dlen)
  -- the tables the code builds
  obtain ⟨tbl, hres, htf⟩ : ∃ tbl : server.receive.Tables,
      server.receive.Server.tables inst s = ok tbl ∧
        (tbl.bindings = tb ∧ tbl.offers = tof ∧ tbl.declined = td ∧ tbl.now_ms = s.now_ms) := by
    unfold server.receive.Server.tables; simp only [hsb, bind_ok, htb, hso, hto, hsd, htd]
    exact ⟨_, rfl, by exact ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨hfb, hfo, hfd, hfn⟩ := htf
  exact ⟨{
    tables := tbl
    result := hres
    bindings := by simp [hfb, rowsOf, htbv, hvb]
    offers := by simp [hfo, offersOf, htov, hvo]
    declined := by simp [hfd, declinedOf, htdv, hvd]
    now_ms := hfn
  }⟩

/-- `may_give` on a table accepts `a`: no declined row holds it, and every
row holding a live lease of it is the binding of `key` on pool row `p`. -/
theorem may_give_tables_spec (t : server.receive.Tables) (p : Usize) (key : server.Key)
    (hk : key.length.val ≤ 255) (hrk : ∀ b ∈ t.bindings.val, b.key.length.val ≤ 255)
    (a : U32) :
    ∃ v, server.receive.may_give t p key a = ok v ∧
      (v = true → (∀ d ∈ t.declined.val, d.address ≠ a) ∧
        ∀ b ∈ t.bindings.val, boundToOther p key a (t.now_ms.val / 1000) b = false) := by
  obtain ⟨r, hr, hrv⟩ := declined_row_spec t.declined (Slice.len t.declined) a
    (by rw [Slice.len_val])
  unfold server.receive.may_give
  cases r with
  | some j => exact ⟨false, by simp [hr], by simp⟩
  | none =>
    have hnd : ∀ d ∈ t.declined.val, d.address ≠ a := by
      have := hrv rfl
      rw [Slice.len_val, List.take_length] at this
      exact this
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec t.now_ms (y := 1000#u64) (by simp)
    have hrk' : ∀ b ∈ t.bindings.val.take (Slice.len t.bindings).val,
        b.key.length.val ≤ 255 := by
      intro b hb
      rw [Slice.len_val, List.take_length] at hb
      exact hrk b hb
    obtain ⟨v, hv, hvv⟩ := bound_elsewhere_loop_spec t.bindings (Slice.len t.bindings) p key a q
      (by rw [Slice.len_val]) hrk' hk _ 0#usize rfl (by simp)
    refine ⟨decide (¬ v = true), by simp [hr, hq, server.table.bound_elsewhere, hv],
      fun hnv => ⟨hnd, fun b hb => ?_⟩⟩
    have := hvv (by simpa using hnv) b (by simpa using hb)
    rw [hqv] at this
    exact this

/-- `Server::may_give` accepts `a`: no declined row holds it, and every
row holding a live lease of it is the binding of `key` on pool row `p`. -/
theorem may_give_spec (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (laws : Laws inst)
    (inv : Inv inst config s) (p : Usize) (key : server.Key) (hk : key.length.val ≤ 255)
    (a : U32) :
    ∃ v, server.receive.Server.may_give inst s p key a = ok v ∧
      (v = true → (∀ d ∈ declinedOf inst s, d.address ≠ a) ∧
        ∀ b ∈ rowsOf inst s, boundToOther p key a (nowOf s) b = false) := by
  obtain ⟨rt⟩ := tables_spec inst config s laws inv
  obtain ⟨v, hv, hvv⟩ := may_give_tables_spec rt.tables p key hk
    (fun b hb => (inv.rows b (by rw [← rt.bindings]; exact hb)).key) a
  refine ⟨v, by rw [server.receive.Server.may_give, rt.result, bind_ok, hv], fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hvv h
  rw [rt.declined] at h1
  rw [rt.bindings, rt.now_ms] at h2
  exact ⟨h1, h2⟩

/-! ## The spec's database -/

/-- The spec's binding of the scoped key of `key` on pool row `p` is the
first row `binding_for` finds. -/
theorem dbOf_binding (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (inv : Inv inst config s)
    (p : Usize) (key : server.Key) (hp : p.val < config.pools.val.length) :
    (dbOf inst s).binding (scopedOf config.pools.val p key) =
      ((rowsOf inst s).find? (clientB p key)).map bindingOf := by
  unfold rowsOf
  simp only [dbOf]
  rw [inv.cfg]
  congr 1
  apply List.find?_congr
  intro b hb
  exact scoped_clientB inv.sound hp (inv.rows b hb).pool

/-- A current binding the spec reads is a row of the server's, active, of
that scoped key. -/
theorem dbOf_active (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (inv : Inv inst config s)
    (k : Dhcp.ClientKey) (bb : Dhcp.Binding) (now : Nat)
    (h : (dbOf inst s).active now k = some bb) :
    ∃ b ∈ rowsOf inst s, bb = bindingOf b ∧ scopedOf config.pools.val b.pool b.key = k ∧
      activeB b now = true := by
  unfold Dhcp.ServerDb.active at h
  cases hb : (dbOf inst s).binding k with
  | none => simp [hb] at h
  | some b0 =>
    rw [hb] at h
    simp only at h
    split at h
    · rename_i hc
      obtain rfl : b0 = bb := by simpa using h
      simp only [dbOf, Option.map_eq_some_iff] at hb
      obtain ⟨b, hf, rfl⟩ := hb
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [beq_iff_eq] at hp
      refine ⟨b, hm, rfl, ⟨by rw [← inv.cfg]; exact hp, ?_⟩⟩
      rw [activeB_iff]
      simpa using hc
    · simp at h

/-- `mayGive` from what `Server::may_give` checked. -/
theorem mayGive_of (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (inv : Inv inst config s)
    (p : Usize) (key : server.Key) (a : U32)
    (hd : ∀ d ∈ declinedOf inst s, d.address ≠ a)
    (hb : ∀ b ∈ rowsOf inst s, boundToOther p key a (nowOf s) b = false) :
    (dbOf inst s).mayGive (nowOf s) (scopedOf config.pools.val p key) (ip a) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hdm, hda⟩
    exact hd d hdm (ip_inj hda)
  · intro k' hk' bb hbb hba
    obtain ⟨b, hbm, rfl, ⟨hsk, hact⟩⟩ := dbOf_active inst config s inv k' bb (nowOf s) hbb
    have hb' := hb b hbm
    have hba' : b.address = a := ip_inj hba
    simp only [boundToOther, hact, hba', decide_true, Bool.true_and, Bool.not_eq_false'] at hb'
    exact hk' (hsk ▸ clientB_scoped hb')

end DhcpServerTableD
