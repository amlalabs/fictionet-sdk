import DhcpEngineServerStep

/-! # The server's tables as the spec's database

Lemmas relating the server's table functions (`engines/dhcp/src/server/table.rs`)
to the spec's view of its state, `dbOf`:

* `search_loop`, `any_loop`: the shape of the table scans, a first row
  meeting a test (`Found`) and whether any row meets one.
* `same_key_spec`: `same_key` is equality of the spec's client keys.
* `is_client_spec`, `binding_for_spec`: `binding_for` finds the row whose
  scoped key is the client's, the row `dbOf`'s `binding` reads.
* `active_spec`, `db_active`: `active` is `ServerDb.active`.
* `bound_elsewhere_spec`, `declined_row_spec`, `inactive_row_spec`.
* `drop_key_offers_spec`: the offers kept are a filter of the offers held.
* `find_eq_of`, `find_none_of`, `find_agree`: `List.find?` from row facts. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv

namespace DhcpServerTableR

theorem okOf {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem bind_eq_ok {α β : Type _} {x : Result α} {f : α → Result β} {v : β} :
    x >>= f = ok v ↔ ∃ a, x = ok a ∧ f a = ok v := by
  cases x <;> simp

theorem index_of {α : Type _} (v : Slice α) (i : Usize) (x : α) (h : v.val[i.val]? = some x) :
    Slice.index_usize v i = ok x := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, h]

theorem len_eq {α : Type _} (v : Slice α) : (Slice.len v).val = v.val.length :=
  Slice.len_val v

theorem succ_of (i : Usize) (n : Usize) (h : i.val < n.val) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, hj, hv⟩ := okOf (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨j, hj, by have h1 : (1#usize).val = 1 := rfl; omega⟩

/-! ## Scans -/

/-- What a search for the first of the rows `l` from row `i` below `len`
meeting `p` returns. -/
structure Found {α : Type _} (p : α → Bool) (l : List α) (len i : Nat) (r : Option Usize) :
    Prop where
  hit : ∀ j, r = some j → i ≤ j.val ∧ j.val < len ∧ ∃ x, l[j.val]? = some x ∧ p x = true
  first : ∀ (k : Nat) x, i ≤ k → k < len → l[k]? = some x → p x = true → ∃ j, r = some j ∧ j.val ≤ k

/-- A scan for the first row meeting `p`. -/
theorem search_loop {α : Type _} (p : α → Bool) (l : List α) (len : Usize)
    (f : Usize → Result (Option Usize))
    (hf : ∀ i : Usize, i.val < len.val → ∃ x, l[i.val]? = some x ∧
      f i = if p x then ok (some i) else (do let i1 ← i + 1#usize; f i1))
    (hstop : ∀ i : Usize, len.val ≤ i.val → f i = ok none) :
    ∀ i : Usize, i.val ≤ len.val → ∃ r, f i = ok r ∧ Found p l len.val i.val r := by
  have key : ∀ n (i : Usize), len.val - i.val = n → i.val ≤ len.val →
      ∃ r, f i = ok r ∧ Found p l len.val i.val r := by
    intro n
    induction n with
    | zero =>
      intro i hn hi
      exact ⟨none, hstop i (by omega), ⟨fun j h => (by cases h), fun k x hk hk' _ _ => by omega⟩⟩
    | succ n ih =>
      intro i hn hi
      obtain ⟨x, hx, hfi⟩ := hf i (by omega)
      cases hp : p x with
      | true =>
        refine ⟨some i, by rw [hfi, hp]; rfl, ⟨?_, ?_⟩⟩
        · intro j hj
          cases hj
          exact ⟨le_refl _, by omega, x, hx, hp⟩
        · intro k y hk _ _ _
          exact ⟨i, rfl, hk⟩
      | false =>
        obtain ⟨i1, hi1, hv⟩ := succ_of i len (by omega)
        obtain ⟨r, hr, hfound⟩ := ih i1 (by omega) (by omega)
        refine ⟨r, by rw [hfi, hp]; simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok, hr],
          ⟨?_, ?_⟩⟩
        · intro j hj
          obtain ⟨a, b, c⟩ := hfound.hit j hj
          exact ⟨by omega, b, c⟩
        · intro k y hk hk' hy hpy
          by_cases hki : k = i.val
          · subst hki
            rw [hx] at hy
            cases hy
            rw [hp] at hpy
            cases hpy
          · exact hfound.first k y (by omega) hk' hy hpy
  intro i hi
  exact key _ i rfl hi

/-- A scan for whether any row meets `p`. -/
theorem any_loop {α : Type _} (p : α → Bool) (l : List α) (len : Usize)
    (f : Usize → Result Bool)
    (hf : ∀ i : Usize, i.val < len.val → ∃ x, l[i.val]? = some x ∧
      f i = if p x then ok true else (do let i1 ← i + 1#usize; f i1))
    (hstop : ∀ i : Usize, len.val ≤ i.val → f i = ok false) :
    ∀ i : Usize, i.val ≤ len.val → ∃ b, f i = ok b ∧
      (b = false → ∀ (k : Nat) x, i.val ≤ k → k < len.val → l[k]? = some x → p x = false) ∧
      (b = true → ∃ k x, i.val ≤ k ∧ k < len.val ∧ l[k]? = some x ∧ p x = true) := by
  have key : ∀ n (i : Usize), len.val - i.val = n → i.val ≤ len.val → ∃ b, f i = ok b ∧
      (b = false → ∀ (k : Nat) x, i.val ≤ k → k < len.val → l[k]? = some x → p x = false) ∧
      (b = true → ∃ k x, i.val ≤ k ∧ k < len.val ∧ l[k]? = some x ∧ p x = true) := by
    intro n
    induction n with
    | zero =>
      intro i hn hi
      exact ⟨false, hstop i (by omega), fun _ k x hk hk' _ => by omega, fun h => by cases h⟩
    | succ n ih =>
      intro i hn hi
      obtain ⟨x, hx, hfi⟩ := hf i (by omega)
      cases hp : p x with
      | true =>
        exact ⟨true, by rw [hfi, hp]; rfl, fun h => (by cases h),
          fun _ => ⟨i.val, x, le_refl _, by omega, hx, hp⟩⟩
      | false =>
        obtain ⟨i1, hi1, hv⟩ := succ_of i len (by omega)
        obtain ⟨b, hb, hno, hyes⟩ := ih i1 (by omega) (by omega)
        refine ⟨b, by rw [hfi, hp]; simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok, hb],
          ?_, ?_⟩
        · intro hbf k y hk hk' hy
          by_cases hki : k = i.val
          · subst hki
            rw [hx] at hy
            cases hy
            exact hp
          · exact hno hbf k y (by omega) hk' hy
        · intro hbt
          obtain ⟨k, y, hk, hk', hy, hpy⟩ := hyes hbt
          exact ⟨k, y, by omega, hk', hy, hpy⟩
  intro i hi
  exact key _ i rfl hi

/-! ## `List.find?` from row facts -/

theorem find_eq_of {α : Type _} (p : α → Bool) (l : List α) (j : Nat) (x : α)
    (hx : l[j]? = some x) (hp : p x = true)
    (hfirst : ∀ (i : Nat) (y : α), i < j → l[i]? = some y → p y = false) :
    l.find? p = some x := by
  rw [List.find?_eq_some_iff_getElem]
  obtain ⟨hj, hjx⟩ := List.getElem?_eq_some_iff.1 hx
  refine ⟨hp, j, hj, hjx, ?_⟩
  intro i hi
  have := hfirst i l[i] hi (List.getElem?_eq_getElem (by omega))
  simp [this]

theorem find_none_of {α : Type _} (p : α → Bool) (l : List α)
    (h : ∀ (i : Nat) (y : α), l[i]? = some y → p y = false) : l.find? p = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  have := h i x (by rw [List.getElem?_eq_getElem hi, hix])
  simp [this]

/-- Two lists with the same rows meeting `p`, at the same places, find the
same first one. -/
theorem find_agree {α : Type _} (p : α → Bool) (l l' : List α)
    (h : ∀ (i : Nat) (y : α), l[i]? = some y → p y = true → l'[i]? = some y)
    (h' : ∀ (i : Nat) (y : α), l'[i]? = some y → p y = true → l[i]? = some y) :
    l.find? p = l'.find? p := by
  cases hf : l.find? p with
  | none =>
    symm
    apply find_none_of
    intro i y hy
    cases hpy : p y with
    | false => rfl
    | true =>
      have := h' i y hy hpy
      rw [List.find?_eq_none] at hf
      have hmem : y ∈ l := List.mem_of_getElem? this
      have := hf y hmem
      simp [hpy] at this
  | some x =>
    symm
    rw [List.find?_eq_some_iff_getElem] at hf
    obtain ⟨hpx, j, hj, hjx, hbefore⟩ := hf
    apply find_eq_of p l' j x (h j x (by rw [List.getElem?_eq_getElem hj, hjx]) hpx) hpx
    intro i y hi hy
    cases hpy : p y with
    | false => rfl
    | true =>
      have hl := h' i y hy hpy
      have hil : i < l.length := by
        obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 hl
        exact hlt
      have hyi : l[i] = y := by
        rw [List.getElem?_eq_getElem hil] at hl
        exact Option.some.inj hl
      have := hbefore i hi
      rw [hyi, hpy] at this
      cases this

/-- The relation a search's result has to `List.find?`. -/
theorem found_find {α : Type _} (p : α → Bool) (l : List α) (len : Nat) (r : Option Usize)
    (_hlen : len ≤ l.length) (h : Found p l len 0 r) :
    (l.take len).find? p = r.bind (fun j => l[j.val]?) := by
  cases r with
  | none =>
    apply find_none_of
    intro i y hy
    rw [List.getElem?_take] at hy
    split at hy
    · cases hpy : p y with
      | false => rfl
      | true =>
        obtain ⟨j, hj, _⟩ := h.first i y (Nat.zero_le _) (by omega) hy hpy
        cases hj
    · cases hy
  | some j =>
    obtain ⟨_, hj, x, hx, hpx⟩ := h.hit j rfl
    simp only [Option.bind_some, hx]
    apply find_eq_of p _ j.val x (by rw [List.getElem?_take]; simp [hj, hx]) hpx
    intro i y hi hy
    rw [List.getElem?_take] at hy
    split at hy
    · cases hpy : p y with
      | false => rfl
      | true =>
        obtain ⟨j', hj', hle⟩ := h.first i y (Nat.zero_le _) (by omega) hy hpy
        cases hj'
        omega
    · cases hy

/-! ## Addresses and octets -/

theorem ip_toNat (x : U32) : (ip x).toNat = x.val := by
  unfold ip
  have hx : x.val < 2 ^ 32 := x.hBounds
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hx

theorem ip_inj (a b : U32) : ip a = ip b ↔ a = b := by
  constructor
  · intro h
    have := congrArg UInt32.toNat h
    rw [ip_toNat, ip_toNat] at this
    exact (UScalar.eq_equiv a b).2 this
  · intro h
    rw [h]

theorem ip_and (a b : U32) : ip (a &&& b) = ip a &&& ip b := by
  apply UInt32.toNat_inj.1
  rw [UInt32.toNat_and, ip_toNat, ip_toNat, ip_toNat, UScalar.val_and]

theorem ip_eq_zero (a : U32) : ip a = 0 ↔ a = 0#u32 := by
  have : (0 : Dhcp.IPv4) = ip 0#u32 := rfl
  rw [this, ip_inj]

theorem oct_inj (a b : U8) : oct a = oct b ↔ a = b := by
  constructor
  · intro h
    unfold oct at h
    have hbv : a.bv = b.bv := by
      have := congrArg UInt8.toBitVec h
      simpa using this
    exact (UScalar.eq_equiv_bv_eq a b).2 hbv
  · intro h
    rw [h]

theorem octs_inj (a b : List U8) : octs a = octs b ↔ a = b := by
  constructor
  · intro h
    unfold octs at h
    exact List.map_injective_iff.2 (fun x y hxy => (oct_inj x y).1 hxy) h
  · intro h
    rw [h]

/-! ## Keys -/

theorem same_octets_loop_spec (a b : Slice U8) (heq : a.val.length = b.val.length) :
    ∀ i : Usize, i.val ≤ a.val.length →
      server.table.same_octets_loop a b i = ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
  have key : ∀ n (i : Usize), a.val.length - i.val = n → i.val ≤ a.val.length →
      server.table.same_octets_loop a b i = ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
    intro n
    induction n with
    | zero =>
      intro i hn hi
      rw [server.table.same_octets_loop]
      have hnlt : ¬ (i < Slice.len a) := fun h => by
        have := (UScalar.lt_equiv _ _).1 h
        rw [len_eq] at this
        omega
      have h1 : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      have h2 : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hnlt, h1, h2]
    | succ n ih =>
      intro i hn hi
      rw [server.table.same_octets_loop]
      have hlt : i < Slice.len a := (UScalar.lt_equiv _ _).2 (by rw [len_eq]; omega)
      have hia : i.val < a.val.length := by omega
      have hib : i.val < b.val.length := by omega
      rw [ite_eq_left hlt]
      simp only [index_of a i a.val[i.val] (List.getElem?_eq_getElem hia),
        index_of b i b.val[i.val] (List.getElem?_eq_getElem hib), bind_ok]
      have hcons : (a.val.drop i.val = b.val.drop i.val) ↔
          (a.val[i.val] = b.val[i.val] ∧ a.val.drop (i.val + 1) = b.val.drop (i.val + 1)) := by
        rw [List.drop_eq_getElem_cons hia, List.drop_eq_getElem_cons hib, List.cons.injEq]
      by_cases he : a.val[i.val] = b.val[i.val]
      · obtain ⟨i1, hi1, hv⟩ := succ_of i (Slice.len a) hlt
        have hne : (a.val[i.val] != b.val[i.val]) = false := by simp [he]
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
        rw [ih i1 (by omega) (by omega), hv]
        simp [hcons, he]
      · have hne : (a.val[i.val] != b.val[i.val]) = true := by simp [he]
        rw [hne]
        simp [hcons, he]
  intro i hi
  exact key _ i rfl hi

theorem same_octets_spec (a b : Slice U8) :
    server.table.same_octets a b = ok (decide (a.val = b.val)) := by
  unfold server.table.same_octets; dsimp only
  by_cases hl : a.val.length = b.val.length
  · have hne : (Slice.len a != Slice.len b) = false := by
      simp only [bne_eq_false_iff_eq]
      exact (UScalar.eq_equiv _ _).2 (by rw [len_eq, len_eq]; exact hl)
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [same_octets_loop_spec a b hl 0#usize (Nat.zero_le _)]
    rfl
  · have hne : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hl
      have := (UScalar.eq_equiv _ _).1 h
      rwa [len_eq, len_eq] at this
    rw [hne]
    have : a.val ≠ b.val := fun h => hl (by rw [h])
    simp [this]

theorem key_prefix (k : server.Key) (h : k.length.val ≤ 255) :
    ∃ s : Slice U8, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) k.octets { «end» := k.length } = ok s ∧
      s.val = k.octets.val.take k.length.val := by
  obtain ⟨s, hs, hv, _⟩ := okOf (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := k.length } k.octets.to_slice (by simp; omega))
  exact ⟨s, hs, by simpa using hv⟩

theorem take_len_eq (a b : List U8) (na nb : Nat) (ha : na ≤ a.length) (hb : nb ≤ b.length) :
    a.take na = b.take nb → na = nb := by
  intro h
  have := congrArg List.length h
  simp only [List.length_take] at this
  omega

theorem same_key_spec (a b : server.Key) (ha : a.length.val ≤ 255) (hb : b.length.val ≤ 255) :
    server.table.same_key a b = ok (decide (keyOf a = keyOf b)) := by
  have hal : a.length.val ≤ a.octets.val.length := by rw [a.octets.property]; exact ha
  have hbl : b.length.val ≤ b.octets.val.length := by rw [b.octets.property]; exact hb
  obtain ⟨sa, hsa, hva⟩ := key_prefix a ha
  obtain ⟨sb, hsb, hvb⟩ := key_prefix b hb
  have hoct : (a.length != b.length) = false → (keyOf a = keyOf b ↔
      (a.kind = b.kind ∧ (a.kind = .Hardware → a.htype = b.htype) ∧ sa.val = sb.val)) := by
    intro _
    rw [hva, hvb]
    unfold keyOf
    cases hka : a.kind <;> cases hkb : b.kind <;>
      simp [octs_inj, oct_inj]
  unfold server.table.same_key
  cases hka : a.kind <;> cases hkb : b.kind <;>
    simp only [server.table.same_kind, bind_ok, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      Bool.false_and]
  · -- client identifiers
    by_cases hl : a.length = b.length
    · have hne : (a.length != b.length) = false := by simp [hl]
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, hsa, hsb, bind_ok, same_octets_spec]
      have := hoct hne
      rw [hka, hkb] at this
      simp [this]
    · have hne : (a.length != b.length) = true := by simp [hl]
      rw [hne]
      simp only [↓reduceIte]
      have : keyOf a ≠ keyOf b := by
        intro h
        unfold keyOf at h
        rw [hka, hkb] at h
        simp only [Dhcp.ClientKey.clientId.injEq, octs_inj] at h
        exact hl ((UScalar.eq_equiv _ _).2 (take_len_eq _ _ _ _ hal hbl h))
      simp [this]
  · have : keyOf a ≠ keyOf b := by
      unfold keyOf
      rw [hka, hkb]
      simp
    simp [this]
  · have : keyOf a ≠ keyOf b := by
      unfold keyOf
      rw [hka, hkb]
      simp
    simp [this]
  · -- hardware keys
    by_cases ht : a.htype = b.htype
    · have hte : (a.htype != b.htype) = false := by simp [ht]
      rw [hte]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hl : a.length = b.length
      · have hne : (a.length != b.length) = false := by simp [hl]
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte, hsa, hsb, bind_ok, same_octets_spec]
        have := hoct hne
        rw [hka, hkb] at this
        simp [this, ht]
      · have hne : (a.length != b.length) = true := by simp [hl]
        rw [hne]
        simp only [↓reduceIte]
        have : keyOf a ≠ keyOf b := by
          intro h
          unfold keyOf at h
          rw [hka, hkb] at h
          simp only [Dhcp.ClientKey.hw.injEq, octs_inj] at h
          exact hl ((UScalar.eq_equiv _ _).2 (take_len_eq _ _ _ _ hal hbl h.2))
        simp [this]
    · have hte : (a.htype != b.htype) = true := by simp [ht]
      rw [hte]
      simp only [↓reduceIte]
      have : keyOf a ≠ keyOf b := by
        intro h
        unfold keyOf at h
        rw [hka, hkb] at h
        simp only [Dhcp.ClientKey.hw.injEq, oct_inj] at h
        exact ht h.1
      simp [this]

theorem mem_take_of {α : Type _} (l : List α) (n i : Nat) (x : α) (hi : i < n)
    (h : l[i]? = some x) : x ∈ l.take n := by
  have ht : (l.take n)[i]? = some x := by
    rw [List.getElem?_take, ite_eq_left hi, h]
  exact List.mem_of_getElem? ht

/-! ## Rows and clients -/

/-- Pool rows on distinct subnets. -/
def Distinct (pools : List server.config.Pool) : Prop :=
  ∀ (i j : Nat) (p q : server.config.Pool), pools[i]? = some p → pools[j]? = some q →
    p.network = q.network → i = j

theorem scoped_eq (pools : List server.config.Pool) (hd : Distinct pools) (i j : Usize)
    (ki kj : server.Key) (hi : i.val < pools.length) (hj : j.val < pools.length) :
    scopedOf pools i ki = scopedOf pools j kj ↔ i = j ∧ keyOf ki = keyOf kj := by
  unfold scopedOf networkOf
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  simp only [Option.map_some, Option.getD_some, Dhcp.ClientKey.scoped.injEq, ip_inj]
  constructor
  · intro ⟨hn, hk⟩
    refine ⟨?_, hk⟩
    exact (UScalar.eq_equiv _ _).2 (hd i.val j.val _ _ (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hj) hn)
  · intro ⟨he, hk⟩
    subst he
    exact ⟨rfl, hk⟩

theorem is_client_spec (pools : List server.config.Pool) (hd : Distinct pools)
    (b : server.Binding) (pool : Usize) (key : server.Key)
    (hbp : b.pool.val < pools.length) (hp : pool.val < pools.length)
    (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_client b pool key =
      ok (scopedOf pools b.pool b.key == scopedOf pools pool key) := by
  unfold server.table.is_client
  have hiff := scoped_eq pools hd b.pool pool b.key key hbp hp
  by_cases hpp : b.pool = pool
  · have hne : (b.pool != pool) = false := by simp [hpp]
    rw [hne, same_key_spec b.key key hb hk]
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq]
    apply Bool.eq_iff_iff.2
    rw [decide_eq_true_eq, beq_iff_eq, hiff]
    exact ⟨fun h => ⟨hpp, h⟩, fun h => h.2⟩
  · have hne : (b.pool != pool) = true := by simp [hpp]
    rw [hne]
    simp only [↓reduceIte, ok.injEq]
    apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, hiff]
    simp [hpp]

/-- The scoped key of row `b`. -/
abbrev keyAt (pools : List server.config.Pool) (b : server.Binding) : Dhcp.ClientKey :=
  scopedOf pools b.pool b.key

/-- Rows the server reads as bindings: on a pool, with a key it keeps. -/
def RowsOk (pools : List server.config.Pool) (l : List server.Binding) : Prop :=
  ∀ b ∈ l, b.pool.val < pools.length ∧ b.key.length.val ≤ 255

theorem binding_for_spec (pools : List server.config.Pool) (hd : Distinct pools)
    (rows : Slice server.Binding) (len pool : Usize) (key : server.Key)
    (hlen : len.val ≤ rows.val.length) (hrows : RowsOk pools (rows.val.take len.val))
    (hp : pool.val < pools.length) (hk : key.length.val ≤ 255) :
    ∃ r, server.table.binding_for rows len pool key = ok r ∧
      Found (fun b => keyAt pools b == scopedOf pools pool key) rows.val len.val 0 r := by
  unfold server.table.binding_for
  apply search_loop (f := server.table.binding_for_loop rows len pool key)
  · intro i hi
    have hlt : i < len := (UScalar.lt_equiv _ _).2 hi
    cases hx : rows.val[i.val]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hx
      omega
    | some x =>
      refine ⟨x, rfl, ?_⟩
      have hm := hrows x (mem_take_of _ _ _ _ hi hx)
      rw [server.table.binding_for_loop, ite_eq_left hlt]
      simp only [index_of rows i x hx, bind_ok, is_client_spec pools hd x pool key hm.1 hp hm.2 hk]
  · intro i hi
    have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    rw [server.table.binding_for_loop, ite_eq_right hnlt]
  · exact Nat.zero_le _

/-! ## Live leases -/

/-- `active`: a live lease whose expiry has not come at `now` seconds. -/
def live (b : server.Binding) (now : Nat) : Bool :=
  match b.state with
  | .Live =>
    match b.expires_s with
    | none => true
    | some t => decide (now < t.val)
  | .Released => false

theorem active_spec (b : server.Binding) (t : U64) :
    server.table.active b t = ok (live b t.val) := by
  rcases b with ⟨pool, key, hardware, address, expires, state, params⟩
  cases state <;> cases expires <;> simp [server.table.active, live]

theorem live_iff (b : server.Binding) (now : Nat) :
    (!(bindingOf b).released && Dhcp.ltT (some now) (bindingOf b).expiry) = live b now := by
  rcases b with ⟨pool, key, hardware, address, expires, state, params⟩
  cases state <;> cases expires <;> simp [bindingOf, live, Dhcp.ltT]

theorem active_of (db : Dhcp.ServerDb) (k : Dhcp.ClientKey) (b : server.Binding) (now : Nat)
    (h : db.binding k = some (bindingOf b)) :
    db.active now k = if live b now then some (bindingOf b) else none := by
  simp only [Dhcp.ServerDb.active, h, live_iff]

theorem bound_to_other_spec (pools : List server.config.Pool) (hd : Distinct pools)
    (b : server.Binding) (pool : Usize) (key : server.Key) (a : U32) (t : U64)
    (hbp : b.pool.val < pools.length) (hp : pool.val < pools.length)
    (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.bound_to_other b pool key a t =
      ok (live b t.val && (b.address == a) && !(keyAt pools b == scopedOf pools pool key)) := by
  unfold server.table.bound_to_other
  rw [active_spec, bind_ok]
  cases hl : live b t.val with
  | false => simp
  | true =>
    by_cases ha : b.address = a
    · subst ha
      simp [is_client_spec pools hd b pool key hbp hp hb hk]
    · have hne : (b.address != a) = true := by simp [ha]
      simp [hne, ha]

theorem bound_elsewhere_spec (pools : List server.config.Pool) (hd : Distinct pools)
    (rows : Slice server.Binding) (len pool : Usize) (key : server.Key) (a : U32) (t : U64)
    (hlen : len.val ≤ rows.val.length) (hrows : RowsOk pools (rows.val.take len.val))
    (hp : pool.val < pools.length) (hk : key.length.val ≤ 255) :
    ∃ e, server.table.bound_elsewhere rows len pool key a t = ok e ∧
      (e = false → ∀ b ∈ rows.val.take len.val, live b t.val = true → b.address = a →
        keyAt pools b = scopedOf pools pool key) := by
  unfold server.table.bound_elsewhere
  obtain ⟨e, he, hno, _⟩ := any_loop
    (fun b => live b t.val && (b.address == a) && !(keyAt pools b == scopedOf pools pool key))
    rows.val len (server.table.bound_elsewhere_loop rows len pool key a t)
    (by
      intro i hi
      have hlt : i < len := (UScalar.lt_equiv _ _).2 hi
      cases hx : rows.val[i.val]? with
      | none =>
        rw [List.getElem?_eq_none_iff] at hx
        omega
      | some x =>
        refine ⟨x, rfl, ?_⟩
        have hm := hrows x (mem_take_of _ _ _ _ hi hx)
        rw [server.table.bound_elsewhere_loop, ite_eq_left hlt]
        simp only [index_of rows i x hx, bind_ok,
          bound_to_other_spec pools hd x pool key a t hm.1 hp hm.2 hk])
    (by
      intro i hi
      have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
      rw [server.table.bound_elsewhere_loop, ite_eq_right hnlt])
    0#usize (Nat.zero_le _)
  refine ⟨e, he, ?_⟩
  intro hef b hb hlive haddr
  obtain ⟨k, hk', hkb⟩ := List.getElem_of_mem hb
  rw [List.length_take] at hk'
  have hkx : rows.val[k]? = some b := by
    rw [← hkb, List.getElem_take]
    exact List.getElem?_eq_getElem _
  have := hno hef k b (Nat.zero_le _) (by omega) hkx
  simp only [hlive, haddr, beq_self_eq_true, Bool.true_and, Bool.not_eq_eq_eq_not,
    Bool.not_false, beq_iff_eq] at this
  exact this

theorem declined_row_spec (rows : Slice server.Declined) (len : Usize) (a : U32)
    (hlen : len.val ≤ rows.val.length) :
    ∃ r, server.table.declined_row rows len a = ok r ∧
      Found (fun d => d.address == a) rows.val len.val 0 r := by
  unfold server.table.declined_row
  apply search_loop (f := server.table.declined_row_loop rows len a)
  · intro i hi
    have hlt : i < len := (UScalar.lt_equiv _ _).2 hi
    cases hx : rows.val[i.val]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hx
      omega
    | some x =>
      refine ⟨x, rfl, ?_⟩
      rw [server.table.declined_row_loop, ite_eq_left hlt]
      simp only [index_of rows i x hx, bind_ok]
      by_cases ha : x.address = a
      · simp [ha]
      · simp [ha]
  · intro i hi
    have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    rw [server.table.declined_row_loop, ite_eq_right hnlt]
  · exact Nat.zero_le _

theorem inactive_row_spec (rows : Slice server.Binding) (len : Usize) (t : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∃ r, server.table.inactive_row rows len t = ok r ∧
      Found (fun b => !live b t.val) rows.val len.val 0 r := by
  unfold server.table.inactive_row
  apply search_loop (f := server.table.inactive_row_loop rows len t)
  · intro i hi
    have hlt : i < len := (UScalar.lt_equiv _ _).2 hi
    cases hx : rows.val[i.val]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hx
      omega
    | some x =>
      refine ⟨x, rfl, ?_⟩
      rw [server.table.inactive_row_loop, ite_eq_left hlt]
      simp only [index_of rows i x hx, bind_ok, active_spec]
      cases live x t.val <;> rfl
  · intro i hi
    have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    rw [server.table.inactive_row_loop, ite_eq_right hnlt]
  · exact Nat.zero_le _

/-! ## Letting go of a client's offers -/

theorem set_take_succ {α : Type _} (l : List α) (k : Nat) (x : α) (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_take, List.length_set] at h1
    rw [List.getElem_take, List.getElem_set]
    by_cases hi : i = k
    · subst hi
      simp
    · have hik : i < k := by omega
      rw [ite_eq_right (Ne.symm hi), List.getElem_append_left (by simp; omega), List.getElem_take]

theorem drop_set_lt {α : Type _} (l : List α) (k n : Nat) (x : α) (h : k < n) :
    (l.set k x).drop n = l.drop n := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]

/-- What `drop_key_offers` keeps of an offer: one not of the key. -/
def keepOffer (key : server.Key) (o : server.Offer) : Bool :=
  match (server.table.same_key o.key key).match with
  | .ok b => !b
  | _ => true

theorem drop_key_offers_loop_spec (orig : List server.Offer) (len : Usize) (key : server.Key)
    (hlen : len.val ≤ orig.length) :
    ∀ n (rows : Slice server.Offer) (kept i : Usize), len.val - i.val = n →
      kept.val ≤ i.val → i.val ≤ len.val → rows.val.length = orig.length →
      rows.val.drop i.val = orig.drop i.val →
      rows.val.take kept.val = (orig.take i.val).filter (keepOffer key) →
      ∀ kept' rows', server.table.drop_key_offers_loop rows len key kept i = ok (kept', rows') →
        rows'.val.length = orig.length ∧ kept'.val ≤ len.val ∧
        rows'.val.take kept'.val = (orig.take len.val).filter (keepOffer key) := by
  intro n
  induction n with
  | zero =>
    intro rows kept i hn hki hi hrl hdrop htake kept' rows' h
    have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    rw [server.table.drop_key_offers_loop, ite_eq_right hnlt] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    have hil : i.val = len.val := by omega
    exact ⟨hrl, by omega, by rw [htake, hil]⟩
  | succ n ih =>
    intro rows kept i hn hki hi hrl hdrop htake kept' rows' h
    have hlt : i < len := (UScalar.lt_equiv _ _).2 (by omega)
    have hio : i.val < orig.length := by omega
    have hx : rows.val[i.val]? = some orig[i.val] := by
      have := congrArg (fun l => l[0]?) hdrop
      simp only [List.getElem?_drop, Nat.add_zero] at this
      rw [this, List.getElem?_eq_getElem hio]
    have htakei : orig.take (i.val + 1) = orig.take i.val ++ [orig[i.val]] :=
      List.take_succ_eq_append_getElem hio
    rw [server.table.drop_key_offers_loop, ite_eq_left hlt] at h
    simp only [index_of rows i _ hx, bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
    have hkeep : keepOffer key orig[i.val] = !b := by simp only [keepOffer, hb, Result.match.ok]
    obtain ⟨i1, hi1, hv⟩ := succ_of i len hlt
    cases b with
    | true =>
      simp only [↓reduceIte, hi1, bind_ok] at h
      refine ih rows kept i1 (by omega) (by omega) (by omega) hrl ?_ ?_ kept' rows' h
      · rw [hv, ← List.drop_drop, hdrop, List.drop_drop]
      · rw [htake, hv, htakei, List.filter_append]
        simp [hkeep]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hkr : kept.val < rows.val.length := by omega
      obtain ⟨s, hs, hsv⟩ := okOf (Slice.update_spec rows kept orig[i.val] hkr)
      obtain ⟨k1, hk1, hkv⟩ := succ_of kept len (by omega)
      simp only [hs, bind_ok, hk1, hi1] at h
      have hsl : s.val = rows.val.set kept.val orig[i.val] := by rw [hsv, Slice.set_val_eq]
      refine ih s k1 i1 (by omega) (by omega) (by omega) (by rw [hsl, List.length_set, hrl])
        ?_ ?_ kept' rows' h
      · rw [hsl, hv, drop_set_lt _ _ _ _ (by omega), ← List.drop_drop, hdrop,
          List.drop_drop]
      · rw [hsl, hkv, set_take_succ _ _ _ hkr, htake, hv, htakei, List.filter_append]
        simp [hkeep]

theorem drop_key_offers_spec (rows : Slice server.Offer) (len : Usize) (key : server.Key)
    (hlen : len.val ≤ rows.val.length) (kept : Usize) (rows' : Slice server.Offer)
    (h : server.table.drop_key_offers rows len key = ok (kept, rows')) :
    rows'.val.length = rows.val.length ∧ kept.val ≤ len.val ∧
      rows'.val.take kept.val = (rows.val.take len.val).filter (keepOffer key) :=
  drop_key_offers_loop_spec rows.val len key hlen _ rows 0#usize 0#usize rfl (le_refl _)
    (Nat.zero_le _) rfl rfl (by simp) kept rows' h

end DhcpServerTableR
