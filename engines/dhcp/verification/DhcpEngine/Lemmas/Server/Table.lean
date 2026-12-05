import DhcpEngine.Lemmas.Server.Pools
import DhcpEngine.Inv.Server.Frame

/-! # The server's tables as the spec's database

Facts about the translated tables (`engines/dhcp/src/server/table.rs`) that
every method of the server reads and writes its state through:

* `same_key` and `is_client` are equality of `keyOf`, `binding_for` is the
  first row of a client, `declined_row` the first row of an address;
* `DhcpServerView.dbOf` read from the tables (`dbFrom`): the binding of a
  pool's client is the row `binding_for` finds (`binding_for_db`);
* a row's state written back (`bindingIn_set`, `rowsOf_write`) and
  `mark_declined` (`mark_declined_spec`, `marked_*`) as changes of that
  database, and the invariant after them (`inv_update`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv

namespace DhcpServerTable

variable {M B O D J : Type}

/-! ## Client identities -/

theorem key_octets_length (k : server.Key) (h : k.length.val ≤ 255) :
    (k.octets.val.take k.length.val).length = k.length.val := by
  have hl : k.octets.val.length = 255 := k.octets.property
  rw [List.length_take]
  omega

theorem same_octets_spec (a b : Slice U8) :
    server.table.same_octets a b = ok (decide (a.val = b.val)) := by
  have hloop : ∀ (heq : a.val.length = b.val.length) k (i : Usize), a.val.length - i.val = k →
      i.val ≤ a.val.length →
      server.table.same_octets_loop a b i = ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
    intro heq k
    induction k with
    | zero =>
      intro i hk hi
      rw [server.table.same_octets_loop]
      have hnlt : ¬ (i < Slice.len a) := fun h => by
        have := (UScalar.lt_equiv _ _).1 h; rw [len_val] at this; omega
      have h1 : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      have h2 : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hnlt, h1, h2]
    | succ k ih =>
      intro i hk hi
      have hia : i.val < a.val.length := by omega
      have hib : i.val < b.val.length := by omega
      rw [server.table.same_octets_loop]
      have hlt : i < Slice.len a := (UScalar.lt_equiv _ _).2 (by rw [len_val]; exact hia)
      simp only [hlt, ↓reduceIte, index_ok a i hia, index_ok b i hib, bind_ok]
      rw [List.drop_eq_getElem_cons hia, List.drop_eq_getElem_cons hib]
      split
      · rename_i hb
        have hx : a.val[i.val] ≠ b.val[i.val] := bne_iff_ne.mp hb
        exact congrArg ok (decide_eq_false (fun h => hx (List.cons.inj h).1)).symm
      · rename_i hb
        have hx : a.val[i.val] = b.val[i.val] :=
          Decidable.byContradiction fun h => hb (bne_iff_ne.mpr h)
        obtain ⟨i2, hi2, hi2v⟩ := usize_succ i (by scalar_tac)
        rw [hi2, bind_ok, ih i2 (by omega) (by omega), hi2v]
        exact congrArg ok (decide_eq_decide.mpr
          ⟨fun h => List.cons_eq_cons.mpr ⟨hx, h⟩, fun h => (List.cons.inj h).2⟩)
  unfold server.table.same_octets
  by_cases hlen : a.val.length = b.val.length
  · have hl : Slice.len a = Slice.len b := UScalar.eq_of_val_eq (by rw [len_val, len_val, hlen])
    simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hloop hlen _ 0#usize rfl (Nat.zero_le _)]
    simp
  · have hl : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro he; apply hlen
      have := congrArg UScalar.val he
      rwa [len_val, len_val] at this
    have hne : a.val ≠ b.val := fun h => hlen (congrArg List.length h)
    simp [hl, hne]

theorem key_prefix (k : server.Key) (h : k.length.val ≤ 255) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) k.octets { «end» := k.length } = ok s ∧
      s.val = k.octets.val.take k.length.val := by
  have hl := k.octets.property
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  have hle : k.length.val ≤ (Array.to_slice k.octets).length := by
    simp [Array.to_slice, Slice.length]; simp at hl; omega
  simp only [hle, ↓reduceIte, Result.ok.injEq, exists_eq_left']
  simp [Array.to_slice, List.slice]

/-- `same_key` is equality of the spec's client identities. -/
theorem same_key_spec (a b : server.Key) (ha : a.length.val ≤ 255) (hb : b.length.val ≤ 255) :
    server.table.same_key a b = ok (decide (keyOf a = keyOf b)) := by
  obtain ⟨sa, hsa, hsav⟩ := key_prefix a ha
  obtain ⟨sb, hsb, hsbv⟩ := key_prefix b hb
  have hla := key_octets_length a ha
  have hlb := key_octets_length b hb
  -- the octets agree exactly when the prefixes are equal, which forces equal lengths
  have hoct : (a.length = b.length ∧ sa.val = sb.val) ↔
      octs (a.octets.val.take a.length.val) = octs (b.octets.val.take b.length.val) := by
    rw [octs_inj, ← hsav, ← hsbv]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨UScalar.eq_of_val_eq ?_, h⟩
      rw [← hla, ← hlb, ← hsav, ← hsbv, h]
  unfold server.table.same_key keyOf
  cases hka : a.kind <;> cases hkb : b.kind <;>
    simp only [server.table.same_kind, bind_ok, ↓reduceIte, Bool.false_eq_true,
      reduceCtorEq, decide_false, Bool.true_and, Bool.false_and]
  · -- client identifiers
    by_cases hl : a.length = b.length
    · have hbne : (a.length != b.length) = false := by simp [hl]
      rw [hbne]
      simp only [Bool.false_eq_true, ↓reduceIte, hsa, hsb, bind_ok, same_octets_spec]
      simp only [Dhcp.ClientKey.clientId.injEq]
      exact congrArg ok (decide_eq_decide.mpr ⟨fun h => hoct.mp ⟨hl, h⟩, fun h => (hoct.mpr h).2⟩)
    · rw [bne_iff_ne.mpr hl]
      simp only [↓reduceIte]
      simp only [Dhcp.ClientKey.clientId.injEq]
      exact congrArg ok (decide_eq_false (fun h => hl (hoct.mpr h).1)).symm
  · -- hardware addresses
    by_cases ht : a.htype = b.htype
    · have hbt : (a.htype != b.htype) = false := by simp [ht]
      rw [hbt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hl : a.length = b.length
      · have hbne : (a.length != b.length) = false := by simp [hl]
        rw [hbne]
        simp only [Bool.false_eq_true, ↓reduceIte, hsa, hsb, bind_ok, same_octets_spec]
        simp only [Dhcp.ClientKey.hw.injEq]
        exact congrArg ok (decide_eq_decide.mpr
          ⟨fun h => ⟨by rw [ht], hoct.mp ⟨hl, h⟩⟩, fun h => (hoct.mpr h.2).2⟩)
      · rw [bne_iff_ne.mpr hl]
        simp only [↓reduceIte]
        simp only [Dhcp.ClientKey.hw.injEq]
        exact congrArg ok (decide_eq_false (fun h => hl (hoct.mpr h.2).1)).symm
    · rw [bne_iff_ne.mpr ht]
      simp only [↓reduceIte]
      simp only [Dhcp.ClientKey.hw.injEq]
      exact congrArg ok (decide_eq_false (fun h => ht (oct_inj.mp h.1))).symm

theorem is_client_spec (b : server.Binding) (p : Usize) (key : server.Key)
    (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_client b p key = ok (decide (b.pool = p ∧ keyOf b.key = keyOf key)) := by
  unfold server.table.is_client
  by_cases hp : b.pool = p
  · simp [hp, same_key_spec b.key key hb hk]
  · have hbp : (b.pool != p) = true := by simpa using hp
    simp [hbp, hp]

/-! ## `binding_for` and `declined_row` -/

/-- `binding_for` is the first of the first `len` rows that is the binding
of `key` on pool row `p`. -/
theorem binding_for_spec (rows : Slice server.Binding) (len p : Usize) (key : server.Key)
    (hlen : len.val ≤ rows.val.length)
    (hkeys : ∀ b ∈ rows.val.take len.val, b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    ∃ o, server.table.binding_for rows len p key = ok o ∧
      FirstFrom rows.val len.val 0 (fun b => b.pool = p ∧ keyOf b.key = keyOf key) o := by
  have hloop : ∀ n (i : Usize), len.val - i.val = n → ∃ o,
      server.table.binding_for_loop rows len p key i = ok o ∧
      FirstFrom rows.val len.val i.val (fun b => b.pool = p ∧ keyOf b.key = keyOf key) o := by
    intro n
    induction n with
    | zero =>
      intro i hn
      refine ⟨none, ?_, FirstFrom.stop (by omega)⟩
      rw [server.table.binding_for_loop]
      have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
      simp [hnlt]
    | succ n ih =>
      intro i hn
      have hil : i.val < len.val := by omega
      have hi : i.val < rows.val.length := by omega
      have hbk : rows.val[i.val].key.length.val ≤ 255 :=
        hkeys _ (by rw [List.mem_iff_getElem]; exact ⟨i.val, by simp; omega, by simp⟩)
      rw [server.table.binding_for_loop]
      have hlt : i < len := (UScalar.lt_equiv _ _).2 hil
      simp only [hlt, ↓reduceIte, index_ok rows i hi, bind_ok,
        is_client_spec _ p key hbk hk]
      by_cases hP : rows.val[i.val].pool = p ∧ keyOf rows.val[i.val].key = keyOf key
      · simp only [hP, and_self, decide_true, ↓reduceIte]
        exact ⟨some i, rfl, FirstFrom.here hil hi hP⟩
      · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨i2, hi2, hi2v⟩ := usize_succ i (by scalar_tac)
        rw [hi2, bind_ok]
        obtain ⟨o, ho, hf⟩ := ih i2 (by omega)
        refine ⟨o, ho, FirstFrom.next (fun _ => hP) ?_⟩
        rwa [hi2v] at hf
  exact hloop _ 0#usize rfl

/-- `declined_row` is the first of the first `len` rows of `address`. -/
theorem declined_row_spec (rows : Slice server.Declined) (len : Usize) (address : U32)
    (hlen : len.val ≤ rows.val.length) :
    ∃ o, server.table.declined_row rows len address = ok o ∧
      FirstFrom rows.val len.val 0 (fun d => d.address = address) o := by
  have hloop : ∀ n (i : Usize), len.val - i.val = n → ∃ o,
      server.table.declined_row_loop rows len address i = ok o ∧
      FirstFrom rows.val len.val i.val (fun d => d.address = address) o := by
    intro n
    induction n with
    | zero =>
      intro i hn
      refine ⟨none, ?_, FirstFrom.stop (by omega)⟩
      rw [server.table.declined_row_loop]
      have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
      simp [hnlt]
    | succ n ih =>
      intro i hn
      have hil : i.val < len.val := by omega
      have hi : i.val < rows.val.length := by omega
      rw [server.table.declined_row_loop]
      have hlt : i < len := (UScalar.lt_equiv _ _).2 hil
      simp only [hlt, ↓reduceIte, index_ok rows i hi, bind_ok]
      by_cases hP : rows.val[i.val].address = address
      · simp only [hP, ↓reduceIte]
        exact ⟨some i, rfl, FirstFrom.here hil hi hP⟩
      · simp only [hP, ↓reduceIte]
        obtain ⟨i2, hi2, hi2v⟩ := usize_succ i (by scalar_tac)
        rw [hi2, bind_ok]
        obtain ⟨o, ho, hf⟩ := ih i2 (by omega)
        refine ⟨o, ho, FirstFrom.next (fun _ => hP) ?_⟩
        rwa [hi2v] at hf
  exact hloop _ 0#usize rfl

/-! ## The database from the tables -/

/-- The binding of client key `k` among binding rows `rows`. -/
def bindingIn (pools : List server.config.Pool) (rows : List server.Binding) (k : Dhcp.ClientKey) :
    Option Dhcp.Binding :=
  (rows.find? (fun b => scopedOf pools b.pool b.key == k)).map bindingOf

/-- Whether declined rows `decl` hold address `a`. -/
def unavailableIn (decl : List server.Declined) (a : Dhcp.IPv4) : Prop :=
  ∃ d ∈ decl, ip d.address = a

/-- When declined rows `decl` declined address `a`. -/
def declinedAtIn (decl : List server.Declined) (a : Dhcp.IPv4) : Option Nat :=
  (decl.find? (fun d => ip d.address == a)).map (fun d => d.at_s.val)

theorem dbOf_binding (inst : server.Memory M B O D J) (s : server.Server M B O D J) :
    (dbOf inst s).binding = bindingIn s.config.pools.val (rowsOf inst s) := rfl

theorem dbOf_unavailable (inst : server.Memory M B O D J)
    (s : server.Server M B O D J) :
    (dbOf inst s).unavailable = unavailableIn (declinedOf inst s) := rfl

theorem dbOf_declinedAt (inst : server.Memory M B O D J)
    (s : server.Server M B O D J) :
    (dbOf inst s).declinedAt = declinedAtIn (declinedOf inst s) := rfl

/-- The scoped key of a row on a pool of the configuration. -/
theorem scopedOf_row {pools : List server.config.Pool} {pool : Usize} (k : server.Key)
    (h : pool.val < pools.length) :
    scopedOf pools pool k = .scoped (ip pools[pool.val].network) (keyOf k) := by
  simp [scopedOf, networkOf, List.getElem?_eq_getElem h]

/-- On a sound configuration, a row on a pool is the client `key` of pool
row `p` exactly when it has `p` and `key`. -/
theorem scopedOf_eq_iff {c : server.config.Config} (hs : server.config.sound c = ok true)
    {b : server.Binding} (hb : b.pool.val < c.pools.val.length) {p : Usize}
    (hp : p.val < c.pools.val.length) (key : server.Key) :
    scopedOf c.pools.val b.pool b.key = .scoped (ip c.pools.val[p.val].network) (keyOf key) ↔
      (b.pool = p ∧ keyOf b.key = keyOf key) := by
  rw [scopedOf_row _ hb, Dhcp.ClientKey.scoped.injEq, ip_inj]
  constructor
  · rintro ⟨hn, hk⟩
    exact ⟨UScalar.eq_of_val_eq (network_inj hs hb hp hn), hk⟩
  · rintro ⟨hn, hk⟩
    subst hn
    exact ⟨rfl, hk⟩

/-- The binding of a client of pool row `p` is the row `binding_for`
finds. -/
theorem binding_for_db {inst : server.Memory M B O D J}
    {config : server.config.Config} {s : server.Server M B O D J} (hinv : Inv inst config s)
    {sb : Slice server.Binding}
    (hsb : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.arenas.bindings = ok sb)
    {p : Usize} (hp : p.val < config.pools.val.length) (key : server.Key)
    (hk : key.length.val ≤ 255) :
    ∃ o, server.table.binding_for sb s.bindings_len p key = ok o ∧
      match o with
      | none => (dbOf inst s).binding (.scoped (ip config.pools.val[p.val].network) (keyOf key)) = none
      | some j => ∃ hj : j.val < (rowsOf inst s).length,
          scopedOf config.pools.val (rowsOf inst s)[j.val].pool (rowsOf inst s)[j.val].key =
            .scoped (ip config.pools.val[p.val].network) (keyOf key) ∧
          (∀ x ∈ (rowsOf inst s).take j.val, scopedOf config.pools.val x.pool x.key ≠
            .scoped (ip config.pools.val[p.val].network) (keyOf key)) ∧
          (dbOf inst s).binding (.scoped (ip config.pools.val[p.val].network) (keyOf key)) =
            some (bindingOf (rowsOf inst s)[j.val]) := by
  have hview := viewOf_ok hsb
  have hrows : rowsOf inst s = sb.val.take s.bindings_len.val := by
    simp only [rowsOf, hview]
  have hlen : s.bindings_len.val ≤ sb.val.length := by
    have := hinv.blen; rwa [hview] at this
  have hkeys : ∀ b ∈ sb.val.take s.bindings_len.val, b.key.length.val ≤ 255 := by
    intro b hb; rw [← hrows] at hb; exact (hinv.rows b hb).key
  obtain ⟨o, ho, hf⟩ := binding_for_spec sb s.bindings_len p key hlen hkeys hk
  refine ⟨o, ho, ?_⟩
  have hcfg : s.config = config := hinv.cfg
  -- the spec's search and the Rust search agree on every row in use
  have hcongr : bindingIn config.pools.val (rowsOf inst s)
      (.scoped (ip config.pools.val[p.val].network) (keyOf key)) =
      ((sb.val.take s.bindings_len.val).find?
        (fun b => decide (b.pool = p ∧ keyOf b.key = keyOf key))).map bindingOf := by
    unfold bindingIn
    rw [hrows, find?_congr_mem]
    intro b hb
    have hbp := (hinv.rows b (hrows ▸ hb)).pool
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact scopedOf_eq_iff hinv.sound hbp hp key
  have hdb : (dbOf inst s).binding (.scoped (ip config.pools.val[p.val].network) (keyOf key)) =
      ((sb.val.take s.bindings_len.val).find?
        (fun b => decide (b.pool = p ∧ keyOf b.key = keyOf key))).map bindingOf := by
    rw [dbOf_binding, hcfg, hcongr]
  rw [hdb, find?_of_firstFrom hf hlen]
  cases o with
  | none => rfl
  | some j =>
    have hbefore := FirstFrom.before hf
    obtain ⟨-, hjn, hjl, ⟨hjP, -⟩⟩ := hf
    have hjr : j.val < (rowsOf inst s).length := by rw [hrows]; simp; omega
    have hget : (rowsOf inst s)[j.val] = sb.val[j.val] := by simp [hrows]
    have hbp := (hinv.rows _ (List.getElem_mem hjr)).pool
    refine ⟨hjr, ?_, ?_, ?_⟩
    · rw [scopedOf_eq_iff hinv.sound hbp hp key, hget]; exact hjP
    · intro x hx hxe
      have hxr : x ∈ rowsOf inst s := List.mem_of_mem_take hx
      have hxp := (hinv.rows x hxr).pool
      rw [scopedOf_eq_iff hinv.sound hxp hp key] at hxe
      rw [hrows, List.take_take, Nat.min_eq_left (Nat.le_of_lt hjn)] at hx
      exact hbefore x hx hxe
    · simp [hget, List.getElem?_eq_getElem hjl]

/-- The held offer of address `a` among offer rows `offers`. -/
def offeredIn (pools : List server.config.Pool) (offers : List server.Offer) (a : Dhcp.IPv4) :
    Option Dhcp.ClientKey :=
  (offers.find? (fun o => ip o.address == a)).map (fun o => scopedOf pools o.pool o.key)

/-- The database the tables in use are. -/
def dbFrom (pools : List server.config.Pool) (rows : List server.Binding)
    (offers : List server.Offer) (decl : List server.Declined) : Dhcp.ServerDb where
  binding := bindingIn pools rows
  unavailable := unavailableIn decl
  offered := offeredIn pools offers
  declinedAt := declinedAtIn decl

theorem dbOf_eq (inst : server.Memory M B O D J) (s : server.Server M B O D J) :
    dbOf inst s = dbFrom s.config.pools.val (rowsOf inst s) (offersOf inst s) (declinedOf inst s) :=
  rfl

/-- Two states with the same configuration and tables are one database. -/
theorem dbOf_congr {inst : server.Memory M B O D J} {s s' : server.Server M B O D J}
    (hc : s'.config = s.config) (hb : rowsOf inst s' = rowsOf inst s)
    (ho : offersOf inst s' = offersOf inst s) (hd : declinedOf inst s' = declinedOf inst s) :
    dbOf inst s' = dbOf inst s := by
  rw [dbOf_eq, dbOf_eq, hc, hb, ho, hd]

/-! ## A row's state written back -/

/-- The binding of every key after row `j`, the first row of its client,
is replaced by `v` of the same client. -/
theorem bindingIn_set {pools : List server.config.Pool} {rows : List server.Binding} {j : Nat}
    (hj : j < rows.length) {v : server.Binding}
    (hv : scopedOf pools v.pool v.key = scopedOf pools rows[j].pool rows[j].key)
    (hfirst : ∀ x ∈ rows.take j,
      scopedOf pools x.pool x.key ≠ scopedOf pools rows[j].pool rows[j].key)
    (k : Dhcp.ClientKey) :
    bindingIn pools (rows.set j v) k =
      if k = scopedOf pools rows[j].pool rows[j].key then some (bindingOf v)
      else bindingIn pools rows k := by
  unfold bindingIn
  rw [find?_set hj (by simp only [hv])]
  by_cases hk : k = scopedOf pools rows[j].pool rows[j].key
  · subst hk
    rw [ite_eq_left ⟨beq_self_eq_true _, fun x hx => beq_eq_false_iff_ne.mpr (hfirst x hx)⟩,
      ite_eq_left rfl]
    rfl
  · rw [ite_eq_right (fun h => hk (beq_iff_eq.mp h.1).symm), ite_eq_right hk]

/-- A released row is the spec's binding marked released. -/
theorem bindingOf_released (b : server.Binding) :
    bindingOf { b with state := .Released } = { bindingOf b with released := true } := rfl

/-- The rows in use after row `j` of the arena is written back. -/
theorem rowsOf_write {inst : server.Memory M B O D J}
    {s s' : server.Server M B O D J} {sb : Slice server.Binding}
    {back : Slice server.Binding → B}
    (hview : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings = sb.val)
    (hback : ∀ t : Slice server.Binding, t.val.length = sb.val.length →
      viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst (back t) = t.val)
    (j : Usize) (v : server.Binding)
    (h' : s'.arenas.bindings = back (sb.set j v)) (hl : s'.bindings_len = s.bindings_len) :
    rowsOf inst s' = (rowsOf inst s).set j.val v ∧
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s'.arenas.bindings).length =
        (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings).length := by
  have hw : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s'.arenas.bindings =
      sb.val.set j.val v := by
    rw [h', hback _ (by simp)]
    simp
  refine ⟨?_, ?_⟩
  · unfold rowsOf
    rw [hw, hl, hview, List.take_set]
  · rw [hw, hview, List.length_set]

/-! ## `mark_declined` -/

/-- A declined row of address `a` marked at `t`. -/
structure DeclinedIs (d : server.Declined) (a : U32) (t : U64) : Prop where
  address : d.address = a
  at_s : d.at_s = t

/-- The declined rows `new` are `old` with address `a` marked at `t`: the
first row of `a` restamped, or a new last row. -/
def Marked (old new : List server.Declined) (a : U32) (t : U64) : Prop :=
  (∃ i, ∃ h : i < old.length, old[i].address = a ∧ (∀ x ∈ old.take i, x.address ≠ a) ∧
     new = old.set i { old[i] with at_s := t }) ∨
  ((∀ x ∈ old, x.address ≠ a) ∧ ∃ e, DeclinedIs e a t ∧ new = old ++ [e])

theorem mark_declined_spec (rows : Slice server.Declined) (len : Usize) (a : U32) (t : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∃ o rows', server.table.mark_declined rows len a t = ok (o, rows') ∧
      rows'.val.length = rows.val.length ∧
      match o with
      | none => rows' = rows ∧ rows.val.length ≤ len.val ∧
          ∀ x ∈ rows.val.take len.val, x.address ≠ a
      | some n => n.val ≤ rows.val.length ∧
          Marked (rows.val.take len.val) (rows'.val.take n.val) a t := by
  obtain ⟨o, ho, hf⟩ := declined_row_spec rows len a hlen
  unfold server.table.mark_declined
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only
    by_cases hlt : len < Slice.len rows
    · have hl : len.val < rows.val.length := by
        have := (UScalar.lt_equiv _ _).1 hlt; rwa [len_val] at this
      simp only [hlt, ↓reduceIte]
      -- the row the code writes
      generalize hU : Slice.update rows len _ = U
      obtain ⟨e, hU, he⟩ : ∃ e : server.Declined, Slice.update rows len e = U ∧
          DeclinedIs e a t := ⟨_, hU, { address := rfl, at_s := rfl }⟩
      subst hU
      obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Slice.update_spec rows len e hl)
      obtain ⟨n, hn, hnv⟩ := usize_succ len (by scalar_tac)
      rw [hr1, bind_ok, hn, bind_ok]
      refine ⟨some n, r1, rfl, ⟨by rw [hr1v]; simp, by omega, Or.inr ⟨?_, e, he, ?_⟩⟩⟩
      · intro x hx hxa
        obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
        rw [List.getElem_take] at hjx
        simp only [List.length_take] at hj
        exact hf j (by omega) (Nat.zero_le _) (by omega) (hjx ▸ hxa)
      · rw [hr1v, hnv, Slice.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega),
          List.take_set_of_le (Nat.le_refl _)]
        simp
    · simp only [hlt, ↓reduceIte]
      refine ⟨none, rows, rfl, ⟨rfl, rfl, ?_, ?_⟩⟩
      · have : ¬ len.val < rows.val.length := by
          intro hl; exact hlt ((UScalar.lt_equiv _ _).2 (by rwa [len_val]))
        omega
      · intro x hx hxa
        obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
        rw [List.getElem_take] at hjx
        simp only [List.length_take] at hj
        exact hf j (by omega) (Nat.zero_le _) (by omega) (hjx ▸ hxa)
  | some i =>
    obtain ⟨-, hin, hil, ⟨hiP, hib⟩⟩ := hf
    obtain ⟨⟨d, back⟩, hm, hd, hback⟩ := ok_of_spec (Slice.index_mut_usize_spec rows i hil)
    dsimp only
    rw [hm, bind_ok]
    refine ⟨some len, back { d with at_s := t }, rfl, ⟨by rw [hback]; simp, hlen, Or.inl ?_⟩⟩
    have hit : i.val < (rows.val.take len.val).length := by simp; omega
    refine ⟨i.val, hit, by simpa using hiP, ⟨?_, ?_⟩⟩
    · intro x hx hxa
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hin)] at hx
      obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take] at hjx
      simp only [List.length_take] at hj
      exact hib j (by omega) (Nat.zero_le _) (by omega) (hjx ▸ hxa)
    · rw [hback, hd, Slice.set_val_eq, List.take_set]
      simp

theorem unavailableIn_iff (decl : List server.Declined) (x : Dhcp.IPv4) :
    unavailableIn decl x ↔ x ∈ decl.map (fun d => ip d.address) := by
  simp [unavailableIn]

theorem marked_unavailable {old new : List server.Declined} {a : U32} {t : U64}
    (hm : Marked old new a t) (x : Dhcp.IPv4) :
    unavailableIn new x ↔ unavailableIn old x ∨ ip a = x := by
  rw [unavailableIn_iff, unavailableIn_iff]
  rcases hm with ⟨i, hi, hia, ⟨-, hn⟩⟩ | ⟨-, e, he, hn⟩
  · have hmap : new.map (fun d => ip d.address) = old.map (fun d => ip d.address) := by
      rw [hn, List.map_set]
      have : ip ({ old[i] with at_s := t } : server.Declined).address =
          (old.map (fun d => ip d.address))[i]'(by simpa using hi) := by simp
      rw [this, List.set_getElem_self]
    rw [hmap]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · rw [← h, ← hia]; exact List.mem_map_of_mem (List.getElem_mem hi)
  · rw [hn]; simp [eq_comm, he.address]

theorem marked_declinedAt {old new : List server.Declined} {a : U32} {t : U64}
    (hm : Marked old new a t) (x : Dhcp.IPv4) :
    declinedAtIn new x = if ip a = x then some t.val else declinedAtIn old x := by
  unfold declinedAtIn
  rcases hm with ⟨i, hi, hia, ⟨hib, hn⟩⟩ | ⟨hall, e, he, hn⟩
  · rw [hn, find?_set hi (by simp)]
    by_cases hx : ip a = x
    · have hc : (ip old[i].address == x) = true ∧
          ∀ y ∈ old.take i, (ip y.address == x) = false :=
        ⟨by rw [hia, hx]; exact beq_self_eq_true x, fun y hy => by
          rw [beq_eq_false_iff_ne, ne_eq, ← hx, ip_inj]; exact hib y hy⟩
      rw [ite_eq_left hc, ite_eq_left hx]
      rfl
    · rw [ite_eq_right (fun h => hx (by rw [← hia]; simpa using h.1)), ite_eq_right hx]
  · rw [hn, List.find?_append]
    by_cases hx : ip a = x
    · have hnone : old.find? (fun d => ip d.address == x) = none := by
        rw [List.find?_eq_none]
        intro y hy
        simp only [beq_iff_eq, ← hx, ip_inj]
        exact hall y hy
      rw [hnone, ite_eq_left hx]
      simp [hx, he.address, he.at_s]
    · rw [ite_eq_right hx]
      simp [hx, he.address]

theorem marked_pairwise {old new : List server.Declined} {a : U32} {t : U64}
    (hm : Marked old new a t) (hp : old.Pairwise (fun x y => x.address ≠ y.address)) :
    new.Pairwise (fun x y => x.address ≠ y.address) := by
  rcases hm with ⟨i, hi, -, ⟨-, hn⟩⟩ | ⟨hall, e, he, hn⟩
  · have hmap : new.map (fun d => d.address) = old.map (fun d => d.address) := by
      rw [hn, List.map_set]
      have : ({ old[i] with at_s := t } : server.Declined).address =
          (old.map (fun d => d.address))[i]'(by simpa using hi) := by simp
      rw [this, List.set_getElem_self]
    have h1 : (old.map (fun d => d.address)).Pairwise (· ≠ ·) :=
      (List.pairwise_map (f := fun d : server.Declined => d.address) (R := (· ≠ ·))).mpr hp
    rw [← hmap] at h1
    exact (List.pairwise_map (f := fun d : server.Declined => d.address) (R := (· ≠ ·))).mp h1
  · rw [hn, List.pairwise_append]
    refine ⟨hp, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    rw [hy, he.address]
    exact hall x hx

/-- A mark at `t` keeps every row's mark at or before `n` when `t` is. -/
theorem marked_times {old new : List server.Declined} {a : U32} {t : U64} {n : Nat}
    (hm : Marked old new a t) (hp : ∀ x ∈ old, x.at_s.val ≤ n) (ht : t.val ≤ n) :
    ∀ x ∈ new, x.at_s.val ≤ n := by
  rcases hm with ⟨i, hi, -, ⟨-, hn⟩⟩ | ⟨-, e, he, hn⟩
  · rw [hn]
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact hp x hx
    · subst hx; exact ht
  · rw [hn]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hp x hx
    · simp only [List.mem_singleton] at hx
      rw [hx, he.at_s]; exact ht

/-! ## The invariant after a notice -/

/-- The invariant after a change that keeps the configuration, the clock and
the offers, keeps the binding rows or changes one row's state, and keeps
the declined rows or marks one address. -/
theorem inv_update {inst : server.Memory M B O D J} {config : server.config.Config}
    {s s' : server.Server M B O D J} (hinv : Inv inst config s)
    (hcfg : s'.config = s.config) (hnow : s'.now_ms = s.now_ms)
    (hrows : rowsOf inst s' = rowsOf inst s ∨ ∃ j, ∃ hj : j < (rowsOf inst s).length,
      ∃ st, rowsOf inst s' = (rowsOf inst s).set j { (rowsOf inst s)[j] with state := st })
    (hblen : s'.bindings_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s'.arenas.bindings).length)
    (hoffers : offersOf inst s' = offersOf inst s)
    (holen : s'.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s'.arenas.offers).length)
    (hdecl : declinedOf inst s' = declinedOf inst s ∨
      ∃ a t, t.val ≤ nowOf s ∧ Marked (declinedOf inst s) (declinedOf inst s') a t)
    (hdlen : s'.declined_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s'.arenas.declined).length)
    (hjoined : s'.arenas.joined = s.arenas.joined)
    (hmax : s'.declined_outside_max = s.declined_outside_max)
    (harena : (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s'.arenas.declined).length =
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).length)
    (hout : (declinedOf inst s').countP (fun d => outside config.pools.val (ip d.address)) ≤
      s'.declined_outside_max.val) :
    Inv inst config s' := by
  have hn : nowOf s' = nowOf s := by simp [nowOf, hnow]
  have hkeys := hinv.keys
  refine DhcpServerInvFrame.inv_frame inst hinv
    [.bindingsLen, .offersLen, .declinedLen, .arenasBindings, .arenasOffers, .arenasDeclined]
    (by
      intro p hp
      cases p with
      | nowMs => exact hnow
      | declinedOutsideMax => exact hmax
      | config => exact hcfg
      | arenasJoined => exact hjoined
      | _ => exact absurd (by decide) hp)
    ?_
  intro f hf
  cases f with
  | blen => exact hblen
  | olen => exact holen
  | dlen => exact hdlen
  | rows =>
    intro b hb
    rw [hn]
    rcases hrows with hr | ⟨j, hj, st, hr⟩
    · exact hinv.rows b (hr ▸ hb)
    · rw [hr] at hb
      rcases List.mem_or_eq_of_mem_set hb with hb | hb
      · exact hinv.rows b hb
      · have h0 := hinv.rows _ (List.getElem_mem hj)
        subst hb
        exact
          { pool := h0.pool
            key := h0.key
            count := h0.count
            entries := h0.entries
            codes := h0.codes
            expiry := h0.expiry
            vendor := h0.vendor }
  | offers =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rw [hoffers]; exact hinv.offers
  | keys =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rcases hrows with hr | ⟨j, hj, st, hr⟩
    · rw [hr]; exact hkeys
    · rw [hr]
      have hmap : ((rowsOf inst s).set j { (rowsOf inst s)[j] with state := st }).map
            (fun b => scopedOf config.pools.val b.pool b.key) =
          (rowsOf inst s).map (fun b => scopedOf config.pools.val b.pool b.key) := by
        rw [List.map_set]
        have : scopedOf config.pools.val
              ({ (rowsOf inst s)[j] with state := st } : server.Binding).pool
              ({ (rowsOf inst s)[j] with state := st } : server.Binding).key =
            ((rowsOf inst s).map (fun b => scopedOf config.pools.val b.pool b.key))[j]'(by
              simpa using hj) := by simp
        rw [this, List.set_getElem_self]
      have h1 := (List.pairwise_map (f := fun b : server.Binding => scopedOf config.pools.val b.pool b.key)
        (R := (· ≠ ·))).mpr hkeys
      rw [← hmap] at h1
      exact (List.pairwise_map (f := fun b : server.Binding => scopedOf config.pools.val b.pool b.key)
        (R := (· ≠ ·))).mp h1
  | offerAddrs =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rw [hoffers]; exact hinv.offerAddrs
  | declAddrs =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rcases hdecl with hd | ⟨a, t, -, hm⟩
    · rw [hd]; exact hinv.declAddrs
    · exact marked_pairwise hm hinv.declAddrs
  | declTimes =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rw [hn]
    rcases hdecl with hd | ⟨a, t, ht, hm⟩
    · rw [hd]; exact hinv.declTimes
    · exact marked_times hm hinv.declTimes ht
  | outsideMax =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rw [hmax, harena]; exact hinv.outsideMax
  | outsideRows => exact hout
  | _ => exact absurd hf (by decide)

end DhcpServerTable
