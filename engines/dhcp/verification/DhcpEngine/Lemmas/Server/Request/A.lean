import DhcpEngine.Lemmas.Server.ConfigR

/-! # The DHCPREQUEST path's server methods, as the spec sees them

One spec lemma per method `Server::request` calls
(`engines/dhcp/src/server/acknowledge.rs` and `receive.rs`): the binding
row of a client (`binding_of_spec`, the row `dbOf`'s `binding` reads),
`row`, `now_s`, `tables`, `may_give` (`ServerDb.mayGive`), `grantable`,
`policy_duration`, `ack_lease`, `slot`, `params_of`, `commit` and
`forget_offer`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTableR DhcpServerConfigR

namespace DhcpServerRequestA

variable {M B O D J : Type} (inst : server.Memory M B O D J)

/-- The binding arena as `as_ref` shows it. -/
abbrev viewB (s : server.Server M B O D J) : List server.Binding :=
  viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings

/-- The offer arena as `as_ref` shows it. -/
abbrev viewO (s : server.Server M B O D J) : List server.Offer :=
  viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers

theorem view_of {X T : Type} (r : core.convert.AsRef X (Slice T)) (x : X) (s : Slice T)
    (h : core.convert.AsRef.as_ref r x = ok s) : viewOf r x = s.val := by
  simp only [viewOf, h, Result.match.ok]

theorem bindings_ref (laws : Laws inst) (s : server.Server M B O D J) :
    ∃ sl, inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok sl ∧
      sl.val = viewB inst s := by
  obtain ⟨sl, _, h1, ⟨_, _⟩⟩ := laws.bindings s.arenas.bindings
  exact ⟨sl, h1, (view_of _ _ _ h1).symm⟩

/-! ## Facts from the invariant -/

theorem rows_ok (s : server.Server M B O D J) (hI : Inv inst s.config s) :
    RowsOk s.config.pools.val (rowsOf inst s) :=
  fun b hb => ⟨(hI.rows b hb).pool, (hI.rows b hb).key⟩

theorem sound_of (s : server.Server M B O D J) (hI : Inv inst s.config s) : SoundFacts s.config :=
  sound_facts s.config hI.sound

theorem db_binding (s : server.Server M B O D J) (k : Dhcp.ClientKey) :
    (dbOf inst s).binding k =
      ((rowsOf inst s).find? (fun b => keyAt s.config.pools.val b == k)).map bindingOf := rfl

theorem db_binding_found (s : server.Server M B O D J) (hI : Inv inst s.config s)
    (k : Dhcp.ClientKey) (r : Option Usize)
    (h : Found (fun b => keyAt s.config.pools.val b == k) (viewB inst s) s.bindings_len.val 0 r) :
    (r = none → (dbOf inst s).binding k = none) ∧
    (∀ j, r = some j → j.val < s.bindings_len.val ∧ ∃ b, (viewB inst s)[j.val]? = some b ∧
      keyAt s.config.pools.val b = k ∧ (dbOf inst s).binding k = some (bindingOf b)) := by
  have hf := found_find _ _ _ r hI.blen h
  constructor
  · intro hr
    subst hr
    rw [db_binding]
    unfold rowsOf
    rw [hf]
    rfl
  · intro j hj
    subst hj
    obtain ⟨_, hjl, b, ⟨hb, hpb⟩⟩ := h.hit j rfl
    refine ⟨hjl, b, hb, ⟨by simpa using hpb, ?_⟩⟩
    rw [db_binding]
    unfold rowsOf
    rw [hf]
    simp [hb]

theorem db_binding_some (s : server.Server M B O D J) (k : Dhcp.ClientKey) (b : Dhcp.Binding)
    (h : (dbOf inst s).binding k = some b) :
    ∃ row ∈ rowsOf inst s, keyAt s.config.pools.val row = k ∧ bindingOf row = b := by
  rw [db_binding] at h
  cases hf : (rowsOf inst s).find? (fun b => keyAt s.config.pools.val b == k) with
  | none =>
    rw [hf] at h
    cases h
  | some row =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨row, List.mem_of_find?_eq_some hf, ?_, h⟩
    have := List.find?_some hf
    simpa using this

theorem db_active_some (s : server.Server M B O D J) (k : Dhcp.ClientKey) (b : Dhcp.Binding)
    (now : Nat) (h : (dbOf inst s).active now k = some b) :
    ∃ row ∈ rowsOf inst s, keyAt s.config.pools.val row = k ∧ bindingOf row = b ∧
      live row now = true := by
  unfold Dhcp.ServerDb.active at h
  cases hb : (dbOf inst s).binding k with
  | none =>
    rw [hb] at h
    cases h
  | some b0 =>
    rw [hb] at h
    obtain ⟨row, hrow, hk, hrb⟩ := db_binding_some inst s k b0 hb
    subst hrb
    simp only at h
    rw [live_iff] at h
    cases hl : live row now with
    | false =>
      rw [hl] at h
      cases h
    | true =>
      rw [hl] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      exact ⟨row, hrow, hk, ⟨h, hl⟩⟩

/-! ## Reading the tables -/

theorem binding_of_spec (laws : Laws inst) (s : server.Server M B O D J)
    (hI : Inv inst s.config s) (pool : Usize) (key : server.Key)
    (hp : pool.val < s.config.pools.val.length) (hk : key.length.val ≤ 255) :
    ∃ r, server.receive.Server.binding_of inst s pool key = ok r ∧
      Found (fun b => keyAt s.config.pools.val b == scopedOf s.config.pools.val pool key)
        (viewB inst s) s.bindings_len.val 0 r := by
  obtain ⟨sl, hsl, hv⟩ := bindings_ref inst laws s
  unfold server.receive.Server.binding_of
  rw [hsl, bind_ok]
  have hlen : s.bindings_len.val ≤ sl.val.length := by rw [hv]; exact hI.blen
  have hrows : RowsOk s.config.pools.val (sl.val.take s.bindings_len.val) := by
    rw [hv]
    exact rows_ok inst s hI
  obtain ⟨r, hr, hf⟩ := binding_for_spec s.config.pools.val (sound_of inst s hI).distinct sl
    s.bindings_len pool key hlen hrows hp hk
  rw [hv] at hf
  exact ⟨r, hr, hf⟩

theorem row_spec (laws : Laws inst) (s : server.Server M B O D J) (j : Usize) (b : server.Binding)
    (hb : (viewB inst s)[j.val]? = some b) :
    server.receive.Server.row inst s j = ok b := by
  obtain ⟨sl, hsl, hv⟩ := bindings_ref inst laws s
  unfold server.receive.Server.row
  rw [hsl, bind_ok]
  exact index_of sl j b (by rw [hv]; exact hb)

theorem now_s_spec (s : server.Server M B O D J) :
    ∃ t, server.receive.Server.now_s inst s = ok t ∧ t.val = nowOf s := by
  unfold server.receive.Server.now_s
  obtain ⟨t, ht, hv⟩ := UScalar.div_spec s.now_ms (y := 1000#u64) (by decide)
  exact ⟨t, ht, by rw [hv]; rfl⟩

theorem prefix_of {T : Type} (sl : Slice T) (len : Usize) (h : len.val ≤ sl.val.length) :
    ∃ s1 : Slice T, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T)
      sl { «end» := len } = ok s1 ∧ s1.val = sl.val.take len.val := by
  obtain ⟨s1, hs1, hv, _⟩ := okOf (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := len } sl h)
  exact ⟨s1, hs1, by simpa using hv⟩

/-- Result of `Server::tables`: the table views and server clock. -/
structure TablesResult (s : server.Server M B O D J) where
  tables : server.receive.Tables
  result : server.receive.Server.tables inst s = ok tables
  bindings : tables.bindings.val = rowsOf inst s
  offers : tables.offers.val = offersOf inst s
  declined : tables.declined.val = declinedOf inst s
  now_ms : tables.now_ms = s.now_ms

theorem tables_spec (laws : Laws inst) (s : server.Server M B O D J) (hI : Inv inst s.config s) :
    Nonempty (TablesResult inst s) := by
  obtain ⟨sb, _, hb, ⟨_, _⟩⟩ := laws.bindings s.arenas.bindings
  obtain ⟨so, _, ho, ⟨_, _⟩⟩ := laws.offers s.arenas.offers
  obtain ⟨sd, _, hd, ⟨_, _⟩⟩ := laws.declined s.arenas.declined
  have vb := view_of _ _ _ hb
  have vo := view_of _ _ _ ho
  have vd := view_of _ _ _ hd
  obtain ⟨b1, hb1, vb1⟩ := prefix_of sb s.bindings_len (by rw [← vb]; exact hI.blen)
  obtain ⟨o1, ho1, vo1⟩ := prefix_of so s.offers_len (by rw [← vo]; exact hI.olen)
  obtain ⟨d1, hd1, vd1⟩ := prefix_of sd s.declined_len (by rw [← vd]; exact hI.dlen)
  -- the tables the code builds
  obtain ⟨tbl, hres, htf⟩ : ∃ tbl : server.receive.Tables,
      server.receive.Server.tables inst s = ok tbl ∧
        (tbl.bindings = b1 ∧ tbl.offers = o1 ∧ tbl.declined = d1 ∧ tbl.now_ms = s.now_ms) := by
    unfold server.receive.Server.tables; simp only [hb, hb1, ho, ho1, hd, hd1, bind_ok]
    exact ⟨_, rfl, by exact ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨hfb, hfo, hfd, hfn⟩ := htf
  refine ⟨{
    tables := tbl
    result := hres
    bindings := by simp only [hfb, vb1, rowsOf, vb]
    offers := by simp only [hfo, vo1, offersOf, vo]
    declined := by simp only [hfd, vd1, declinedOf, vd]
    now_ms := hfn
  }⟩

theorem may_give_spec (laws : Laws inst) (s : server.Server M B O D J) (hI : Inv inst s.config s)
    (pool : Usize) (key : server.Key) (a : U32)
    (hp : pool.val < s.config.pools.val.length) (hk : key.length.val ≤ 255)
    (h : server.receive.Server.may_give inst s pool key a = ok true) :
    (dbOf inst s).mayGive (nowOf s) (scopedOf s.config.pools.val pool key) (ip a) := by
  obtain ⟨rt⟩ := tables_spec inst laws s hI
  unfold server.receive.Server.may_give at h
  rw [rt.result, bind_ok] at h
  unfold server.receive.may_give at h; dsimp only at h
  obtain ⟨r, hr, hfound⟩ := declined_row_spec rt.tables.declined (Slice.len rt.tables.declined) a
    (le_of_eq (len_eq _))
  rw [hr, bind_ok] at h
  cases r with
  | some _ => simp at h
  | none =>
    simp only at h
    obtain ⟨t1000, ht1000, hv1000⟩ := UScalar.div_spec rt.tables.now_ms (y := 1000#u64) (by decide)
    rw [ht1000, bind_ok] at h
    obtain ⟨e, he, hno⟩ := bound_elsewhere_spec s.config.pools.val (sound_of inst s hI).distinct
      rt.tables.bindings (Slice.len rt.tables.bindings) pool key a t1000 (le_of_eq (len_eq _))
      (by simp only [len_eq, List.take_length, rt.bindings]; exact rows_ok inst s hI)
      hp hk
    rw [he, bind_ok] at h
    cases e with
    | true => simp at h
    | false =>
      have hnow : t1000.val = nowOf s := by rw [hv1000, rt.now_ms]; rfl
      constructor
      · intro ⟨d, hd0, hda⟩
        have hd : d ∈ rt.tables.declined.val := by rw [rt.declined]; exact hd0
        obtain ⟨k, hk', hkd⟩ := List.getElem_of_mem hd
        have := hfound.first k d (Nat.zero_le _) (by rw [len_eq]; exact hk')
          (by rw [List.getElem?_eq_getElem hk', hkd])
          (by simp [(ip_inj _ _).1 hda])
        obtain ⟨_, hj, _⟩ := this
        cases hj
      · intro k' hk' b hb hba
        obtain ⟨row, hrow, hkrow, ⟨hrb, hlive⟩⟩ := db_active_some inst s k' b (nowOf s) hb
        simp only [len_eq, List.take_length, rt.bindings] at hno
        subst hrb
        have := hno trivial row hrow (by rw [hnow]; exact hlive)
          ((ip_inj _ _).1 hba)
        exact hk' (hkrow.symm.trans this)

theorem in_range_spec (p : server.config.Pool) (a : U32) :
    server.receive.in_range p a = ok (decide (p.first.val ≤ a.val ∧ a.val ≤ p.last.val)) := by
  simp [server.receive.in_range]

/-- `grantable`: on the client's subnet, in the pool or the client's live
lease, and `mayGive`. -/
theorem grantable_spec (laws : Laws inst) (s : server.Server M B O D J) (hI : Inv inst s.config s)
    (pool : Usize) (key : server.Key) (row : Option Usize) (a : U32) (p : server.config.Pool)
    (hpp : s.config.pools.val[pool.val]? = some p) (hk : key.length.val ≤ 255)
    (hrow : ∀ j, row = some j → j.val < (viewB inst s).length)
    (h : server.receive.Server.grantable inst s pool key row a = ok true) :
    (a &&& p.mask) = p.network ∧
    ((p.first.val ≤ a.val ∧ a.val ≤ p.last.val) ∨
      ∃ j b, row = some j ∧ (viewB inst s)[j.val]? = some b ∧ live b (nowOf s) = true ∧
        b.address = a) ∧
    (dbOf inst s).mayGive (nowOf s) (scopedOf s.config.pools.val pool key) (ip a) := by
  have hp : pool.val < s.config.pools.val.length := (List.getElem?_eq_some_iff.1 hpp).1
  unfold server.receive.Server.grantable at h
  rw [index_of s.config.pools pool p hpp, bind_ok, on_pool_spec, bind_ok] at h
  by_cases hon : (a &&& p.mask) = p.network
  · rw [ite_eq_left (by simp [hon])] at h
    cases row with
    | none =>
      simp only at h
      rw [in_range_spec, bind_ok] at h
      by_cases hr : p.first.val ≤ a.val ∧ a.val ≤ p.last.val
      · rw [ite_eq_left (by simp [hr])] at h
        exact ⟨hon, Or.inl hr, may_give_spec inst laws s hI pool key a hp hk h⟩
      · rw [ite_eq_right (by simp [hr])] at h
        simp at h
    | some j =>
      have hj := hrow j rfl
      simp only at h
      rw [row_spec inst laws s j _ (List.getElem?_eq_getElem hj), bind_ok] at h
      obtain ⟨t, ht, htv⟩ := now_s_spec inst s
      rw [ht, bind_ok, active_spec, bind_ok, in_range_spec, bind_ok, htv] at h
      by_cases hc : (decide (p.first.val ≤ a.val ∧ a.val ≤ p.last.val) ||
          (live (viewB inst s)[j.val] (nowOf s) && decide ((viewB inst s)[j.val].address = a))) = true
      · rw [ite_eq_left hc] at h
        refine ⟨hon, ?_, may_give_spec inst laws s hI pool key a hp hk h⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hc
        rcases hc with hc | ⟨hl, ha⟩
        · exact Or.inl hc
        · exact Or.inr ⟨j, _, rfl, ⟨List.getElem?_eq_getElem hj, hl, ha⟩⟩
      · rw [ite_eq_right hc] at h
        simp at h
  · rw [ite_eq_right (by simp [hon])] at h
    simp at h

/-! ## The lease of an acknowledgement -/

theorem of_word_lt (w : UInt32) (n : Nat) (h : Dhcp.Duration.ofWord w = .seconds n) :
    n < 4294967295 := by
  unfold Dhcp.Duration.ofWord at h
  by_cases hw : w = 0xFFFFFFFF
  · rw [ite_eq_left hw] at h
    cases h
  · rw [ite_eq_right hw] at h
    cases h
    have hlt := w.toNat_lt
    have hne : w.toNat ≠ 4294967295 := fun he => hw (UInt32.toNat_inj.1 (by rw [he]; rfl))
    omega

theorem duration_opt_lt (m : Dhcp.Message) (n : Nat) (h : m.durationOpt 51 = some (.seconds n)) :
    n < 4294967295 := by
  unfold Dhcp.Message.durationOpt Dhcp.Message.value at h
  have hk : Dhcp.kindOf 51 = some .duration := rfl
  rw [hk] at h
  cases ho : m.opts 51 with
  | none =>
    rw [ho] at h
    cases h
  | some v =>
    rw [ho] at h
    simp only [Dhcp.Kind.decode] at h
    by_cases hl : (!(Dhcp.Kind.duration.lengthOk v.length)) = true
    · rw [ite_eq_left hl] at h
      cases h
    · rw [ite_eq_right hl] at h
      simp only [Option.some.injEq] at h
      exact of_word_lt _ n h

theorem req_lease_lt (r : server.request.Request) (m : Dhcp.Message) {j : List U8} (hr : ReqOf r m j) :
    ∀ n, r.lease = some (.Seconds n) → n.val < 4294967295 := by
  intro n hn
  have h := hr.lease
  rw [hn] at h
  exact duration_opt_lt m n.val h

theorem policy_duration_spec (c : server.config.Config) (w : Option Duration)
    (hd : LeaseOk c.default_lease) (hm : LeaseOk c.maximum_lease)
    (hw : ∀ n, w = some (.Seconds n) → n.val < 4294967295) (d : Duration)
    (h : server.receive.policy_duration c w = ok d) : LeaseOk d := by
  unfold server.receive.policy_duration at h
  cases w with
  | none =>
    simp only [ok.injEq] at h
    subst h
    exact hd
  | some w =>
    simp only at h
    cases hlr : c.lease_requests with
    | Ignored =>
      rw [hlr] at h
      simp only [ok.injEq] at h
      subst h
      exact hd
    | Honored =>
      rw [hlr] at h
      simp only at h
      obtain ⟨z, hz, h⟩ := bind_eq_ok.1 h
      cases z with
      | true =>
        simp only [↓reduceIte, ok.injEq] at h
        subst h
        exact hd
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b, _, h⟩ := bind_eq_ok.1 h
        cases b with
        | true =>
          simp only [↓reduceIte, ok.injEq] at h
          subst h
          cases w with
          | Infinity => trivial
          | Seconds n =>
            simp only [server.receive.zero_seconds, ok.injEq, decide_eq_false_iff_not] at hz
            have hn : n.val ≠ 0 := fun h0 => hz ((UScalar.eq_equiv _ _).2 (by rw [h0]; rfl))
            exact ⟨by omega, hw n rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
          subst h
          exact hm

theorem deadline_s_spec (t : U64) (d : Duration) (ht : t.val ≤ 2 ^ 62) :
    ∃ e, server.receive.deadline_s t d = ok e ∧
      e.map (·.val) = match d with
        | .Seconds n => some (t.val + n.val)
        | .Infinity => none := by
  cases d with
  | Infinity => exact ⟨none, rfl, rfl⟩
  | Seconds n =>
    unfold server.receive.deadline_s
    simp only [lift, bind_ok]
    have hc : (UScalar.cast .U64 n).val = n.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := n.hBounds; simp at this ⊢; omega)
    have hn : n.val < 4294967296 := by have := n.hBounds; simpa using this
    obtain ⟨e, he, hv⟩ := okOf (UScalar.add_spec (x := t) (y := UScalar.cast .U64 n)
      (by rw [hc]; scalar_tac))
    rw [he, bind_ok]
    exact ⟨some e, rfl, by simp [hv, hc]⟩

theorem remaining_spec (t e : U64) (hlt : t.val < e.val) (hfit : e.val < t.val + 4294967295) :
    ∃ c : U32, server.receive.remaining t (some e) = ok (.Seconds c) ∧ c.val = e.val - t.val := by
  unfold server.receive.remaining
  simp only
  have hgt : e > t := (UScalar.lt_equiv _ _).2 hlt
  rw [ite_eq_left hgt]
  obtain ⟨l, hl, hlv⟩ := okOf (UScalar.sub_spec (x := e) (y := t) (by omega))
  rw [hl, bind_ok]
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq, hlv.1]
  exact Nat.mod_eq_of_lt (by simp; omega)

end DhcpServerRequestA
