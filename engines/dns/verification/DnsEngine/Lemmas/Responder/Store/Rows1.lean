import DnsEngine.Lemmas.Responder.Store.Cuts

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

section Rows

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

theorem record_ok_row (hlaw : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X)
    (hsz : s.records_len.val ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (i : Usize) (hi : i.val < s.records_len.val) :
    ∃ h : i.val < (recordRows MI s).length,
      responder.store.Server.record MI s i = ok ((recordRows MI s)[i.val]'h) := by
  obtain ⟨rows, hrows⟩ := ref_ok hlaw.2.1 s.arenas.records
  have hl := listOf_ok _ _ _ hrows
  have hlen : i.val < rows.length := by rw [hl] at hsz; simp only [Slice.length]; omega
  refine ⟨by simp [recordRows]; omega, ?_⟩
  unfold responder.store.Server.record
  have hlt : i < Slice.len rows := by simpa using hlen
  simp only [hrows, bind_ok, hlt, ↓reduceIte, index_ok rows i hlen]
  congr 1
  simp only [recordRows, hl, List.getElem_take]

theorem octets_ok (hlaw : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X) :
    ∃ oc, responder.store.Server.octets MI s = ok oc ∧ octetsOf MI s = wireOf oc.val := by
  obtain ⟨oc, hoc⟩ := ref_ok hlaw.2.2.2.1 s.arenas.octets
  refine ⟨oc, hoc, ?_⟩
  simp only [octetsOf]; rw [listOf_ok _ _ _ hoc]

/-- A name in line, read as `zones_below_rfc` asks. -/
theorem drop_of_nameAt {o : Dns.Bytes} {lim a l : Nat} {n : Dns.Name} (oc : Slice U8)
    (ho : o = wireOf oc.val) (h : NameAt o lim a l n) :
    (oc.val.drop a).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ o.drop (a + l) := by
  obtain ⟨-, hl, -, hs⟩ := h
  have : (oc.val.drop a).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = o.drop a := by
    rw [ho]; simp [wireOf, List.map_drop]
  rw [this, ← hs, Dns.slice, ← List.drop_drop]
  exact (List.take_append_drop _ _).symm

theorem recordRows_length {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) : (recordRows MI s).length = s.records_len.val := by
  simp only [recordRows, List.length_take]; have := hg.sizes.records; omega

theorem zoneRows_length {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) : (DnsResponderRun.zoneRows MI s).length = s.zones_len.val := by
  simp only [DnsResponderRun.zoneRows, List.length_take]; have := hg.sizes.zones; omega

/-- The RR of each row in use. -/
theorem held_iff (s : responder.Server M Z R B O S X) (Q : Dns.RR → Prop) :
    (∃ y ∈ (dataOf MI s).held, Q y) ↔
      ∃ j, ∃ h : j < (recordRows MI s).length, ∃ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'h) = some y ∧ Q y := by
  simp only [dataOf, List.mem_filterMap]
  constructor
  · rintro ⟨y, ⟨r, hr, hry⟩, hq⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact ⟨j, hj, y, hry, hq⟩
  · rintro ⟨j, hj, y, hry, hq⟩
    exact ⟨y, ⟨_, List.getElem_mem hj, hry⟩, hq⟩

/-- `any_data_below`: whether any record held is at or below the name. -/
theorem any_data_below_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.any_data_below MI s x = ok b ∧
      (b = true ↔ ∃ y ∈ (dataOf MI s).held, Dns.Name.AtOrBelow y.name n) := by
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  have hlen := recordRows_length MI hg
  have hy : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨b, hb, hiff⟩ := scan_true s.records_len.val
    (responder.store.Server.any_data_below_loop MI s x)
    (fun j => ∃ h : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'h) = some y ∧ Dns.Name.AtOrBelow y.name n)
    (by
      intro i hi
      obtain ⟨hil, hrec⟩ := record_ok_row MI hlaw s hg.sizes.records i hi
      obtain ⟨y, hy0⟩ := hg.rows _ (List.getElem_mem hil)
      obtain ⟨res, hres, hresv⟩ := DnsEngineNames.zones_below_rfc oc x
        ((recordRows MI s)[i.val]'hil).owner 0#usize y.name n _ _ hy0.owner.1 hv
        (drop_of_nameAt oc hov hy0.owner) hy
      rw [responder.store.Server.any_data_below_loop]
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, hoc, hres, bind_ok]
      cases res
      · right
        refine ⟨?_, ?_⟩
        · rintro ⟨h, y', hy', hab⟩
          rw [hy0.rr, Option.some.injEq] at hy'
          subst hy'
          exact absurd (hresv.mpr hab) (by simp)
        · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
            (by scalar_tac))
          refine ⟨i1, by scalar_tac, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
      · left
        exact ⟨⟨hil, y, hy0.rr, hresv.mp rfl⟩, by simp⟩)
    (by
      intro i hi
      rw [responder.store.Server.any_data_below_loop]
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp [this])
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨b, hb, ?_⟩
  rw [hiff, held_iff MI s]
  constructor
  · rintro ⟨j, -, hj, h, y, hy', hab⟩
    exact ⟨j, h, y, hy', hab⟩
  · rintro ⟨j, h, y, hy', hab⟩
    exact ⟨j, by simp, by omega, h, y, hy', hab⟩

/-- Row `i` in use, and the RR it reads as. -/
theorem row_view (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (i : Usize)
    (hi : i.val < s.records_len.val) :
    ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR),
      responder.store.Server.record MI s i = ok ((recordRows MI s)[i.val]'hil) ∧
      RowOk (octetsOf MI s) s.octets_len.val (DnsResponderRun.zoneRows MI s)
        ((recordRows MI s)[i.val]'hil) y := by
  obtain ⟨hil, hrec⟩ := record_ok_row MI hlaw s hg.sizes.records i hi
  obtain ⟨y, hy⟩ := hg.rows _ (List.getElem_mem hil)
  exact ⟨hil, y, hrec, hy⟩

/-- `owned_by`: whether row `i`'s owner is the name. -/
theorem owned_by_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (i : Usize)
    (hi : i.val < s.records_len.val) (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR) (b : Bool),
      responder.store.Server.record MI s i = ok ((recordRows MI s)[i.val]'hil) ∧
      RowOk (octetsOf MI s) s.octets_len.val (DnsResponderRun.zoneRows MI s)
        ((recordRows MI s)[i.val]'hil) y ∧
      responder.store.Server.owned_by MI s i x a = ok b ∧ (b = true ↔ Dns.Name.Equiv y.name n) := by
  obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_same_name_rfc oc x _ a y.name n _ _ hy.owner.1 hv
    (drop_of_nameAt oc hov hy.owner) hx
  refine ⟨hil, y, b, hrec, hy, ?_, hbv⟩
  unfold responder.store.Server.owned_by
  simp only [hrec, hoc, bind_ok, hb]

theorem lt_records {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) {j : Nat} (hj : j < (recordRows MI s).length) :
    j < s.records_len.val := by
  rw [recordRows_length MI hg] at hj; exact hj

/-- `first_at`: none exactly when no row of zone `z` (of TYPE `k` when given)
is owned by the name. -/
theorem first_at_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (a : Usize) (k : Option U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ o, responder.store.Server.first_at MI s z x a k = ok o ∧
      (o = none ↔ ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z → (∀ kk, k = some kk → ((recordRows MI s)[j]'hj).kind = kk) →
        ¬ Dns.Name.Equiv y.name n) := by
  obtain ⟨o, ho, hiff⟩ := scan_gen s.records_len.val
    (responder.store.Server.first_at_loop MI s z x a k) none
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ (∀ kk, k = some kk → ((recordRows MI s)[j]'hj).kind = kk) ∧
      Dns.Name.Equiv y.name n)
    (by
      intro i hi
      obtain ⟨hil, y, b, hrec, hy, hown, hb⟩ := owned_by_spec MI hlaw hg i hi x a n rest hv hx
      have hf := responder.store.Server.first_at_loop.eq_1 MI s z x a k i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      rw [hf]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hnext : ∃ i2 : Usize, i2.val = i.val + 1 ∧
          (do let i3 ← i + 1#usize; responder.store.Server.first_at_loop MI s z x a k i3) =
            responder.store.Server.first_at_loop MI s z x a k i2 :=
        ⟨i1, by scalar_tac, by simp only [hi1, bind_ok]⟩
      by_cases hz : ((recordRows MI s)[i.val]'hil).zone = z
      · rw [ite_t hz]
        cases k with
        | none =>
          simp only [bind_ok, hown, Bool.true_and]
          cases b
          · right
            refine ⟨?_, hnext⟩
            rintro ⟨h, y', hy', -, -, he⟩
            rw [hy.rr, Option.some.injEq] at hy'; subst hy'
            exact absurd (hb.mpr he) (by simp)
          · left
            exact ⟨⟨hil, y, hy.rr, hz, by simp, hb.mp rfl⟩, some i, by simp, by simp⟩
        | some kk =>
          simp only [bind_ok, hown]
          by_cases hk : ((recordRows MI s)[i.val]'hil).kind = kk
          · simp only [show (((recordRows MI s)[i.val]'hil).kind = kk) = True from eq_true hk,
              decide_true, Bool.true_and]
            cases b
            · right
              refine ⟨?_, hnext⟩
              rintro ⟨h, y', hy', -, -, he⟩
              rw [hy.rr, Option.some.injEq] at hy'; subst hy'
              exact absurd (hb.mpr he) (by simp)
            · left
              exact ⟨⟨hil, y, hy.rr, hz, by simp [hk], hb.mp rfl⟩, some i, by simp, by simp⟩
          · simp only [show (((recordRows MI s)[i.val]'hil).kind = kk) = False from eq_false hk,
              decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            right
            refine ⟨?_, hnext⟩
            rintro ⟨h, y', -, -, hkk, -⟩
            exact hk (hkk kk rfl)
      · rw [ite_f hz]
        right
        refine ⟨?_, hnext⟩
        rintro ⟨h, y', -, hz', -⟩
        exact hz hz')
    (by
      intro i hi
      rw [responder.store.Server.first_at_loop]
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp [this])
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨o, ho, ?_⟩
  rw [hiff]
  constructor
  · intro hall j hj y hy hz hk he
    exact hall j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hz, hk, he⟩
  · rintro hall j - hj ⟨h, y, hy, hz, hk, he⟩
    exact hall j h y hy hz hk he

theorem next_ok {α : Type} (f : Usize → Result α) (i : Usize) (hi : i.val + 1 ≤ Usize.max) :
    ∃ i1 : Usize, i1.val = i.val + 1 ∧ (do let i2 ← i + 1#usize; f i2) = f i1 := by
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
    (by scalar_tac))
  exact ⟨i1, by scalar_tac, by simp only [hi1, bind_ok]⟩

theorem records_room {i n : Usize} (hi : i.val < n.val) :
    i.val + 1 ≤ Usize.max := by scalar_tac

/-- Zone row `i` in use. -/
theorem zone_view (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (i : Usize)
    (hi : i.val < s.zones_len.val) :
    ∃ hil : i.val < (DnsResponderRun.zoneRows MI s).length,
      responder.store.Server.zone MI s i = ok ((DnsResponderRun.zoneRows MI s)[i.val]'hil) := by
  obtain ⟨rows, hrows⟩ := ref_ok hlaw.1 s.arenas.zones
  have hl := listOf_ok _ _ _ hrows
  have hsz := hg.sizes.zones
  have hlen : i.val < rows.length := by rw [hl] at hsz; simp only [Slice.length]; omega
  refine ⟨by rw [zoneRows_length MI hg]; exact hi, ?_⟩
  unfold responder.store.Server.zone
  have hlt : i < Slice.len rows := by simpa using hlen
  simp only [hrows, bind_ok, hlt, ↓reduceIte, index_ok rows i hlen]
  congr 1
  simp only [DnsResponderRun.zoneRows, hl, List.getElem_take]

/-- `dname_above`: none exactly when no DNAME of zone `z` has the name
strictly below its owner. -/
theorem dname_above_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ o, responder.store.Server.dname_above MI s z x a = ok o ∧
      (o = none → ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z → ((recordRows MI s)[j]'hj).kind = responder.store.DNAME →
        ¬ (Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name)) := by
  obtain ⟨o, ho, hiff, -⟩ := scan_hit s.records_len.val
    (responder.store.Server.dname_above_loop MI s z x a) none
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ((recordRows MI s)[j]'hj).kind = responder.store.DNAME ∧
      Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name) (fun _ _ => True)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      have hf := responder.store.Server.dname_above_loop.eq_1 MI s z x a i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.dname_above_loop MI s z x a) i
        (records_room hi)
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc x oc a _ n y.name _ _ hv
          hy.owner.1 hx (drop_of_nameAt oc hov hy.owner)
        simp only [hoc, hb, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, y, hy.rr, hc.1, hc.2, hbv.mp rfl⟩, some i, hf, by simp, trivial⟩
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, hz, hk, -⟩
        exact hc hz hk)
    (by
      intro i hi
      have hf := responder.store.Server.dname_above_loop.eq_1 MI s z x a i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨o, ho, fun hn j hj y hy hz hk he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hz, hk, he⟩

/-- `below_owner`: false exactly when no row of zone `z` is strictly below the
name. -/
theorem below_owner_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.below_owner MI s z x = ok b ∧
      (b = false → ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z →
        ¬ (Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n)) := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨o, ho, hiff, -⟩ := scan_hit s.records_len.val
    (responder.store.Server.below_owner_loop MI s z x) false
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧
      Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n) (fun _ _ => True)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      have hf := responder.store.Server.below_owner_loop.eq_1 MI s z x i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.below_owner_loop MI s z x) i
        (records_room hi)
      split at hf
      · rename_i hc
        obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc oc x _ 0#usize y.name n _ _
          hy.owner.1 hv (drop_of_nameAt oc hov hy.owner) hy0
        simp only [hoc, hb, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, y, hy.rr, hc, hbv.mp rfl⟩, true, hf, by simp, trivial⟩
      · rename_i hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, hz, -⟩
        exact hc hz)
    (by
      intro i hi
      have hf := responder.store.Server.below_owner_loop.eq_1 MI s z x i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨o, ho, fun hn j hj y hy hz he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hz, he⟩


theorem beside_cname_eq (k : U16) :
    responder.store.beside_cname k = ok (decide (Beside k.val)) := by
  unfold responder.store.beside_cname responder.store.NXT
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.eq_equiv]
  unfold Beside
  constructor <;> intro h <;> scalar_tac

/-- `other_than_cname`: false exactly when no row of zone `z` of a TYPE that
may not be beside a CNAME, CNAME aside, is owned by the name. -/
theorem other_than_cname_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.other_than_cname MI s z x = ok b ∧
      (b = false → ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z → ¬ Beside ((recordRows MI s)[j]'hj).kind.val →
        ((recordRows MI s)[j]'hj).kind ≠ responder.store.CNAME → ¬ Dns.Name.Equiv y.name n) := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨o, ho, hiff, -⟩ := scan_hit s.records_len.val
    (responder.store.Server.other_than_cname_loop MI s z x) false
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ¬ Beside ((recordRows MI s)[j]'hj).kind.val ∧
      ((recordRows MI s)[j]'hj).kind ≠ responder.store.CNAME ∧ Dns.Name.Equiv y.name n)
    (fun _ _ => True)
    (by
      intro i hi
      obtain ⟨hil, y, b, hrec, hy, hown, hb⟩ := owned_by_spec MI hlaw hg i hi x 0#usize n [] hv hy0
      have hf := responder.store.Server.other_than_cname_loop.eq_1 MI s z x i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok, beside_cname_eq] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.other_than_cname_loop MI s z x) i
        (records_room hi)
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          bne_iff_ne, ne_eq] at hc
        simp only [hown, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, -, -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hb.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, y, hy.rr, hc.1.1, hc.1.2, hc.2, hb.mp rfl⟩, true, hf, by simp, trivial⟩
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          bne_iff_ne, ne_eq, not_and, not_not] at hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, hz, hk, hc5, -⟩
        exact hc5 (hc ⟨hz, hk⟩))
    (by
      intro i hi
      have hf := responder.store.Server.other_than_cname_loop.eq_1 MI s z x i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨o, ho, fun hn j hj y hy hz hk hc he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hz, hk, hc, he⟩

theorem nameAt_unique {o : Dns.Bytes} {lim lim' a l : Nat} {m m' : Dns.Name}
    (h : NameAt o lim a l m) (h' : NameAt o lim' a l m') : m = m' := by
  have e1 := nameAt_of h
  have e2 := nameAt_of h'
  rw [e1] at e2; exact Option.some.inj e2

/-- `is_blocked`: false exactly when the name is at or below no blocked
name. -/
theorem is_blocked_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.is_blocked MI s x 0#usize = ok b ∧
      (b = false → ∀ br ∈ blockedRows MI s, ∀ m,
        NameAt (octetsOf MI s) s.octets_len.val br.name.val br.len.val m →
        ¬ Dns.Name.AtOrBelow n m) := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨rows, hrows⟩ := ref_ok hlaw.2.2.1 s.arenas.blocked
  have hl := listOf_ok _ _ _ hrows
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  have hbr : ∀ j (hj : j < s.blocked_len.val) (hjr : j < rows.length),
      rows.val[j]'hjr ∈ blockedRows MI s := by
    intro j hj hjr
    simp only [blockedRows, hl]
    exact List.mem_iff_getElem.mpr ⟨j, by simp only [List.length_take]; simp only [Slice.length] at hjr; omega, by simp⟩
  obtain ⟨o, ho, hiff, -⟩ := scan_hit s.blocked_len.val
    (responder.store.Server.is_blocked_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
      s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage
      s.arenas.sections s.scratch x 0#usize rows) false
    (fun j => ∃ hj : j < rows.length, ∃ m,
      NameAt (octetsOf MI s) s.octets_len.val (rows.val[j]'hj).name.val (rows.val[j]'hj).len.val m ∧
      Dns.Name.AtOrBelow n m) (fun _ _ => True)
    (by
      intro i hi
      have hf := responder.store.Server.is_blocked_loop.eq_1 MI s.zones_len s.records_len
        s.blocked_len s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked
        s.arenas.octets s.arenas.stage s.arenas.sections s.scratch x 0#usize rows i
      have hlt : i < s.blocked_len := by simpa using hi
      simp only [hlt, ↓reduceIte] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.is_blocked_loop MI s.zones_len
        s.records_len s.blocked_len s.octets_len s.config s.arenas.zones s.arenas.records
        s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections s.scratch x 0#usize rows) i
        (records_room hi)
      split at hf
      · rename_i hc
        have hil : i.val < rows.length := by simpa using hc
        obtain ⟨m, hm, -⟩ := hg.blocked _ (hbr i.val hi hil)
        have hoc' : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s.arenas.octets = ok oc := hoc
        obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_below_rfc x oc 0#usize _ n m _ _ hv hm.1 hy0
          (drop_of_nameAt oc hov hm)
        simp only [index_ok rows i hil, responder.store.Server.octets, hoc', hb, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, m', hm', he⟩
          rw [nameAt_unique hm' hm] at he
          exact absurd (hbv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, m, hm, hbv.mp rfl⟩, true, hf, by simp, trivial⟩
      · rename_i hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, -⟩
        exact hc (by simpa using h))
    (by
      intro i hi
      have hf := responder.store.Server.is_blocked_loop.eq_1 MI s.zones_len s.records_len
        s.blocked_len s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked
        s.arenas.octets s.arenas.stage s.arenas.sections s.scratch x 0#usize rows i
      have : ¬ i < s.blocked_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.blocked_len.val + 1) 0#usize (by omega)
  refine ⟨o, ?_, ?_⟩
  · unfold responder.store.Server.is_blocked
    simp only [hrows, bind_ok]
    exact ho
  · intro hn br hbm m hm he
    simp only [blockedRows, hl] at hbm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbm
    simp only [List.length_take] at hj
    have hjr : j < rows.length := by simp only [Slice.length]; omega
    exact (hiff.mp hn) j (by simp) (by omega) ⟨hjr, m, by simpa using hm, he⟩

theorem octet_spec (x : Slice U8) (a : Usize) :
    ∃ c, responder.names.octet x a = ok c ∧ c.val = Dns.octet (wireOf x.val) a.val := by
  unfold responder.names.octet
  by_cases h : a < Slice.len x
  · have hl : a.val < x.length := by simpa using h
    refine ⟨_, by simp only [h, ↓reduceIte]; exact index_ok x a hl, ?_⟩
    simp [Dns.octet, wireOf, List.getD_eq_getElem?_getD, hl]
  · refine ⟨0#u8, by simp [h], ?_⟩
    have hl : x.length ≤ a.val := by simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at h; exact h
    simp [Dns.octet, wireOf, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp only [Slice.length] at hl; omega)]
    rfl

theorem octet_congr (x x' : Slice U8) (a a' : Usize)
    (h : Dns.octet (wireOf x.val) a.val = Dns.octet (wireOf x'.val) a'.val) :
    responder.names.octet x a = responder.names.octet x' a' := by
  obtain ⟨c, hc, hcv⟩ := octet_spec x a
  obtain ⟨c', hc', hcv'⟩ := octet_spec x' a'
  rw [hc, hc']
  congr 1
  apply UScalar.eq_of_val_eq; rw [hcv, hcv', h]

/-- `covered` reads only the TYPE and the first two RDATA octets. -/
theorem covered_congr (k : U16) (x x' : Slice U8) (d d' : Usize)
    (hd : d.val + 1 ≤ Usize.max) (hd' : d'.val + 1 ≤ Usize.max)
    (h1 : Dns.octet (wireOf x.val) d.val = Dns.octet (wireOf x'.val) d'.val)
    (h2 : Dns.octet (wireOf x.val) (d.val + 1) = Dns.octet (wireOf x'.val) (d'.val + 1)) :
    responder.store.covered k x d = responder.store.covered k x' d' := by
  unfold responder.store.covered
  split
  · rw [octet_congr x x' d d' h1]
    obtain ⟨e, he, hev⟩ := Library.ok_of_spec (UScalar.add_spec (x := d) (y := 1#usize)
      (by scalar_tac))
    obtain ⟨e', he', hev'⟩ := Library.ok_of_spec (UScalar.add_spec (x := d') (y := 1#usize)
      (by scalar_tac))
    simp only [he, he', bind_ok]
    rw [octet_congr x x' e e' (by rw [show e.val = d.val + 1 by scalar_tac,
      show e'.val = d'.val + 1 by scalar_tac]; exact h2)]
  · rfl

/-- `ttl_ok` accepts: no record of the class, TYPE and owner whose
`covered` is the new one's has another TTL. -/
theorem ttl_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (cls kind : U16) (x : Slice U8)
    (ttl : U32) (data : Slice U8) (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat)
    (h : responder.store.Server.ttl_ok MI s cls x kind ttl data = ok (.Ok ())) :
    ∃ cover, responder.store.covered kind data 0#usize = ok cover ∧
      ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).class = cls → ((recordRows MI s)[j]'hj).kind = kind →
        Dns.Name.Equiv y.name n →
        (∀ oc, responder.store.Server.octets MI s = ok oc →
          responder.store.covered kind oc ((recordRows MI s)[j]'hj).data = ok cover) →
        ((recordRows MI s)[j]'hj).ttl = ttl := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  unfold responder.store.Server.ttl_ok at h
  obtain ⟨cover, hcov, h⟩ := bind_eq_ok h
  refine ⟨cover, hcov, ?_⟩
  have hall := scan_miss s.records_len.val
    (responder.store.Server.ttl_ok_loop MI s cls x kind ttl cover) (.Ok ())
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).class = cls ∧ ((recordRows MI s)[j]'hj).kind = kind ∧
      Dns.Name.Equiv y.name n ∧
      (∀ oc, responder.store.Server.octets MI s = ok oc →
        responder.store.covered kind oc ((recordRows MI s)[j]'hj).data = ok cover) ∧
      ((recordRows MI s)[j]'hj).ttl ≠ ttl)
    (by
      intro i hi hfi
      obtain ⟨hil, y, b, hrec, hy, hown, hb⟩ := owned_by_spec MI hlaw hg i hi x 0#usize n [] hv hy0
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      have hf := responder.store.Server.ttl_ok_loop.eq_1 MI s cls x kind ttl cover i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      rw [hf] at hfi
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.ttl_ok_loop MI s cls x kind ttl cover) i
        (records_room hi)
      split at hfi
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
        simp only [hoc, hown, bind_ok] at hfi
        obtain ⟨c, hcv, hfi⟩ := bind_eq_ok hfi
        split at hfi
        · simp at hfi
        · rename_i hc2
          refine ⟨?_, i1, hi1, hnext ▸ hfi⟩
          rintro ⟨h, y', hy', -, -, he, hcv', -⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          have := hcv' oc hoc
          rw [hc.1.2] at hcv
          rw [hcv, ok.injEq] at this
          exact hc2 (by simp [hb.mpr he, this])
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and, not_not] at hc
        refine ⟨?_, i1, hi1, hnext ▸ hfi⟩
        rintro ⟨h, y', -, h1, h2, -, -, h3⟩
        exact h3 (hc ⟨h1, h2⟩))
    (s.records_len.val + 1) 0#usize (by omega) h
  intro j hj y hy hc hk he hcv
  by_contra hne
  exact hall j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hc, hk, he, hcv, hne⟩

/-- `delegating`: a zone it names holds an NS record of the zone's class
owned by the zone's origin; none, no other zone holds one. -/
theorem delegating_cases (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (o : Option Usize)
    (h : responder.store.Server.delegating MI s zone = ok o) :
    (∀ w, o = some w → ∃ (hzl : zone.val < (DnsResponderRun.zoneRows MI s).length)
      (j : Nat) (hj : j < (recordRows MI s).length) (y : Dns.RR) (on : Dns.Name),
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = w ∧ w ≠ zone ∧
      ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧
      ((recordRows MI s)[j]'hj).class = ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class ∧
      NameAt (octetsOf MI s) s.octets_len.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin_len.val on ∧
      Dns.Name.Equiv y.name on) ∧
    (o = none → ∀ (hzl : zone.val < (DnsResponderRun.zoneRows MI s).length)
      (j : Nat) (hj : j < (recordRows MI s).length) (y : Dns.RR) (on : Dns.Name),
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
      ((recordRows MI s)[j]'hj).zone ≠ zone →
      ((recordRows MI s)[j]'hj).kind = responder.store.NS →
      ((recordRows MI s)[j]'hj).class = ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class →
      NameAt (octetsOf MI s) s.octets_len.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin_len.val on →
      ¬ Dns.Name.Equiv y.name on) := by
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  unfold responder.store.Server.delegating at h
  rw [hzr, bind_ok] at h
  set zr := (DnsResponderRun.zoneRows MI s)[zone.val]'hzl with hzrdef
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
  rw [← hzrdef] at hon
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨v, hv, hmiss, hhit⟩ := scan_hit s.records_len.val
    (responder.store.Server.delegating_loop MI s zone zr) none
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone ≠ zone ∧
      ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧
      ((recordRows MI s)[j]'hj).class = zr.class ∧ Dns.Name.Equiv y.name on)
    (fun j v => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      v = some ((recordRows MI s)[j]'hj).zone ∧ ((recordRows MI s)[j]'hj).zone ≠ zone ∧
      ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧
      ((recordRows MI s)[j]'hj).class = zr.class ∧ Dns.Name.Equiv y.name on)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      have hf := responder.store.Server.delegating_loop.eq_1 MI s zone zr i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.delegating_loop MI s zone zr) i
        (records_room hi)
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
        obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_same_name_rfc oc oc _ _ y.name on _ _
          hy.owner.1 hon.1 (drop_of_nameAt oc hov hy.owner) (drop_of_nameAt oc hov hon)
        simp only [hoc, hb, bind_ok] at hf
        cases b
        · try simp only [Bool.false_eq_true, ↓reduceIte] at hf
          refine Or.inr ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, -, -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · try simp only [↓reduceIte] at hf
          exact Or.inl ⟨⟨hil, y, hy.rr, hc.1.1, hc.1.2, hc.2, hbv.mp rfl⟩, _, hf, by simp,
            hil, y, hy.rr, rfl, hc.1.1, hc.1.2, hc.2, hbv.mp rfl⟩
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and] at hc
        refine Or.inr ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, h1, h2, h3, -⟩
        exact hc ⟨h1, h2⟩ h3)
    (by
      intro i hi
      have hf := responder.store.Server.delegating_loop.eq_1 MI s zone zr i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  rw [hv, ok.injEq] at h
  subst h
  refine ⟨fun w hw => ?_, fun hn _hzl2 j hj y on' hy hne hk hc hon' he => ?_⟩
  · obtain ⟨j, -, -, hj, y, hy, hvw, hne, hk, hc, he⟩ := hhit (by rw [hw]; simp)
    rw [hw, Option.some.injEq] at hvw
    exact ⟨hzl, j, hj, y, on, hy, hvw.symm, hvw ▸ hne, hk, hc, hon, he⟩
  · rw [nameAt_unique hon' hon] at he
    exact hmiss.mp hn j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hne, hk, hc, he⟩

/-- `delegating`: a zone it names holds an NS record of the zone's class
owned by the zone's origin. -/
theorem delegating_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (o : Option Usize)
    (h : responder.store.Server.delegating MI s zone = ok o) :
    ∀ w, o = some w → ∃ (hzl : zone.val < (DnsResponderRun.zoneRows MI s).length)
      (j : Nat) (hj : j < (recordRows MI s).length) (y : Dns.RR) (on : Dns.Name),
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = w ∧ w ≠ zone ∧
      ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧
      ((recordRows MI s)[j]'hj).class = ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class ∧
      NameAt (octetsOf MI s) s.octets_len.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin_len.val on ∧
      Dns.Name.Equiv y.name on :=
  (delegating_cases MI hlaw hg zone hz o h).1

/-- `best_zone` names a zone in use of the class. -/
theorem best_zone_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8) (a : Usize)
    (cls : U16) :
    ∀ k (best : Option Usize) (bl i : Usize) r, s.zones_len.val - i.val ≤ k →
      (∀ b, best = some b → ∃ hb : b.val < (DnsResponderRun.zoneRows MI s).length,
        ((DnsResponderRun.zoneRows MI s)[b.val]'hb).class = cls) →
      responder.store.Server.best_zone_loop MI s x a cls best bl i = ok r →
      ∀ b, r = some b → ∃ hb : b.val < (DnsResponderRun.zoneRows MI s).length,
        ((DnsResponderRun.zoneRows MI s)[b.val]'hb).class = cls := by
  intro k
  induction k with
  | zero =>
    intro best bl i r hk hbest h
    rw [responder.store.Server.best_zone_loop] at h
    have : ¬ i < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h; exact hbest
  | succ k ih =>
    intro best bl i r hk hbest h
    rw [responder.store.Server.best_zone_loop] at h
    by_cases hlt : i < s.zones_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h; exact hbest
    have hi : i.val < s.zones_len.val := by simpa using hlt
    obtain ⟨hil, hzr⟩ := zone_view MI hlaw hg i hi
    simp only [hlt, ↓reduceIte, hzr, bind_ok] at h
    obtain ⟨⟨b1, l1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v := add_val hi1
    refine ih b1 l1 i1 r (by simp at hi1v; omega) ?_ h
    intro b hb
    split at hp
    · rename_i hc
      obtain ⟨o1, -, hp⟩ := bind_eq_ok hp
      obtain ⟨c1, -, hp⟩ := bind_eq_ok hp
      split at hp
      · obtain ⟨l2, -, hp⟩ := bind_eq_ok hp
        obtain ⟨bt, -, hp⟩ := bind_eq_ok hp
        split at hp
        · rw [ok.injEq, Prod.mk.injEq] at hp
          rw [← hp.1, Option.some.injEq] at hb
          subst hb
          exact ⟨hil, by simpa using hc⟩
        · rw [ok.injEq, Prod.mk.injEq] at hp
          exact hbest b (hp.1 ▸ hb)
      · rw [ok.injEq, Prod.mk.injEq] at hp
        exact hbest b (hp.1 ▸ hb)
    · rw [ok.injEq, Prod.mk.injEq] at hp
      exact hbest b (hp.1 ▸ hb)

theorem NS_val : responder.store.NS.val = 2 := by unfold responder.store.NS; rfl
theorem CNAME_val : responder.store.CNAME.val = 5 := by unfold responder.store.CNAME; rfl
theorem SOA_val : responder.store.SOA.val = 6 := by unfold responder.store.SOA; rfl
theorem DNAME_val : responder.store.DNAME.val = 39 := by unfold responder.store.DNAME; rfl
theorem DS_val : responder.store.DS.val = 43 := by unfold responder.store.DS; rfl
theorem NXT_val : responder.store.NXT.val = 30 := by unfold responder.store.NXT; rfl


end Rows

end DnsResponderStore
