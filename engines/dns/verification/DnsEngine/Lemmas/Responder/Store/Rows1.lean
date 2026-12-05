import DnsEngine.Lemmas.Responder.Store.Cuts
import DnsEngine.Effect.Responder.Store.Record
import DnsEngine.Effect.Responder.Store.Zone
import DnsEngine.Effect.Responder.Store.Octets
import DnsEngine.Effect.Responder.Store.OwnedBy
import DnsEngine.Effect.Responder.Store.AnyDataBelow
import DnsEngine.Effect.Responder.Store.FirstAt
import DnsEngine.Effect.Responder.Store.DnameAbove
import DnsEngine.Effect.Responder.Store.BelowOwner
import DnsEngine.Effect.Responder.Store.OtherThanCname
import DnsEngine.Effect.Responder.Store.IsBlocked
import DnsEngine.Effect.Responder.Store.TtlOk
import DnsEngine.Effect.Responder.Store.Delegating
import DnsEngine.Effect.Responder.Store.BestZone
import DnsEngine.Effect.Responder.Store.Covered
import DnsEngine.Effect.Responder.Store.Kinds
import DnsEngine.Effect.Responder.Store.BesideCname
import DnsEngine.Effect.Responder.Names.Octet

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

section Rows

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

theorem record_ok_row (hlaw : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X)
    (hsz : s.records_len.val ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (i : Usize) (hi : i.val < s.records_len.val) :
    ∃ h : i.val < (recordRows MI s).length,
      responder.store.Server.record MI s i = ok ((recordRows MI s)[i.val]'h) := by
  obtain ⟨rows, hrows⟩ := ref_ok hlaw.records s.arenas.records
  have hl := listOf_ok _ _ _ hrows
  have hlen : i.val < rows.length := by rw [hl] at hsz; simp only [Slice.length]; omega
  refine ⟨by simp [recordRows]; omega, ?_⟩
  rw [DnsEffect.Responder.Store.record_eq MI s hrows i,
    DnsEffect.Responder.Store.rowAt_of_lt rows i hlen]
  congr 1
  simp only [recordRows, hl, List.getElem_take]

theorem octets_ok (hlaw : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X) :
    ∃ oc, responder.store.Server.octets MI s = ok oc ∧ octetsOf MI s = wireOf oc.val := by
  obtain ⟨oc, hoc⟩ := ref_ok hlaw.octets s.arenas.octets
  refine ⟨oc, by rw [DnsEffect.Responder.Store.octets_eq]; exact hoc, ?_⟩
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

/-- Row `j` of `s` is in use, reads as the RR `y`, and the row and the RR meet
`P`. -/
structure RowHit (s : responder.Server M Z R B O S X) (P : responder.RecordRow → Dns.RR → Prop) (j : Nat)
    (y : Dns.RR) : Prop where
  lt : j < (recordRows MI s).length
  rr : rrOf (octetsOf MI s) ((recordRows MI s)[j]'lt) = some y
  hit : P ((recordRows MI s)[j]'lt) y

/-- The RR of each row in use. -/
theorem held_iff (s : responder.Server M Z R B O S X) (Q : Dns.RR → Prop) :
    (∃ y ∈ (dataOf MI s).held, Q y) ↔ ∃ j y, RowHit MI s (fun _ y => Q y) j y := by
  simp only [dataOf]
  constructor
  · rintro ⟨y, hy, hq⟩
    obtain ⟨r, hr, hry⟩ := List.mem_filterMap.mp hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact ⟨j, y, { lt := hj, rr := hry, hit := hq }⟩
  · rintro ⟨j, y, hm⟩
    exact ⟨y, List.mem_filterMap.mpr ⟨_, List.getElem_mem hm.lt, hm.rr⟩, hm.hit⟩

/-- `any_data_below`: whether any record held is at or below the name. -/
theorem any_data_below_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.any_data_below MI s x = ok b ∧
      (b = true ↔ ∃ y ∈ (dataOf MI s).held, Dns.Name.AtOrBelow y.name n) := by
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  have hy : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨b, hs, hiff⟩ := DnsEffect.Responder.Store.Scan.build_bool
    (go := DnsEffect.Responder.Store.AnyDataBelow.Pass MI s x)
    (hit := fun i v => v = true ∧ DnsEffect.Responder.Store.AnyDataBelow.Hit MI s x i)
    (fun j => ∃ y, RowHit MI s (fun _ y => Dns.Name.AtOrBelow y.name n) j y)
    (n := s.records_len.val) (by scalar_tac)
    (by
      intro i hi
      obtain ⟨hil, hrec⟩ := record_ok_row MI hlaw s hg.sizes.records i hi
      obtain ⟨y, hy0⟩ := hg.rows _ (List.getElem_mem hil)
      obtain ⟨res, hres, hresv⟩ := DnsEngineNames.zones_below_rfc oc x
        ((recordRows MI s)[i.val]'hil).owner 0#usize y.name n _ _ hy0.owner.1 hv
        (drop_of_nameAt oc hov hy0.owner) hy
      cases res
      · refine .next (goes := .miss hrec hoc hres) (fails := ?_)
        rintro ⟨y', hm⟩
        have hy' := hm.rr
        rw [hy0.rr, Option.some.injEq] at hy'
        subst hy'
        exact absurd (hresv.mpr hm.hit) (by simp)
      · exact .found (holds := ⟨y, { lt := hil, rr := hy0.rr, hit := hresv.mp rfl }⟩) (v := true)
          (stops := ⟨rfl, .mk hrec hoc hres⟩) (ne := by simp))
  refine ⟨b, (DnsEffect.Responder.Store.any_data_below_effect MI s x b).mpr hs, ?_⟩
  rw [hiff, held_iff MI s]
  constructor
  · rintro ⟨j, -, hp⟩
    exact ⟨j, hp⟩
  · rintro ⟨j, y, hm⟩
    have h := hm.lt
    rw [recordRows_length MI hg] at h
    exact ⟨j, h, y, hm⟩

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

/-- What `owned_by` of row `i` and the name `n` at `a` in `x` reads: the row,
the RR `y` it is, and whether `y`'s owner is `n`. -/
@[mk_iff ownedByOut_iff]
structure OwnedByOut (s : responder.Server M Z R B O S X) (i : Usize) (x : Slice U8) (a : Usize)
    (n : Dns.Name) (hil : i.val < (recordRows MI s).length) (y : Dns.RR) (b : Bool) : Prop where
  record : responder.store.Server.record MI s i = ok ((recordRows MI s)[i.val]'hil)
  row : RowOk (octetsOf MI s) s.octets_len.val (DnsResponderRun.zoneRows MI s)
    ((recordRows MI s)[i.val]'hil) y
  owned : responder.store.Server.owned_by MI s i x a = ok b
  equiv : b = true ↔ Dns.Name.Equiv y.name n

/-- `owned_by`: whether row `i`'s owner is the name. -/
theorem owned_by_row (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (i : Usize)
    (hi : i.val < s.records_len.val) (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR) (b : Bool), OwnedByOut MI s i x a n hil y b := by
  obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_same_name_rfc oc x _ a y.name n _ _ hy.owner.1 hv
    (drop_of_nameAt oc hov hy.owner) hx
  refine ⟨hil, y, b, { record := hrec, row := hy, owned := ?_, equiv := hbv }⟩
  rw [DnsEffect.Responder.Store.owned_by_eq MI s i x a hrec hoc]
  exact hb

/-- `owned_by_row` with its facts as one conjunction (the form the lookup
proofs read). -/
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
  obtain ⟨hil, y, b, h⟩ := owned_by_row MI hlaw hg i hi x a n rest hv hx
  exact ⟨hil, y, b, (ownedByOut_iff MI s i x a n hil y b).mp h⟩

theorem lt_records {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) {j : Nat} (hj : j < (recordRows MI s).length) :
    j < s.records_len.val := by
  rw [recordRows_length MI hg] at hj; exact hj

/-- `kindMatch` says yes exactly when the TYPE asked for, if any, is `r`. -/
theorem kindMatch_true (k : Option U16) (r : U16) :
    DnsEffect.Responder.Store.kindMatch k r = true ↔ ∀ kk, k = some kk → r = kk := by
  cases k <;> simp [DnsEffect.Responder.Store.kindMatch]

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
  obtain ⟨o, hs, hiff⟩ := DnsEffect.Responder.Store.Scan.build
    (go := DnsEffect.Responder.Store.FirstAt.Pass MI s z x a k)
    (hit := fun i v => v = some i ∧ DnsEffect.Responder.Store.FirstAt.Hit MI s z x a k i)
    (miss := none)
    (fun j => ∃ y, RowHit MI s (fun r y => r.zone = z ∧ (∀ kk, k = some kk → r.kind = kk) ∧
      Dns.Name.Equiv y.name n) j y)
    (n := s.records_len.val) (by scalar_tac)
    (by
      intro i hi
      obtain ⟨hil, y, b, ho⟩ := owned_by_row MI hlaw hg i hi x a n rest hv hx
      have hrec := ho.record; have hy := ho.row; have hown := ho.owned; have hb := ho.equiv
      by_cases hz : ((recordRows MI s)[i.val]'hil).zone = z
      · by_cases hkb : (DnsEffect.Responder.Store.kindMatch k ((recordRows MI s)[i.val]'hil).kind && b) = true
        · rw [Bool.and_eq_true] at hkb
          obtain ⟨hk, hbt⟩ := hkb
          subst hbt
          exact .found (holds := ⟨y, { lt := hil, rr := hy.rr,
                                       hit := ⟨hz, (kindMatch_true k _).mp hk, hb.mp rfl⟩ }⟩)
            (v := some i) (stops := ⟨rfl, .mk hrec hz hk hown⟩) (ne := by simp)
        · refine .next (goes := .miss hrec hz hown hkb) (fails := ?_)
          rintro ⟨y', hm⟩
          obtain ⟨-, hk', he⟩ := hm.hit
          have hy' := hm.rr
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          have hk2 := (kindMatch_true k _).mpr hk'
          have hb2 := hb.mpr he
          exact hkb (by rw [Bool.and_eq_true]; exact ⟨hk2, hb2⟩)
      · refine .next (goes := .otherZone hrec hz) (fails := ?_)
        rintro ⟨y', hm⟩
        exact hz hm.hit.1)
    s.records_len.val 0#usize (by simp)
  refine ⟨o, (DnsEffect.Responder.Store.first_at_effect MI s z x a k o).mpr hs, ?_⟩
  rw [hiff]
  constructor
  · intro hall j hj y hy hz hk he
    exact hall j (by simp) (lt_records MI hg hj) ⟨y, { lt := hj, rr := hy, hit := ⟨hz, hk, he⟩ }⟩
  · rintro hall j - hj ⟨y, hm⟩
    obtain ⟨hz, hk, he⟩ := hm.hit
    exact hall j hm.lt y hm.rr hz hk he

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
  obtain ⟨rows, hrows⟩ := ref_ok hlaw.zones s.arenas.zones
  have hl := listOf_ok _ _ _ hrows
  have hsz := hg.sizes.zones
  have hlen : i.val < rows.length := by rw [hl] at hsz; simp only [Slice.length]; omega
  refine ⟨by rw [zoneRows_length MI hg]; exact hi, ?_⟩
  rw [DnsEffect.Responder.Store.zone_eq MI s hrows i,
    DnsEffect.Responder.Store.zoneAt_of_lt rows i hlen]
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
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨o, hs, hiff⟩ := DnsEffect.Responder.Store.Scan.build
    (go := DnsEffect.Responder.Store.DnameAbove.Pass MI s z x a)
    (hit := fun i v => v = some i ∧ DnsEffect.Responder.Store.DnameAbove.Hit MI s z x a i)
    (miss := none)
    (fun j => ∃ y, RowHit MI s (fun r y => r.zone = z ∧ r.kind = responder.store.DNAME ∧
      Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name) j y)
    (n := s.records_len.val) (by scalar_tac)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      by_cases hc : ((((recordRows MI s)[i.val]'hil).zone = z) &&
          (((recordRows MI s)[i.val]'hil).kind = responder.store.DNAME)) = true
      · have hc' := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc x oc a _ n y.name _ _ hv
          hy.owner.1 hx (drop_of_nameAt oc hov hy.owner)
        cases b
        · refine .next (goes := .miss hrec hc hoc hb) (fails := ?_)
          rintro ⟨y', hm⟩
          obtain ⟨-, -, he⟩ := hm.hit
          have hy' := hm.rr
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · exact .found (holds := ⟨y, { lt := hil, rr := hy.rr, hit := ⟨hc'.1, hc'.2, hbv.mp rfl⟩ }⟩)
            (v := some i) (stops := ⟨rfl, .mk hrec hc hoc hb⟩) (ne := by simp)
      · have hc' := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc'
        refine .next (goes := .other hrec hc) (fails := ?_)
        rintro ⟨y', hm⟩
        obtain ⟨hz, hk, -⟩ := hm.hit
        exact hc' hz hk)
    s.records_len.val 0#usize (by simp)
  refine ⟨o, (DnsEffect.Responder.Store.dname_above_effect MI s z x a o).mpr hs,
    fun hn j hj y hy hz hk he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨y, { lt := hj, rr := hy, hit := ⟨hz, hk, he⟩ }⟩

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
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨o, hs, hiff⟩ := DnsEffect.Responder.Store.Scan.build
    (go := DnsEffect.Responder.Store.BelowOwner.Pass MI s z x)
    (hit := fun i v => v = true ∧ DnsEffect.Responder.Store.BelowOwner.Hit MI s z x i)
    (miss := false)
    (fun j => ∃ y, RowHit MI s (fun r y => r.zone = z ∧
      Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n) j y)
    (n := s.records_len.val) (by scalar_tac)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      by_cases hc : ((recordRows MI s)[i.val]'hil).zone = z
      · obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc oc x _ 0#usize y.name n _ _
          hy.owner.1 hv (drop_of_nameAt oc hov hy.owner) hy0
        cases b
        · refine .next (goes := .miss hrec hc hoc hb) (fails := ?_)
          rintro ⟨y', hm⟩
          obtain ⟨-, he⟩ := hm.hit
          have hy' := hm.rr
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · exact .found (holds := ⟨y, { lt := hil, rr := hy.rr, hit := ⟨hc, hbv.mp rfl⟩ }⟩) (v := true)
            (stops := ⟨rfl, .mk hrec hc hoc hb⟩) (ne := by simp)
      · refine .next (goes := .other hrec hc) (fails := ?_)
        rintro ⟨y', hm⟩
        exact hc hm.hit.1)
    s.records_len.val 0#usize (by simp)
  refine ⟨o, (DnsEffect.Responder.Store.below_owner_effect MI s z x o).mpr hs,
    fun hn j hj y hy hz he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨y, { lt := hj, rr := hy, hit := ⟨hz, he⟩ }⟩

theorem beside_cname_eq (k : U16) :
    responder.store.beside_cname k = ok (decide (Beside k.val)) := by
  rw [DnsEffect.Responder.Store.beside_cname_eq]
  congr 1
  unfold DnsEffect.Responder.Store.besideCnameB
  rw [DnsEffect.Responder.Store.NXT_eq, Bool.eq_iff_iff]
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
  obtain ⟨o, hs, hiff⟩ := DnsEffect.Responder.Store.Scan.build
    (go := DnsEffect.Responder.Store.OtherThanCname.Pass MI s z x)
    (hit := fun i v => v = true ∧ DnsEffect.Responder.Store.OtherThanCname.Hit MI s z x i)
    (miss := false)
    (fun j => ∃ y, RowHit MI s (fun r y => r.zone = z ∧ ¬ Beside r.kind.val ∧
      r.kind ≠ responder.store.CNAME ∧ Dns.Name.Equiv y.name n) j y)
    (n := s.records_len.val) (by scalar_tac)
    (by
      intro i hi
      obtain ⟨hil, y, b, ho⟩ := owned_by_row MI hlaw hg i hi x 0#usize n [] hv hy0
      have hrec := ho.record; have hy := ho.row; have hown := ho.owned; have hb := ho.equiv
      have hbes := beside_cname_eq ((recordRows MI s)[i.val]'hil).kind
      by_cases hc : (((((recordRows MI s)[i.val]'hil).zone = z) &&
          (¬ decide (Beside ((recordRows MI s)[i.val]'hil).kind.val))) &&
          (((recordRows MI s)[i.val]'hil).kind != responder.store.CNAME)) = true
      · have hc' := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          bne_iff_ne, ne_eq] at hc'
        cases b
        · refine .next (goes := .miss hrec hbes hc hown) (fails := ?_)
          rintro ⟨y', hm⟩
          obtain ⟨-, -, -, he⟩ := hm.hit
          have hy' := hm.rr
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hb.mpr he) (by simp)
        · exact .found (holds := ⟨y, { lt := hil, rr := hy.rr, hit := ⟨hc'.1.1, hc'.1.2, hc'.2, hb.mp rfl⟩ }⟩)
            (v := true) (stops := ⟨rfl, .mk hrec hbes hc hown⟩) (ne := by simp)
      · have hc' := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          bne_iff_ne, ne_eq, not_and, not_not] at hc'
        refine .next (goes := .other hrec hbes hc) (fails := ?_)
        rintro ⟨y', hm⟩
        obtain ⟨hz, hk, hc5, -⟩ := hm.hit
        exact hc5 (hc' ⟨hz, hk⟩))
    s.records_len.val 0#usize (by simp)
  refine ⟨o, (DnsEffect.Responder.Store.other_than_cname_effect MI s z x o).mpr hs,
    fun hn j hj y hy hz hk hc he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨y, { lt := hj, rr := hy, hit := ⟨hz, hk, hc, he⟩ }⟩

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
  obtain ⟨rows, hrows⟩ := ref_ok hlaw.blocked s.arenas.blocked
  have hl := listOf_ok _ _ _ hrows
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  have hbr : ∀ j (hj : j < s.blocked_len.val) (hjr : j < rows.length),
      rows.val[j]'hjr ∈ blockedRows MI s := by
    intro j hj hjr
    simp only [blockedRows, hl]
    exact List.mem_iff_getElem.mpr ⟨j, by simp only [List.length_take]; simp only [Slice.length] at hjr; omega, by simp⟩
  obtain ⟨o, hs, hiff⟩ := DnsEffect.Responder.Store.Scan.build
    (go := DnsEffect.Responder.Store.IsBlocked.Pass MI s x 0#usize rows)
    (hit := fun i v => v = true ∧ DnsEffect.Responder.Store.IsBlocked.Hit MI s x 0#usize rows i)
    (miss := false)
    (fun j => ∃ hj : j < rows.length, ∃ m,
      NameAt (octetsOf MI s) s.octets_len.val (rows.val[j]'hj).name.val (rows.val[j]'hj).len.val m ∧
      Dns.Name.AtOrBelow n m)
    (n := s.blocked_len.val) (by scalar_tac)
    (by
      intro i hi
      by_cases hc : i < Slice.len rows
      · have hil : i.val < rows.length := by simpa using hc
        obtain ⟨m, hm, -⟩ := hg.blocked _ (hbr i.val hi hil)
        obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_below_rfc x oc 0#usize _ n m _ _ hv hm.1 hy0
          (drop_of_nameAt oc hov hm)
        cases b
        · refine .next (goes := .miss hc (index_ok rows i hil) hoc hb) (fails := ?_)
          rintro ⟨h, m', hm', he⟩
          rw [nameAt_unique hm' hm] at he
          exact absurd (hbv.mpr he) (by simp)
        · exact .found (holds := ⟨hil, m, hm, hbv.mp rfl⟩) (v := true)
            (stops := ⟨rfl, .mk hc (index_ok rows i hil) hoc hb⟩) (ne := by simp)
      · refine .next (goes := .outside hc) (fails := ?_)
        rintro ⟨h, -⟩
        exact hc (by simpa using h))
    s.blocked_len.val 0#usize (by simp)
  refine ⟨o, (DnsEffect.Responder.Store.is_blocked_effect MI s x 0#usize o).mpr ⟨rows, hrows, hs⟩, ?_⟩
  intro hn br hbm m hm he
  simp only [blockedRows, hl] at hbm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbm
  simp only [List.length_take] at hj
  have hjr : j < rows.length := by simp only [Slice.length]; omega
  exact (hiff.mp hn) j (by simp) (by omega) ⟨hjr, m, by simpa using hm, he⟩

theorem octet_spec (x : Slice U8) (a : Usize) :
    ∃ c, responder.names.octet x a = ok c ∧ c.val = Dns.octet (wireOf x.val) a.val := by
  refine ⟨_, DnsEffect.Responder.Names.octet_eq x a, ?_⟩
  by_cases hl : a.val < x.length
  · rw [List.getElem?_eq_getElem hl, Option.getD_some]
    simp [Dns.octet, wireOf, List.getD_eq_getElem?_getD, hl]
  · have hl' : x.val.length ≤ a.val := by simp only [Slice.length] at hl; omega
    rw [List.getElem?_eq_none hl', Option.getD_none]
    simp [Dns.octet, wireOf, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]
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
    responder.store.covered k x d = responder.store.covered k x' d' :=
  DnsEffect.Responder.Store.covered_congr_octets k x x' d d' hd hd' (octet_congr x x' d d' h1)
    (fun e e' he he' => octet_congr x x' e e' (by rw [he, he']; exact h2))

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
  obtain ⟨cover, hcov, hw⟩ := (DnsEffect.Responder.Store.ttl_ok_effect MI s cls x kind ttl data _).mp h
  refine ⟨cover, hcov, ?_⟩
  have hall : ∀ j : Usize, j.val < s.records_len.val →
      DnsEffect.Responder.Store.TtlOk.Pass MI s cls x kind ttl cover j := by
    rcases DnsEffect.Responder.Store.Scan.firstHit hw with ⟨k, hk⟩ | ⟨-, hall⟩
    · exact absurd hk.answer.1 (by intro e; cases e)
    · exact fun j hj => hall j (by simp) hj
  intro j hj y hy hc hk he hcv
  by_contra hne
  have hjn := lt_records MI hg hj
  let ju : Usize := UScalar.ofNatCore j (by scalar_tac)
  have hju : ju.val = j := UScalar.ofNatCore_val_eq _
  obtain ⟨hil, y', b, ho⟩ := owned_by_row MI hlaw hg ju (by omega) x 0#usize n [] hv hy0
  have hrec := ho.record; have hy' := ho.row; have hown := ho.owned; have hb := ho.equiv
  have hrow : (recordRows MI s)[ju.val]'hil = (recordRows MI s)[j]'hj := by simp only [hju]
  rw [hrow] at hrec hy'
  have hyy : y' = y := Option.some.inj (hy'.rr.symm.trans hy)
  subst hyy
  match hall ju (by omega) with
  | .other (read := hread) (cond := hcond) =>
    rw [hrec, ok.injEq] at hread
    subst hread
    exact hcond (by simp [hc, hk, hne])
  | .miss (read := hread) (octets := hoc) (owned := hown') (covers := hcov') (other := hother) .. =>
    rw [hrec, ok.injEq] at hread
    subst hread
    rw [hown, ok.injEq] at hown'
    subst hown'
    have hcv2 := hcv _ hoc
    rw [hk, hcv2, ok.injEq] at hcov'
    subst hcov'
    exact hother (by simp [hb.mpr he])

/-- `delegating`: a zone it names holds an NS record of the zone's class
owned by the zone's origin; none, no other zone holds one. -/
structure DelegatingOut (s : responder.Server M Z R B O S X) (zone w : Usize) : Type where
  hzl : zone.val < (DnsResponderRun.zoneRows MI s).length
  j : Nat
  hj : j < (recordRows MI s).length
  rr : Dns.RR
  origin : Dns.Name
  rr_eq : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some rr
  zone_eq : ((recordRows MI s)[j]'hj).zone = w
  ne_zone : w ≠ zone
  kind_ns : ((recordRows MI s)[j]'hj).kind = responder.store.NS
  class_eq : ((recordRows MI s)[j]'hj).class = ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class
  origin_at : NameAt (octetsOf MI s) s.octets_len.val
    ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin.val
    ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin_len.val origin
  name_equiv : Dns.Name.Equiv rr.name origin

theorem delegating_cases (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (o : Option Usize)
    (h : responder.store.Server.delegating MI s zone = ok o) :
    (∀ w, o = some w → Nonempty (DelegatingOut MI s zone w)) ∧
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
  obtain ⟨zr', hzr', hwalk⟩ := (DnsEffect.Responder.Store.delegating_effect MI s zone o).mp h
  rw [hzr, ok.injEq] at hzr'
  subst hzr'
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  constructor
  · intro w' hw
    rcases DnsEffect.Responder.Store.Scan.firstHit hwalk with ⟨k, hk⟩ | ⟨hmiss, -⟩
    · have hkn := hk.lt
      match hk.answer with
      | .mk (read := hread) (cond := hcond) (octets := hoc') (test := htest) =>
        rw [Option.some.injEq] at hw
        subst hw
        obtain ⟨hil, hrec⟩ := record_ok_row MI hlaw s hg.sizes.records k hkn
        rw [hrec, ok.injEq] at hread
        subst hread
        rw [hoc, ok.injEq] at hoc'
        subst hoc'
        obtain ⟨y, hy⟩ := hg.rows _ (List.getElem_mem hil)
        obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_same_name_rfc oc oc _ _ y.name on _ _
          hy.owner.1 hon.1 (drop_of_nameAt oc hov hy.owner) (drop_of_nameAt oc hov hon)
        rw [htest, ok.injEq] at hb
        subst hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcond
        exact ⟨{
          hzl := hzl, j := k.val, hj := hil, rr := y, origin := on,
          rr_eq := hy.rr, zone_eq := rfl, ne_zone := hcond.1.1,
          kind_ns := hcond.1.2, class_eq := hcond.2, origin_at := hon, name_equiv := hbv.mp rfl }⟩
    · rw [hw] at hmiss; cases hmiss
  · intro hn _hzl2 j hj y on' hy hne hk hc hon' he
    rw [nameAt_unique hon' hon] at he
    let ju : Usize := UScalar.ofNatCore j (by have := lt_records MI hg hj; scalar_tac)
    have hju : ju.val = j := UScalar.ofNatCore_val_eq _
    rcases DnsEffect.Responder.Store.Scan.firstHit hwalk with ⟨k, hk'⟩ | ⟨-, hall⟩
    · cases hk'.answer
      cases hn
    · have hjn : ju.val < s.records_len.val := by rw [hju]; exact lt_records MI hg hj
      obtain ⟨hil, hrec⟩ := record_ok_row MI hlaw s hg.sizes.records ju hjn
      have hrow : (recordRows MI s)[ju.val]'hil = (recordRows MI s)[j]'hj := by simp only [hju]
      rw [hrow] at hrec
      match hall ju (by simp) hjn with
      | .other (read := hread) (cond := hcond) =>
        rw [hrec, ok.injEq] at hread
        subst hread
        exact hcond (by simp [hne, hk, hc])
      | .miss (read := hread) (octets := hoc') (test := htest) .. =>
        rw [hrec, ok.injEq] at hread
        subst hread
        rw [hoc, ok.injEq] at hoc'
        subst hoc'
        obtain ⟨y', hy'⟩ := hg.rows _ (List.getElem_mem hj)
        have hyy : y' = y := Option.some.inj (hy'.rr.symm.trans hy)
        subst hyy
        obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_same_name_rfc oc oc _ _ y'.name on _ _
          hy'.owner.1 hon.1 (drop_of_nameAt oc hov hy'.owner) (drop_of_nameAt oc hov hon)
        rw [htest, ok.injEq] at hb
        subst hb
        exact absurd (hbv.mpr he) (by simp)

/-- `delegating`: a zone it names holds an NS record of the zone's class
owned by the zone's origin. -/
theorem delegating_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (o : Option Usize)
    (h : responder.store.Server.delegating MI s zone = ok o) :
    ∀ w, o = some w → Nonempty (DelegatingOut MI s zone w) :=
  (delegating_cases MI hlaw hg zone hz o h).1

/-- The walk of `best_zone` names a zone in use of the class, when the best
so far does. -/
theorem best_zone_class (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8) (a : Usize)
    (cls : U16) {i : Usize} {acc : DnsEffect.Responder.Store.BestZone.Acc} {r : Option Usize}
    (hw : DnsEffect.Responder.Store.BestZone MI s x a cls i acc r) :
    (∀ b, acc.best = some b → ∃ hb : b.val < (DnsResponderRun.zoneRows MI s).length,
      ((DnsResponderRun.zoneRows MI s)[b.val]'hb).class = cls) →
    ∀ b, r = some b → ∃ hb : b.val < (DnsResponderRun.zoneRows MI s).length,
      ((DnsResponderRun.zoneRows MI s)[b.val]'hb).class = cls := by
  match hw with
  | DnsEffect.Responder.Store.Fold.next (lt := lt) (move := move) (rest := rest) .. =>
    intro hbest
    apply best_zone_class hlaw hg x a cls rest
    match move with
    | .otherClass .. => exact hbest
    | .notBelow .. => exact hbest
    | .worse .. => exact hbest
    | .better (read := read) (cls := hcl) .. =>
      intro b hb
      simp only [Option.some.injEq] at hb
      subst hb
      obtain ⟨hil, hzr⟩ := zone_view MI hlaw hg i lt
      rw [hzr, ok.injEq] at read
      subst read
      exact ⟨hil, hcl⟩
  | DnsEffect.Responder.Store.Fold.done .. => intro hbest; exact hbest

/-- `best_zone` names a zone in use of the class. -/
theorem best_zone_some (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8) (a : Usize)
    (cls : U16) (r : Option Usize) (h : responder.store.Server.best_zone MI s x a cls = ok r) :
    ∀ b, r = some b → ∃ hb : b.val < (DnsResponderRun.zoneRows MI s).length,
      ((DnsResponderRun.zoneRows MI s)[b.val]'hb).class = cls :=
  best_zone_class MI hlaw hg x a cls ((DnsEffect.Responder.Store.best_zone_effect MI s x a cls r).mp h)
    (fun _ h => by cases h)

/-- `best_zone_some` from any zone row, for the callers that still name the
loop. -/
theorem best_zone_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8) (a : Usize)
    (cls : U16) :
    ∀ k (best : Option Usize) (bl i : Usize) r, s.zones_len.val - i.val ≤ k →
      (∀ b, best = some b → ∃ hb : b.val < (DnsResponderRun.zoneRows MI s).length,
        ((DnsResponderRun.zoneRows MI s)[b.val]'hb).class = cls) →
      responder.store.Server.best_zone_loop MI s x a cls best bl i = ok r →
      ∀ b, r = some b → ∃ hb : b.val < (DnsResponderRun.zoneRows MI s).length,
        ((DnsResponderRun.zoneRows MI s)[b.val]'hb).class = cls := by
  intro _ best bl i r _ hbest h
  exact best_zone_class MI hlaw hg x a cls
    ((DnsEffect.Responder.Store.best_zone_loop_effect MI s x a cls best bl i r).mp h) hbest

theorem NS_val : responder.store.NS.val = 2 := DnsEffect.Responder.Store.NS_val
theorem CNAME_val : responder.store.CNAME.val = 5 := DnsEffect.Responder.Store.CNAME_val
theorem SOA_val : responder.store.SOA.val = 6 := DnsEffect.Responder.Store.SOA_val
theorem DNAME_val : responder.store.DNAME.val = 39 := DnsEffect.Responder.Store.DNAME_val
theorem DS_val : responder.store.DS.val = 43 := DnsEffect.Responder.Store.DS_val
theorem NXT_val : responder.store.NXT.val = 30 := DnsEffect.Responder.Store.NXT_val


end Rows

end DnsResponderStore
