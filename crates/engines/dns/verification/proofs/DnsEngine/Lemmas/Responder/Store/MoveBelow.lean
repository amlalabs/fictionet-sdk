import DnsEngine.Lemmas.Responder.Store.RulesOf
import DnsEngine.Lemmas.Responder.Store.SameData
import DnsEngine.Lemmas.Responder.Store.Shared
import DnsEngine.Effect.Responder.Store.MoveBelow
import DnsEngine.Effect.Responder.Store.SetRow

/-! # The rows `move_below` gives another zone

`Moved` is the store after `Server::move_below`: each row whose RR moves
(`DnsResponderStoreShare.Moves`) is in the new zone, and nothing else changed
(`move_below_spec`). `mem_moved` reads the zones' RRs after it, `good_moved`
keeps the invariant and `moved_nodup` keeps the RRs apart. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun
open DnsResponderStoreShare (StrictlyBelow Moves)

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

open Classical in
/-- Row `r` after the rows of zone `up` strictly below `on` moved to zone `dst`. -/
noncomputable def moveRow (o : Dns.Bytes) (on : Dns.Name) (up : Option Nat) (dst : Usize)
    (r : responder.RecordRow) : responder.RecordRow :=
  if ∃ y, rrOf o r = some y ∧ Moves on up r.zone.val y then { r with zone := dst } else r

theorem moveRow_of {o : Dns.Bytes} {on : Dns.Name} {up : Option Nat} {dst : Usize} {r : responder.RecordRow}
    {y : Dns.RR} (hy : rrOf o r = some y) (h : Moves on up r.zone.val y) :
    moveRow o on up dst r = { r with zone := dst } := ite_eq_left ⟨y, hy, h⟩

theorem moveRow_not {o : Dns.Bytes} {on : Dns.Name} {up : Option Nat} {dst : Usize} {r : responder.RecordRow}
    (h : ∀ y, rrOf o r = some y → ¬ Moves on up r.zone.val y) : moveRow o on up dst r = r :=
  ite_eq_right fun ⟨y, hy, hm⟩ => h y hy hm

/-- A row reads as the same RR in either zone. -/
theorem rrOf_moveRow (o o' : Dns.Bytes) (on : Dns.Name) (up : Option Nat) (dst : Usize)
    (r : responder.RecordRow) : rrOf o' (moveRow o on up dst r) = rrOf o' r := by
  unfold moveRow
  split <;> rfl

/-- A row that moved to the new zone `z` and back is as it was. -/
theorem moveRow_back {o o' : Dns.Bytes} {on : Dns.Name} {outer : Option Usize} {z : Usize}
    {r : responder.RecordRow} {y : Dns.RR} (hz : r.zone ≠ z) (hy : rrOf o r = some y) (hy' : rrOf o' r = some y) :
    moveRow o' on (outer.map fun _ => z.val) (outer.getD z) (moveRow o on (outer.map UScalar.val) z r) = r := by
  by_cases hm : Moves on (outer.map UScalar.val) r.zone.val y
  · obtain ⟨p, rfl, hp⟩ := Option.map_eq_some_iff.mp hm.1
    obtain rfl := UScalar.eq_of_val_eq hp
    rw [moveRow_of hy hm]
    exact moveRow_of (r := { r with zone := z }) hy' ⟨rfl, hm.2⟩
  · have h0 : moveRow o on (outer.map UScalar.val) z r = r :=
      moveRow_not fun x hx => Option.some.inj (hy.symm.trans hx) ▸ hm
    rw [h0]
    refine moveRow_not fun x _ h => hz (UScalar.eq_of_val_eq ?_)
    obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.mp h.1
    exact he.symm

/-- The store `t`: `s` with its rows moved. -/
structure Moved (s : responder.Server M Z R B O S X) (on : Dns.Name) (up : Option Nat) (dst : Usize)
    (t : responder.Server M Z R B O S X) : Prop where
  rows : recordRows MI t = (recordRows MI s).map (moveRow (octetsOf MI s) on up dst)
  kept : ∃ rs, t = { s with arenas := { s.arenas with records := rs } }
  cap : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t.arenas.records).length =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length

/-- With no zone to move from, the store itself. -/
theorem Moved.none (s : responder.Server M Z R B O S X) (on : Dns.Name) (dst : Usize) :
    Moved MI s on .none dst s where
  rows := (List.map_id'' (fun _ => moveRow_not fun _ _ h => Option.some_ne_none _ h.1.symm) _).symm
  kept := ⟨_, rfl⟩
  cap := rfl

/-- `set_row` of a row in use writes it. -/
theorem set_row_spec (hlaw : DnsResponderArena.MemoryLawful MI) {s t : responder.Server M Z R B O S X}
    {i : Usize} {row : responder.RecordRow} (h : responder.store.Server.set_row MI s i row = ok t) :
    ∃ rs, t = { s with arenas := { s.arenas with records := rs } } ∧
      listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst rs =
        (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).set i.val row := by
  match (DnsEffect.Responder.Store.set_row_effect MI s i row t).mp h with
  | .mk (rows := rows) (rows' := r1) (back := back) (open_ := hm) (write := hw) =>
    obtain ⟨hr, hb⟩ := mut_ok hlaw.records hm
    have hi : i.val < rows.length := by
      by_contra hno
      simp [Slice.update, List.getElem?_eq_none (Nat.not_lt.mp hno)] at hw
    obtain ⟨r2, hr2, hr1v⟩ := Library.ok_of_spec (Slice.update_spec rows i row hi)
    rw [hw, ok.injEq] at hr2
    subst hr2
    refine ⟨_, rfl, ?_⟩
    rw [listOf_ok _ _ _ (hb r1 (by rw [hr1v]; simp [Slice.length])), listOf_ok _ _ _ hr, hr1v, Slice.set_val_eq]

/-- `move_below`: the rows of zone `src` strictly below `on` are in zone `dst`. -/
theorem move_below_spec (hlaw : DnsResponderArena.MemoryLawful MI) {s t : responder.Server M Z R B O S X}
    (hcap : s.records_len.val ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (hread : ∀ r ∈ recordRows MI s, ∃ y lim, rrOf (octetsOf MI s) r = some y ∧
      NameAt (octetsOf MI s) lim r.owner.val r.owner_len.val y.name)
    (src dst : Usize) (x : Slice U8) (on : Dns.Name) (hv : Dns.Name.Valid on)
    (hx : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = on.flat ++ [])
    (h : responder.store.Server.move_below MI s src dst x = ok t) :
    Moved MI s on (some src.val) dst t := by
  have hlen : (recordRows MI s).length = s.records_len.val := by simp [recordRows, hcap]
  let F := moveRow (octetsOf MI s) on (some src.val) dst
  have walk : ∀ {i : Usize} {u v : responder.Server M Z R B O S X},
      DnsEffect.Responder.Store.MoveBelow MI src dst x s.records_len i u v → i.val ≤ s.records_len.val →
      (∀ j, (recordRows MI u)[j]? = if j < i.val then ((recordRows MI s)[j]?).map F else (recordRows MI s)[j]?) →
      (∃ rs, u = { s with arenas := { s.arenas with records := rs } }) →
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst u.arenas.records).length =
        (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length →
      Moved MI s on (some src.val) dst v := by
    intro i u v hw
    induction hw with
    | @done i u ge =>
      refine fun hle hrows hk hc => { rows := List.ext_getElem? fun j => ?_, kept := hk, cap := hc }
      rw [id, hrows j, List.getElem?_map]
      split
      · rfl
      · rw [List.getElem?_eq_none (by rw [hlen]; omega)]; rfl
    | @next i i1 u u' v lt move succ _ ih =>
      intro _ hrows hk hc
      obtain ⟨rs, hu⟩ := hk
      have hO : octetsOf MI u = octetsOf MI s := by rw [hu]; rfl
      have hN : u.records_len = s.records_len := by rw [hu]
      have hi : i.val < (recordRows MI s).length := by rw [hlen]; exact lt
      obtain ⟨hiu, hrec⟩ := record_ok_row MI hlaw u (by rw [hN, hc]; exact hcap) i (by rw [hN]; exact lt)
      have hrow : (recordRows MI u)[i.val]'hiu = (recordRows MI s)[i.val]'hi := by
        have := hrows i.val
        rw [ite_eq_right (lt_irrefl _), List.getElem?_eq_getElem hiu, List.getElem?_eq_getElem hi] at this
        exact Option.some.inj this
      obtain ⟨y, lim, hy, hn⟩ := hread _ (List.getElem_mem hi)
      -- whether the row moves
      have htest : ∀ {row b}, DnsEffect.Responder.Store.MoveBelow.Test MI u src x i row b →
          row = (recordRows MI s)[i.val]'hi ∧ (b = true ↔ Moves on (some src.val) row.zone.val y) := by
        rintro row b ⟨hread, hoc, hb, hverdict⟩
        rw [hrec, ok.injEq, hrow] at hread
        subst hread
        obtain ⟨oc, hoc', hov⟩ := octets_ok MI hlaw u
        rw [hoc', ok.injEq] at hoc
        subst hoc
        rw [hO] at hov
        obtain ⟨b', hb', hbv⟩ := DnsResponderNames.strictly_below_rfc oc x _ 0#usize y.name on _ _ hn.1 hv
          (drop_of_nameAt oc hov hn) hx
        rw [hb, ok.injEq] at hb'
        subst hb'
        refine ⟨rfl, ?_⟩
        rw [← hverdict, Bool.and_eq_true, hbv, decide_eq_true_eq, UScalar.eq_equiv]
        exact and_congr_left' ⟨fun h => congrArg some h.symm, fun h => (Option.some.inj h).symm⟩
      have hstep : ∀ l : List responder.RecordRow, l[i.val]? = some (F ((recordRows MI s)[i.val]'hi)) →
          (∀ j, j ≠ i.val → l[j]? = (recordRows MI u)[j]?) →
          ∀ j, l[j]? = if j < i1.val then ((recordRows MI s)[j]?).map F else (recordRows MI s)[j]? := by
        intro l hli hlj j
        by_cases hj : j = i.val
        · rw [hj, hli, ite_eq_left (by omega), List.getElem?_eq_getElem hi]; rfl
        · rw [hlj j hj, hrows j]
          exact if_congr (by omega) rfl rfl
      cases move with
      | pass test =>
        obtain ⟨-, hno⟩ := htest test
        refine ih (by omega) (hstep _ ?_ fun _ _ => rfl) ⟨rs, hu⟩ hc
        rw [List.getElem?_eq_getElem hiu, hrow, show F _ = _ from moveRow_not fun y' hy' hm => ?_]
        obtain rfl := Option.some.inj (hy.symm.trans hy')
        obtain ⟨rfl, hno⟩ := htest test
        exact absurd (hno.mpr hm) Bool.false_ne_true
      | move test write =>
        obtain ⟨rfl, hyes⟩ := htest test
        obtain ⟨rs', hu', hset⟩ := set_row_spec MI hlaw write
        have hR : recordRows MI u' = (recordRows MI u).set i.val { (recordRows MI s)[i.val]'hi with zone := dst } := by
          rw [hu']
          simp only [recordRows, hset, List.take_set]
        refine ih (by omega) (hstep _ ?_ fun j hj => ?_) ⟨rs', by rw [hu', hu]⟩ ?_
        · rw [hR, List.getElem?_set_self hiu, show F _ = _ from moveRow_of hy (hyes.mp rfl)]
        · rw [hR, List.getElem?_set_ne (Ne.symm hj)]
        · rw [hu']
          simp only [hset, List.length_set]
          exact hc
  exact walk ((DnsEffect.Responder.Store.move_below_effect MI s src dst x t).mp h) (by simp) (by simp)
    ⟨_, rfl⟩ rfl

variable {s t : responder.Server M Z R B O S X} {on : Dns.Name} {up : Option Nat} {dst : Usize}

/-- The zones, the octets and the origins of the store are kept. -/
structure SameZones (s t : responder.Server M Z R B O S X) : Prop where
  zones : zoneRows MI t = zoneRows MI s
  octets : octetsOf MI t = octetsOf MI s
  org : orgOf MI t = orgOf MI s
  cls : clOf MI t = clOf MI s

theorem Moved.view (h : Moved MI s on up dst t) : SameZones MI s t := by
  obtain ⟨rs, rfl⟩ := h.kept
  exact { zones := rfl, octets := rfl, org := rfl, cls := rfl }

/-- What zone `k` holds after the move: what it held but what moved, and, in
zone `dst`, what moved. -/
theorem mem_moved (h : Moved MI s on up dst t) (k : Nat) (r : Dns.RR) :
    r ∈ zoneRRs MI t k ↔ (r ∈ zoneRRs MI s k ∧ ¬ Moves on up k r) ∨
      (k = dst.val ∧ ∃ p, r ∈ zoneRRs MI s p ∧ Moves on up p r) := by
  have hrow : ∀ row, rrOf (octetsOf MI s) row = some r →
      ((moveRow (octetsOf MI s) on up dst row).zone.val = k ↔
        (row.zone.val = k ∧ ¬ Moves on up k r) ∨ (k = dst.val ∧ Moves on up row.zone.val r)) := by
    intro row hr
    by_cases hm : Moves on up row.zone.val r
    · rw [moveRow_of hr hm]
      refine ⟨fun h => Or.inr ⟨h.symm, hm⟩, fun h => h.elim (fun h => absurd (h.1 ▸ hm) h.2) (·.1.symm)⟩
    · rw [moveRow_not fun y hy => Option.some.inj (hr.symm.trans hy) ▸ hm]
      exact ⟨fun h => Or.inl ⟨h, h ▸ hm⟩, fun h => h.elim (·.1) fun h => absurd h.2 hm⟩
  have hmem : ∀ (u : responder.Server M Z R B O S X) j, r ∈ zoneRRs MI u j ↔
      ∃ row ∈ recordRows MI u, row.zone.val = j ∧ rrOf (octetsOf MI u) row = some r := by
    intro u j
    simp only [zoneRRs, List.mem_filterMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  simp only [hmem, h.rows, h.view.octets]
  constructor
  · rintro ⟨_, hmap, hz, hr⟩
    obtain ⟨row, hin, rfl⟩ := List.mem_map.mp hmap
    rw [rrOf_moveRow] at hr
    exact ((hrow row hr).mp hz).imp (fun h => ⟨⟨row, hin, h.1, hr⟩, h.2⟩)
      fun h => ⟨h.1, _, ⟨row, hin, rfl, hr⟩, h.2⟩
  · rintro (⟨⟨row, hin, hz, hr⟩, hn⟩ | ⟨hk, _, ⟨row, hin, rfl, hr⟩, hm⟩)
    · exact ⟨_, List.mem_map_of_mem hin, (hrow row hr).mpr (Or.inl ⟨hz, hn⟩), by rw [rrOf_moveRow]; exact hr⟩
    · exact ⟨_, List.mem_map_of_mem hin, (hrow row hr).mpr (Or.inr ⟨hk, hm⟩), by rw [rrOf_moveRow]; exact hr⟩

/-- Zone `p` may give zone `dst` what it holds strictly below `on`: they are of
one CLASS, that is NS RRs alone, and a cut of `p` is at or above `on`. -/
structure Gives (s : responder.Server M Z R B O S X) (on : Dns.Name) (dst : Usize) (p : Nat) : Prop where
  ne : p ≠ dst.val
  cls : clOf MI s p = clOf MI s dst.val
  ns : ∀ r ∈ zoneRRs MI s p, StrictlyBelow r.name on → r.type.val = Dns.RRType.ns
  cut : ∃ c ∈ cutsAt MI s p, Dns.Name.AtOrBelow on c

/-- An RR zone `p` gives is an NS RR strictly below a cut of `p`. -/
theorem Gives.below {p : Nat} (h : Gives MI s on dst p) (hp : p < (zoneRows MI s).length) {n : Dns.Name}
    (hn : StrictlyBelow n on) : ∃ c ∈ cutsOf (orgOf MI s p) (zoneRRs MI s p), StrictlyBelow n c := by
  obtain ⟨c, hc, honc⟩ := h.cut
  rw [cutsAt_of MI s hp] at hc
  exact ⟨c, hc, below_trans hn.1 honc, fun he => hn.2
    (DnsResponderStoreShare.below_anti hn.1 (below_congr (eqv_refl _) (eqv_symm he) honc))⟩

/-- An RR another zone lost has moved. -/
theorem Moved.lost (h : Moved MI s on up dst t) {k : Nat} {r : Dns.RR}
    (hr : r ∈ zoneRRs MI s k) (hno : r ∉ zoneRRs MI t k) : Moves on up k r := by
  by_contra hm
  exact hno ((mem_moved MI h k r).mpr (Or.inl ⟨hr, hm⟩))

/-- The invariant after the move to zone `dst` at `on`, which holds only its SOA
RR and NS RRs. -/
theorem good_moved {config : responder.Config} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (h : Moved MI s on up dst t) (hto : dst.val < (zoneRows MI s).length) (horg : orgOf MI s dst.val = on)
    (honly : ∀ r ∈ zoneRRs MI s dst.val, r.type.val = Dns.RRType.soa ∨ r.type.val = Dns.RRType.ns)
    (hgive : ∀ p, up = some p → Gives MI s on dst p) : StoreGoodW MI w config t := by
  have hv := h.view
  have hup : up ≠ some dst.val := fun hu => (hgive _ hu).ne rfl
  have hmem := mem_moved MI h
  obtain ⟨rs, ht⟩ := h.kept
  have hL : t.octets_len = s.octets_len := by rw [ht]
  have hheld : (dataOf MI t).held = (dataOf MI s).held := by
    simp only [dataOf, h.rows, hv.octets, List.filterMap_map]
    exact congrArg (List.filterMap · _) (funext fun r => rrOf_moveRow _ _ _ _ _ r)
  have hheldz : ∀ k, ∀ r ∈ zoneRRs MI s k, r ∈ (dataOf MI s).held ∧ Dns.Name.Valid r.name := by
    intro k r hr
    obtain ⟨j, hj, -, hjr⟩ := (mem_zoneRRs MI s k r).mp hr
    obtain ⟨y, hy⟩ := hg.rows _ (List.getElem_mem hj)
    obtain rfl := Option.some.inj (hy.rr.symm.trans hjr)
    exact ⟨List.mem_filterMap.mpr ⟨_, List.getElem_mem hj, hjr⟩, hy.owner.1⟩
  -- a row that moves is an NS row of the zone `dst`'s CLASS
  have hmoves : ∀ {r y}, RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) r y →
      r ∈ recordRows MI s → Moves on up r.zone.val y → Gives MI s on dst r.zone.val ∧
        y.type.val = Dns.RRType.ns := by
    intro r y hy hr hm
    have hgv := hgive _ hm.1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact ⟨hgv, hgv.ns y ((mem_zoneRRs MI s _ y).mpr ⟨j, hj, rfl, hy.rr⟩) hm.2⟩
  have hsz := hg.sizes
  obtain ⟨sec, st, har⟩ := hsz.arenas
  refine {
    sizes := {
      sameConfig := by rw [ht]; exact hsz.sameConfig
      payload := hsz.payload
      zones := by rw [ht]; exact hsz.zones
      records := by rw [h.cap, show t.records_len = s.records_len by rw [ht]]; exact hsz.records
      blocked := by rw [ht]; exact hsz.blocked
      octets := by rw [hL, hv.octets]; exact hsz.octets
      arenas := ⟨sec, st, har.frame MI (by rw [ht]) (by rw [ht]) hv.octets⟩ }
    rows := fun r' hr' => ?_
    zoneRowsOk := fun k hk => ?_
    zones := fun zd hzd => ?_
    ttls := by rw [hheld]; exact hg.ttls
    origins := fun i j hi hj hij hc => ?_
    blocked := by
      rw [show blockedRows MI t = blockedRows MI s by rw [ht]; rfl, hL, hv.octets, hheld]
      exact hg.blocked
    apart := by
      have still : ∀ r, ∃ z, moveRow (octetsOf MI s) on up dst r = { r with zone := z } := fun r => by
        unfold moveRow; split <;> exact ⟨_, rfl⟩
      rw [h.rows]
      intro a ha b hb
      obtain ⟨a, old, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b, old', rfl⟩ := List.mem_map.mp hb
      obtain ⟨_, ea⟩ := still a
      obtain ⟨_, eb⟩ := still b
      rw [ea, eb]
      exact (((hg.apart a old b old').moved _).symm.moved _).symm
    apex := fun p hp hw => ?_ }
  · rw [h.rows] at hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨y, hy⟩ := hg.rows r hr
    rw [hv.octets, hL, hv.zones]
    refine ⟨y, ?_⟩
    by_cases hm : Moves on up r.zone.val y
    · rw [moveRow_of hy.rr hm]
      refine { rr := by rw [← hy.rr]; rfl, owner := hy.owner, data := hy.data, flat := hy.flat,
               ttl := hy.ttl, kind := hy.kind, rdlen := hy.rdlen, zone := ?_ }
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨hz, hzc⟩ := zone_of_row MI hg hj
      have := (hmoves hy hr hm).1.cls
      rw [clOf_eq MI s hz, clOf_eq MI s hto, hzc] at this
      rw [List.getElem?_eq_getElem hto, Option.map_some, ← fin16_inj this]
    · rw [moveRow_not fun y' hy' => Option.some.inj (hy.rr.symm.trans hy') ▸ hm]
      exact hy
  · have hk' : k < (zoneRows MI s).length := by rw [← hv.zones]; exact hk
    have hzz := hg.zoneRowsOk k hk'
    obtain ⟨r, hsr⟩ := hzz.soa
    simp only [hv.octets, hL, hv.zones]
    refine { origin := hzz.origin, cls := hzz.cls, soa := ⟨r, { hsr with row_eq := ?_ }⟩ }
    rw [h.rows, List.getElem?_map, hsr.row_eq, Option.map_some, moveRow_not fun y hy hm => ?_]
    have hrm := List.mem_of_getElem? hsr.row_eq
    obtain ⟨y', hy'⟩ := hg.rows r hrm
    obtain rfl := Option.some.inj (hy'.rr.symm.trans hy)
    have := (hmoves hy' hrm hm).2
    rw [(rrOf_fields hy).1, fin16_val, hsr.kind_soa] at this
    simp [Dns.RRType.ns, Dns.RRType.soa] at this
  · simp only [dataOf, List.mem_map] at hzd
    obtain ⟨⟨zr, k⟩, hp, rfl⟩ := hzd
    rw [hv.zones] at hp
    obtain ⟨hk, hzr⟩ := List.mem_zipIdx' hp
    have hold := hg.zones _ (zoneOf_mem MI s k hk)
    rw [← hzr] at hold
    have hO : (zoneOf MI s k zr).1.origin = orgOf MI s k := by rw [orgOf_eq MI s hk, hzr]
    change RulesSans ⟨(zoneOf MI s k zr).1.origin, cutsOf (zoneOf MI s k zr).1.origin (zoneRRs MI s k)⟩
      (fin16 zr.class) (zoneRRs MI s k) at hold
    show RulesSans ⟨(zoneOf MI t k zr).1.origin, cutsOf (zoneOf MI t k zr).1.origin (zoneRRs MI t k)⟩
      (fin16 zr.class) (zoneRRs MI t k)
    rw [show (zoneOf MI t k zr).1.origin = (zoneOf MI s k zr).1.origin by simp only [zoneOf, hv.octets]]
    by_cases hkt : k = dst.val
    · -- the zone at `on`: its SOA RR and NS RRs
      have hall : ∀ r ∈ zoneRRs MI t k, r ∈ zoneRRs MI s k ∨
          ∃ p, r ∈ zoneRRs MI s p ∧ Moves on up p r := fun r hr =>
        ((hmem k r).mp hr).imp (·.1) (·.2)
      obtain ⟨x, hx⟩ := hold.structure_sans.soa
      have hns : ∀ r p, r ∈ zoneRRs MI s p → Moves on up p r → r.type.val = Dns.RRType.ns := fun r p hr hm =>
        (hgive p hm.1).ns r hr hm.2
      refine rulesSans_soa_ns hold.structure_sans.origin_valid ⟨x, {
        mem := (hmem k x).mpr (Or.inl ⟨hx.mem, fun hm => hup (hkt ▸ hm.1)⟩), owner := hx.owner,
        rclass := hx.rclass, type := hx.type, unique := fun r hr hb hc hrt => ?_ }⟩ (fun r hr => ?_)
        fun a ha b hb => ?_
      · rcases hall r hr with hr | ⟨p, hr, hm⟩
        · refine hx.unique r hr ⟨hb.1, fun c hcm hrc => ?_⟩ hc hrt
          obtain ⟨c', hc', hcc⟩ := cutsOf_grow _ _ _ (fun q hq =>
            (hmem k q).mpr (Or.inl ⟨hq, fun hm => hup (hkt ▸ hm.1)⟩)) c hcm
          exact hb.2 c' hc' (below_trans hrc hcc)
        · have := hns r p hr hm
          rw [hrt] at this
          simp [Dns.RRType.ns, Dns.RRType.soa] at this
      · rcases hall r hr with hr | ⟨p, hr, hm⟩
        · exact { valid := (hheldz k r hr).2, rclass := (hold.in_zone r hr).1, below := (hold.in_zone r hr).2,
                  type := honly r (hkt ▸ hr) }
        · have hp : p < (zoneRows MI s).length := by
            obtain ⟨j, hj, rfl, -⟩ := (mem_zoneRRs MI s p r).mp hr
            exact (zone_of_row MI hg hj).1
          refine { valid := (hheldz p r hr).2, rclass := ?_, below := ?_, type := Or.inr (hns r p hr hm) }
          · rw [((base_of MI hg).inZone p hp r hr).1, (hgive p hm.1).cls, ← hkt, clOf_eq MI s hk, hzr]
          · rw [hO, hkt, horg]; exact hm.2.1
      · have hin : ∀ r ∈ zoneRRs MI t k, r ∈ (dataOf MI s).held := fun r hr =>
          (hall r hr).elim (fun hr => (hheldz k r hr).1) fun ⟨p, hr, _⟩ => (hheldz p r hr).1
        exact hg.ttls a (hin a ha) b (hin b hb)
    · -- another zone loses only NS RRs below its cut
      refine hold.of_subset (fun r hr => (hheldz k r hr).2)
        (fun r hr => ((hmem k r).mp hr).elim (·.1) fun h => absurd h.1 hkt)
        (fun r hr hno => ?_) fun r hr hno => ?_
      all_goals have hm := h.lost MI hr hno
      · exact (hgive k hm.1).ns r hr hm.2
      · rw [hO]; exact (hgive k hm.1).below MI hk hm.2
  · rw [← orgOf_eq MI t hi, ← orgOf_eq MI t hj, hv.org]
    simp only [hv.zones] at hi hj hc
    rw [orgOf_eq MI s hi, orgOf_eq MI s hj]
    exact hg.origins i j hi hj hij hc
  · have hp' : p < (zoneRows MI s).length := by rw [← hv.zones]; exact hp
    obtain ⟨r, hr⟩ := apexNs_iff.mp (hg.apex p hp' hw)
    have hro : Dns.Name.Equiv r.name (orgOf MI s p) := by rw [orgOf_eq MI s hp']; exact hr.owner
    refine apexNs_iff.mpr ⟨r, {
      mem := (hmem p r).mpr (Or.inl ⟨hr.mem, fun hm => ?_⟩)
      owner := by
        show Dns.Name.Equiv r.name (zoneOf MI t p _).1.origin
        rw [← orgOf_eq MI t hp, hv.org]; exact hro
      rclass := by simp only [hv.zones]; exact hr.rclass
      type := hr.type }⟩
    obtain ⟨c, hc, hrc⟩ := (hgive p hm.1).below MI hp' hm.2
    obtain ⟨q, hq⟩ := (cutsOf_source _ _).source c hc
    obtain rfl := hq.name_eq
    exact hrc.2 (DnsResponderStoreShare.below_anti hrc.1
      (below_congr (eqv_refl _) (eqv_symm hro) hq.below))

/-- What holds between the RRs of a zone, read from its rows. -/
theorem pairwise_zoneRRs (u : responder.Server M Z R B O S X) (k : Nat) (R : Dns.RR → Dns.RR → Prop) :
    (zoneRRs MI u k).Pairwise R ↔ ∀ i j (hi : i < (recordRows MI u).length) (hj : j < (recordRows MI u).length),
      i < j → ((recordRows MI u)[i]'hi).zone.val = k → ((recordRows MI u)[j]'hj).zone.val = k →
      ∀ x, rrOf (octetsOf MI u) ((recordRows MI u)[i]'hi) = some x →
      ∀ y, rrOf (octetsOf MI u) ((recordRows MI u)[j]'hj) = some y → R x y := by
  rw [zoneRRs, List.pairwise_filterMap, List.pairwise_filter, List.pairwise_iff_getElem]
  simp only [decide_eq_true_eq]

/-- The RRs of each zone stay apart when none that moves is one zone `dst` holds. -/
theorem moved_nodup {config : responder.Config} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (h : Moved MI s on up dst t)
    (hnd : ∀ k, k < (zoneRows MI s).length → (zoneRRs MI s k).Pairwise fun a b => ¬ Dns.SameRR a b)
    (hapart : ∀ p, ∀ x ∈ zoneRRs MI s p, Moves on up p x → ∀ y ∈ zoneRRs MI s dst.val, ¬ Dns.SameRR x y)
    (k : Nat) : (zoneRRs MI t k).Pairwise fun a b => ¬ Dns.SameRR a b := by
  rw [pairwise_zoneRRs]
  intro i j hi hj hij hzi hzj x hx y hy hxy
  have hi' : i < (recordRows MI s).length := by rw [h.rows, List.length_map] at hi; exact hi
  have hj' : j < (recordRows MI s).length := by rw [h.rows, List.length_map] at hj; exact hj
  simp only [h.rows, List.getElem_map, h.view.octets, rrOf_moveRow] at hzi hzj hx hy
  have same : ((recordRows MI s)[i]'hi').zone.val = ((recordRows MI s)[j]'hj').zone.val → False := fun he =>
    (pairwise_zoneRRs MI s _ _).mp (hnd _ (zone_of_row MI hg hj').1) i j hi' hj' hij he rfl x hx y hy hxy
  have hmx := (mem_zoneRRs MI s _ x).mpr ⟨i, hi', rfl, hx⟩
  have hmy := (mem_zoneRRs MI s _ y).mpr ⟨j, hj', rfl, hy⟩
  have stay : ∀ {r : responder.RecordRow} {a}, rrOf (octetsOf MI s) r = some a → ¬ Moves on up r.zone.val a →
      moveRow (octetsOf MI s) on up dst r = r := fun hr hm =>
    moveRow_not fun y hy => Option.some.inj (hr.symm.trans hy) ▸ hm
  by_cases mx : Moves on up ((recordRows MI s)[i]'hi').zone.val x <;>
    by_cases my : Moves on up ((recordRows MI s)[j]'hj').zone.val y
  · exact same (Option.some.inj (mx.1.symm.trans my.1))
  · rw [moveRow_of hx mx] at hzi
    rw [stay hy my, ← hzi] at hzj
    exact hapart _ x hmx mx y (hzj ▸ hmy) hxy
  · rw [moveRow_of hy my] at hzj
    rw [stay hx mx, ← hzj] at hzi
    exact hapart _ y hmy my x (hzi ▸ hmx) (DnsResponderLookupSets.sameRR_symm hxy)
  · rw [stay hx mx] at hzi
    rw [stay hy my] at hzj
    exact same (hzi.trans hzj.symm)

end DnsResponderStore
