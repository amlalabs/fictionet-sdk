import DnsEngine.Effect.Responder.Resolve.ServesCut
import DnsEngine.Effect.Responder.Resolve.Usable
import DnsEngine.Lemmas.Responder.Lookup.Chain.Visited
import DnsEngine.Lemmas.Responder.Lookup.Format

/-! # The address records a zone may use (RFC 2181 6.1)

`usable_rfc`: for an address record of the store, `Server::usable` answers
whether it is among the data the server may use (`Dns.UsableData`): under no
cut of its zone, or the address of a name server of a cut. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupExact

namespace DnsResponderLookupSets
variable {M Z R B O S X : Type}

/-- The data that the server may use (`Dns.UsableData`). -/
def UsableNow (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) : Dns.RR → Prop :=
  Dns.UsableData (dataOf MI s).zones (dataOf MI s).held

/-- A step of the lookup changes no data, so the server may use the same. -/
theorem usableNow_keeps {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : DnsResponderLookupFrame.Keeps MI k s s') : UsableNow MI s' = UsableNow MI s := by
  unfold UsableNow; rw [h.frame.data]

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {s : responder.Server M Z R B O S X}

/-- `is_cut`: whether the name is a cut of the zone. -/
theorem is_cut_rfc (hlaw : DnsResponderArena.MemoryLawful MI) {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : n.Valid) (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {b : Bool}
    (h : responder.store.Server.is_cut MI s z x a = ok b) :
    b = true ↔ ∃ c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.cuts, Dns.Name.Equiv n c := by
  have hz : z.val < s.zones_len.val := zoneRows_length MI hg ▸ hzl
  cases (DnsEffect.Responder.Store.is_cut_effect MI s z x a b).mp h with
  | noCut cut =>
    have none_ := DnsResponderLookupChain.cut_of_none MI hlaw hg z hz x a n rest hv hx hzl cut
    exact ⟨nofun, fun ⟨c, hc, he⟩ => (none_ c hc (below_of_eqv he)).elim⟩
  | cut cut owned =>
    exact cut_owned_iff MI hlaw hg z hz x a n rest hv hx _ hzl
      (DnsResponderLookupNegative.origin_at MI hg z.val hzl) cut owned

/-- `ns` is an NS RR of the zone at one of its cuts, and its target owns `y`. -/
structure Serves (z : Dns.Zone) (y ns : Dns.RR) (t : Dns.Name) : Prop where
  target : ns.rdata = .ns t
  atCut : ∃ c ∈ z.cuts, Dns.Name.Equiv ns.name c
  owner : Dns.Name.Equiv y.name t

/-- Record row `j` is of `row`'s zone, and `Serves` the RR `y`. -/
def ServesAt (z : Dns.Zone) (row : responder.RecordRow) (y : Dns.RR) (j : Nat) : Prop :=
  ∃ (hj : j < (recordRows MI s).length) (ns : Dns.RR) (t : Dns.Name),
    ((recordRows MI s)[j]'hj).zone = row.zone ∧ rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some ns ∧
      Serves z y ns t

/-- What `serves_cut` finds at one row. -/
theorem serves_at (hlaw : DnsResponderArena.MemoryLawful MI) (hg : StoreGood MI config s) {row : responder.RecordRow}
    {y : Dns.RR} (hy : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (hzl : row.zone.val < (zoneRows MI s).length) {j : Usize} (hj : j.val < s.records_len.val) {b : Bool}
    (at_ : DnsEffect.Responder.Resolve.ServesCut.At MI s row j b) :
    b = true ↔ ServesAt MI (s := s) (zoneOf MI s row.zone.val ((zoneRows MI s)[row.zone.val]'hzl)).1 row y j.val := by
  obtain ⟨hjl, ns, hread, hns⟩ := row_view MI hlaw (hg.toW MI none) j hj
  obtain ⟨o, ho, hov⟩ := octets_ok MI hlaw s
  have fits := (rowOk_rrFits hns hg.sizes.octets).1.2.2.1
  have type : ns.type.val = ((recordRows MI s)[j.val]'hjl).kind.val := by rw [(rrOf_fields hns.rr).1, fin16_val]
  -- the only RR that can stand at the row is `ns`
  have isRow : ServesAt MI (s := s) (zoneOf MI s row.zone.val ((zoneRows MI s)[row.zone.val]'hzl)).1 row y j.val ↔
      ((recordRows MI s)[j.val]'hjl).zone = row.zone ∧
        ∃ t, Serves (zoneOf MI s row.zone.val ((zoneRows MI s)[row.zone.val]'hzl)).1 y ns t :=
    ⟨fun ⟨_, ns', t, hz, hrr, serves⟩ => ⟨hz, t, Option.some.inj (hrr.symm.trans hns.rr) ▸ serves⟩,
      fun ⟨hz, t, serves⟩ => ⟨hjl, ns, t, hz, hns.rr, serves⟩⟩
  -- an NS row holds its target
  have target : ((recordRows MI s)[j.val]'hjl).kind = responder.store.NS → ∃ t : Dns.Name, ns.rdata = .ns t ∧ ∃ b,
      zones.same_name o ((recordRows MI s)[j.val]'hjl).data o row.owner = ok b ∧ (b = true ↔ Dns.Name.Equiv t y.name) := by
    intro isNs
    obtain ⟨t, rdata, valid⟩ := DnsResponderLookupReferral.ns_rdata (by rw [type, isNs, NS_val]; rfl) fits
    obtain ⟨rest, octets⟩ := drop_of_at' (x := o) (b := t.flat)
      (by rw [← hov]; exact at_of_slice (hns.flat.trans (by rw [rdata]; rfl)))
    exact ⟨t, rdata, DnsEngineNames.zones_same_name_rfc o o _ _ t y.name _ _ valid hy.owner.1 octets
      (drop_of_nameAt o hov hy.owner)⟩
  rw [isRow]
  cases at_ with
  | other read notNs =>
    obtain rfl := DnsEffect.Lib.ok_inj (hread.symm.trans read)
    refine ⟨nofun, fun ⟨hz, t, serves⟩ => (notNs ⟨hz, UScalar.eq_of_val_eq ?_⟩).elim⟩
    rw [← type, type_of_ns fits serves.target, NS_val]
  | elsewhere read isNs octets same =>
    obtain rfl := DnsEffect.Lib.ok_inj (hread.symm.trans read)
    obtain rfl := DnsEffect.Lib.ok_inj (ho.symm.trans octets)
    obtain ⟨t, rdata, b, same', iff⟩ := target isNs.2
    obtain rfl := DnsEffect.Lib.ok_inj (same'.symm.trans same)
    refine ⟨nofun, fun ⟨_, t', serves⟩ => ?_⟩
    obtain rfl : t = t' := by have := rdata.symm.trans serves.target; injection this
    exact iff.mpr (eqv_symm serves.owner)
  | target read isNs octets same cut =>
    obtain rfl := DnsEffect.Lib.ok_inj (hread.symm.trans read)
    obtain rfl := DnsEffect.Lib.ok_inj (ho.symm.trans octets)
    obtain ⟨t, rdata, b, same', iff⟩ := target isNs.2
    obtain rfl := DnsEffect.Lib.ok_inj (same'.symm.trans same)
    rw [is_cut_rfc MI hlaw (hg.toW MI none) row.zone hzl o _ ns.name _ hns.owner.1 (drop_of_nameAt o hov hns.owner) cut]
    exact ⟨fun atCut => ⟨isNs.1, t, rdata, atCut, eqv_symm (iff.mp rfl)⟩, fun ⟨_, _, serves⟩ => serves.atCut⟩

/-- `serves_cut`: whether a name server of a cut of `row`'s zone owns `y`. -/
theorem serves_cut_rfc (hlaw : DnsResponderArena.MemoryLawful MI) (hg : StoreGood MI config s)
    {row : responder.RecordRow} {y : Dns.RR}
    (hy : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (hzl : row.zone.val < (zoneRows MI s).length) {b : Bool}
    (h : responder.resolve.Server.serves_cut MI s row = ok b) :
    b = true ↔ ∃ ns ∈ zoneRRs MI s row.zone.val, ∃ t,
      Serves (zoneOf MI s row.zone.val ((zoneRows MI s)[row.zone.val]'hzl)).1 y ns t := by
  have from_ : ∀ {i : Usize} {v : Bool}, DnsEffect.Responder.Resolve.ServesCut MI s row i v →
      (v = true ↔ ∃ j, i.val ≤ j ∧
        ServesAt MI (s := s) (zoneOf MI s row.zone.val ((zoneRows MI s)[row.zone.val]'hzl)).1 row y j) := by
    intro i v walk
    induction walk with
    | found lt answer =>
      obtain ⟨rfl, at_⟩ := answer
      exact iff_of_true rfl ⟨_, le_rfl, (serves_at MI hlaw hg hy hzl lt at_).mp rfl⟩
    | @next i i1 v lt pass succ rest ih =>
      rw [ih, succ]
      refine ⟨fun ⟨j, le, at_⟩ => ⟨j, by omega, at_⟩, fun ⟨j, le, at_⟩ => ⟨j, ?_, at_⟩⟩
      rcases Nat.eq_or_lt_of_le le with rfl | lt'
      · exact absurd ((serves_at MI hlaw hg hy hzl lt pass).mpr at_) (by simp)
      · exact lt'
    | done ge =>
      refine ⟨nofun, fun ⟨j, le, hj, _⟩ => ?_⟩
      have := lt_records MI (hg.toW MI none) hj
      omega
  rw [from_ ((DnsEffect.Responder.Resolve.serves_cut_effect MI s row b).mp h)]
  constructor
  · rintro ⟨j, -, hj, ns, t, hz, hrr, serves⟩
    exact ⟨ns, (DnsResponderStore.mem_zoneRRs MI s _ ns).mpr ⟨j, hj, by rw [hz], hrr⟩, t, serves⟩
  · rintro ⟨ns, mem, t, serves⟩
    obtain ⟨j, hj, hz, hrr⟩ := (DnsResponderStore.mem_zoneRRs MI s _ ns).mp mem
    exact ⟨j, Nat.zero_le _, hj, ns, t, UScalar.eq_of_val_eq hz, hrr, serves⟩

/-- `usable` for an address record: whether its zone may use it. -/
theorem usable_zone (hlaw : DnsResponderArena.MemoryLawful MI) (hg : StoreGood MI config s) {row : responder.RecordRow}
    {y : Dns.RR} (hy : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (mem : y ∈ zoneRRs MI s row.zone.val) (address : y.type.val = Dns.RRType.a ∨ y.type.val = Dns.RRType.aaaa)
    (hzl : row.zone.val < (zoneRows MI s).length) {b : Bool}
    (h : responder.resolve.Server.usable MI s row = ok b) :
    b = true ↔ Dns.ZoneDataUsable (zoneOf MI s row.zone.val ((zoneRows MI s)[row.zone.val]'hzl)).1
      (zoneRRs MI s row.zone.val) y := by
  have hgw := hg.toW MI none
  have hz : row.zone.val < s.zones_len.val := zoneRows_length MI hgw ▸ hzl
  obtain ⟨o, ho, hov⟩ := octets_ok MI hlaw s
  have named := drop_of_nameAt o hov hy.owner
  have rclass := ((hg.zones _ (zoneOf_mem MI s _ hzl)).in_zone · · |>.1)
  cases (DnsEffect.Responder.Resolve.usable_effect MI s row b).mp h with
  | noCut octets cut =>
    obtain rfl := DnsEffect.Lib.ok_inj (ho.symm.trans octets)
    exact iff_of_true rfl
      (.inl (DnsResponderLookupChain.cut_of_none MI hlaw (hg.toW MI none) row.zone hz o _ y.name _ hy.owner.1 named hzl cut))
  | @cut _ i _ octets cut serves =>
    obtain rfl := DnsEffect.Lib.ok_inj (ho.symm.trans octets)
    obtain ⟨hil, r, cand⟩ := (cut_of_spec MI hlaw hgw row.zone hz o _ y.name _ hy.owner.1 named _ hzl
      (DnsResponderLookupNegative.origin_at MI (hg.toW MI none) row.zone.val hzl) _ cut i rfl).cand
    -- a cut is above the record, so it can only be the address of a name server
    have under : ¬ ∀ c ∈ (zoneOf MI s row.zone.val ((zoneRows MI s)[row.zone.val]'hzl)).1.cuts,
        ¬ Dns.Name.AtOrBelow y.name c := fun none_ => by
      obtain ⟨c, hc, above⟩ := (cutsOf_source _ _).cover r
        ((DnsResponderStore.mem_zoneRRs MI s _ r).mpr ⟨i.val, hil, by rw [cand.zone_eq], cand.rr⟩)
        (by rw [(rrOf_fields cand.rr).1, fin16_val, cand.kind_ns, NS_val]; rfl) cand.below_origin cand.ne_origin
      exact none_ c hc (below_trans cand.above_name above)
    have notAtCut : ∀ k, y.type.val = k → k ≠ Dns.RRType.a → k ≠ Dns.RRType.aaaa → False := by
      rintro _ rfl h1 h28; exact address.elim h1 h28
    rw [serves_cut_rfc MI hlaw hg hy hzl serves, Dns.ZoneDataUsable, or_iff_right under, Dns.CutDataUsable, or_iff_right]
    · exact ⟨fun ⟨ns, hns, t, at_⟩ => ⟨address, ns, hns, t, at_.target, at_.atCut, at_.owner,
          (rclass ns hns).trans (rclass y mem).symm⟩,
        fun ⟨_, ns, hns, t, target, atCut, owner, _⟩ => ⟨ns, hns, t, target, atCut, owner⟩⟩
    · rintro ⟨-, -, -, type⟩
      rcases type with h | h | h | h | h | h | ⟨h, -⟩ <;> exact notAtCut _ h (by decide) (by decide)

/-- `usable` for an address record of the store: whether the server may use
it (`Dns.UsableData`). No other zone holds the record (`StoreGood.rrsets`). -/
theorem usable_rfc (hlaw : DnsResponderArena.MemoryLawful MI) (hg : StoreGood MI config s) {i : Nat}
    (hil : i < (recordRows MI s).length) {y : Dns.RR}
    (hy : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) ((recordRows MI s)[i]'hil) y)
    (address : y.type.val = Dns.RRType.a ∨ y.type.val = Dns.RRType.aaaa) {b : Bool}
    (h : responder.resolve.Server.usable MI s ((recordRows MI s)[i]'hil) = ok b) :
    b = true ↔ UsableNow MI s y := by
  have hzl : ((recordRows MI s)[i]'hil).zone.val < (zoneRows MI s).length := by
    by_contra past
    have := hy.zone
    rw [List.getElem?_eq_none (by omega)] at this
    cases this
  have mem := (DnsResponderStore.mem_zoneRRs MI s _ y).mpr ⟨i, hil, rfl, hy.rr⟩
  have zoneMem := zoneOf_mem MI s _ hzl
  rw [usable_zone MI hlaw hg hy mem address hzl h]
  refine ⟨fun usable => ⟨held_of_row MI s i hil hy.rr, fun _ => ⟨_, zoneMem, mem, usable⟩⟩, fun usable => ?_⟩
  obtain ⟨z, hz, memz, usable⟩ := usable.2 ⟨_, zoneMem, mem⟩
  obtain ⟨p, hp, rfl⟩ := mem_zones MI s hz
  by_cases same : p = ((recordRows MI s)[i]'hil).zone.val
  · subst same; exact usable
  · have ns := (hg.rrsets p _ hp hzl same y memz y mem (by exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩)).1
    rw [ns] at address; exact absurd address (by decide)

/-- A row `addresses_of` looks at is an address record. -/
theorem address_of_wanted {o : Dns.Bytes} {row : responder.RecordRow} {six : Bool} {cls : U16} {y : Dns.RR}
    (hy : rrOf o row = some y) (h : DnsEffect.Responder.Resolve.wantedB row six cls = true) :
    y.type.val = Dns.RRType.a ∨ y.type.val = Dns.RRType.aaaa := by
  simp only [DnsEffect.Responder.Resolve.wantedB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [(rrOf_fields hy).1, fin16_val]
  rcases h.1 with h | ⟨-, h⟩
  · exact .inl (by rw [h, DnsEffect.Responder.Store.A_val]; rfl)
  · exact .inr (by rw [h, DnsEffect.Responder.Store.AAAA_val]; rfl)

end DnsResponderLookupSets
