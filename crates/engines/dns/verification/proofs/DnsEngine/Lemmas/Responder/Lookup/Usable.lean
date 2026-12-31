import DnsEngine.Effect.Responder.Resolve.ServesCut
import DnsEngine.Effect.Responder.Resolve.Usable
import DnsEngine.Lemmas.Responder.Lookup.Chain.Visited
import DnsEngine.Lemmas.Responder.Lookup.Format
import DnsEngine.Lemmas.Responder.Store.CutPartner

/-! # The addresses the server may use (RFC 2181 6.1)

`usable_rfc`: `Server::usable` answers whether the addresses held for a name are
among the data the server may use (`Dns.UsableData`): under no cut of their zone,
or the addresses of a name server of a cut. -/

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

/-- `ns` is an NS RR of the zone at one of its cuts, and its target is `host`. -/
structure Serves (z : Dns.Zone) (host : Dns.Name) (ns : Dns.RR) (t : Dns.Name) : Prop where
  target : ns.rdata = .ns t
  atCut : ∃ c ∈ z.cuts, Dns.Name.Equiv ns.name c
  host : Dns.Name.Equiv host t

/-- Record row `j` is of zone `z`, and `Serves` the name `host`. -/
def ServesAt (z : Usize) (hzl : z.val < (zoneRows MI s).length) (host : Dns.Name) (j : Nat) : Prop :=
  ∃ (hj : j < (recordRows MI s).length) (ns : Dns.RR) (t : Dns.Name),
    ((recordRows MI s)[j]'hj).zone = z ∧ rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some ns ∧
      Serves (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1 host ns t

/-- What `serves_cut` finds at one row. -/
theorem serves_at (hlaw : DnsResponderArena.MemoryLawful MI) (hg : StoreGood MI config s) {z : Usize}
    (hzl : z.val < (zoneRows MI s).length) {x : Slice U8} {a : Usize} {host : Dns.Name} {rest : Dns.Bytes} (hv : host.Valid)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = host.flat ++ rest) {j : Usize}
    (hj : j.val < s.records_len.val) {b : Bool} (at_ : DnsEffect.Responder.Resolve.ServesCut.At MI s z x a j b) :
    b = true ↔ ServesAt MI z hzl host j.val := by
  obtain ⟨hjl, ns, hread, hns⟩ := row_view MI hlaw (hg.toW MI none) j hj
  obtain ⟨o, ho, hov⟩ := octets_ok MI hlaw s
  have fits := (rowOk_rrFits hns hg.sizes.octets).1.2.2.1
  have type : ns.type.val = ((recordRows MI s)[j.val]'hjl).kind.val := by rw [(rrOf_fields hns.rr).1, fin16_val]
  -- the only RR that can stand at the row is `ns`
  have isRow : ServesAt MI z hzl host j.val ↔ ((recordRows MI s)[j.val]'hjl).zone = z ∧
      ∃ t, Serves (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1 host ns t :=
    ⟨fun ⟨_, ns', t, hz, hrr, serves⟩ => ⟨hz, t, Option.some.inj (hrr.symm.trans hns.rr) ▸ serves⟩,
      fun ⟨hz, t, serves⟩ => ⟨hjl, ns, t, hz, hns.rr, serves⟩⟩
  -- an NS row holds its target
  have target : ((recordRows MI s)[j.val]'hjl).kind = responder.store.NS → ∃ t : Dns.Name, ns.rdata = .ns t ∧ ∃ b,
      zones.same_name o ((recordRows MI s)[j.val]'hjl).data x a = ok b ∧ (b = true ↔ Dns.Name.Equiv t host) := by
    intro isNs
    obtain ⟨t, rdata, valid⟩ := DnsResponderLookupReferral.ns_rdata (by rw [type, isNs, NS_val]; rfl) fits
    obtain ⟨rest, octets⟩ := drop_of_at' (x := o) (b := t.flat)
      (by rw [← hov]; exact at_of_slice (hns.flat.trans (by rw [rdata]; rfl)))
    exact ⟨t, rdata, DnsEngineNames.zones_same_name_rfc o x _ _ t host _ _ valid hv octets hx⟩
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
    exact iff.mpr (eqv_symm serves.host)
  | target read isNs octets same cut =>
    obtain rfl := DnsEffect.Lib.ok_inj (hread.symm.trans read)
    obtain rfl := DnsEffect.Lib.ok_inj (ho.symm.trans octets)
    obtain ⟨t, rdata, b, same', iff⟩ := target isNs.2
    obtain rfl := DnsEffect.Lib.ok_inj (same'.symm.trans same)
    rw [is_cut_rfc MI hlaw (hg.toW MI none) z hzl o _ ns.name _ hns.owner.1 (drop_of_nameAt o hov hns.owner) cut]
    exact ⟨fun atCut => ⟨isNs.1, t, rdata, atCut, eqv_symm (iff.mp rfl)⟩, fun ⟨_, _, serves⟩ => serves.atCut⟩

/-- `serves_cut`: whether `host` is a name server of a cut of zone `z`. -/
theorem serves_cut_rfc (hlaw : DnsResponderArena.MemoryLawful MI) (hg : StoreGood MI config s) {z : Usize}
    (hzl : z.val < (zoneRows MI s).length) {x : Slice U8} {a : Usize} {host : Dns.Name} {rest : Dns.Bytes} (hv : host.Valid)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = host.flat ++ rest) {b : Bool}
    (h : responder.resolve.Server.serves_cut MI s z x a = ok b) :
    b = true ↔ ∃ ns ∈ zoneRRs MI s z.val, ∃ t, Serves (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1 host ns t := by
  have from_ : ∀ {i : Usize} {v : Bool}, DnsEffect.Responder.Resolve.ServesCut MI s z x a i v →
      (v = true ↔ ∃ j, i.val ≤ j ∧ ServesAt MI z hzl host j) := by
    intro i v walk
    induction walk with
    | found lt answer =>
      obtain ⟨rfl, at_⟩ := answer
      exact iff_of_true rfl ⟨_, le_rfl, (serves_at MI hlaw hg hzl hv hx lt at_).mp rfl⟩
    | @next i i1 v lt pass succ rest ih =>
      rw [ih, succ]
      refine ⟨fun ⟨j, le, at_⟩ => ⟨j, by omega, at_⟩, fun ⟨j, le, at_⟩ => ⟨j, ?_, at_⟩⟩
      rcases Nat.eq_or_lt_of_le le with rfl | lt'
      · exact absurd ((serves_at MI hlaw hg hzl hv hx lt pass).mpr at_) (by simp)
      · exact lt'
    | done ge =>
      refine ⟨nofun, fun ⟨j, le, hj, _⟩ => ?_⟩
      have := lt_records MI (hg.toW MI none) hj
      omega
  rw [from_ ((DnsEffect.Responder.Resolve.serves_cut_effect MI s z x a b).mp h)]
  constructor
  · rintro ⟨j, -, hj, ns, t, hz, hrr, serves⟩
    exact ⟨ns, (DnsResponderStore.mem_zoneRRs MI s _ ns).mpr ⟨j, hj, by rw [hz], hrr⟩, t, serves⟩
  · rintro ⟨ns, mem, t, serves⟩
    obtain ⟨j, hj, hz, hrr⟩ := (DnsResponderStore.mem_zoneRRs MI s _ ns).mp mem
    exact ⟨j, Nat.zero_le _, hj, ns, t, UScalar.eq_of_val_eq hz, hrr, serves⟩

/-- Zone row `z` is the one zone that holds the address `y` (`StoreGood.owned`): the closest to the name. -/
theorem best_zone_address (hlaw : DnsResponderArena.MemoryLawful MI) (hg : StoreGood MI config s) {z : Usize}
    (hzl : z.val < (zoneRows MI s).length) {y : Dns.RR} (mem : y ∈ zoneRRs MI s z.val)
    (address : y.type.val = Dns.RRType.a ∨ y.type.val = Dns.RRType.aaaa) {cls : U16} (class_ : y.rclass.val = cls.val)
    {x : Slice U8} {a : Usize} {host : Dns.Name} {rest : Dns.Bytes} (hv : host.Valid)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = host.flat ++ rest) (owner : Dns.Name.Equiv y.name host)
    {best : Option Usize} (h : responder.store.Server.best_zone MI s x a cls = ok best) : best = some z := by
  obtain ⟨sameClass, inZone⟩ := (hg.zones _ (zoneOf_mem MI s _ hzl)).in_zone y mem
  have ofClass : clOf MI s z.val = fin16 cls :=
    (clOf_eq MI s hzl).trans (sameClass.symm.trans (Fin.ext (class_.trans (fin16_val _).symm)))
  have below : Dns.Name.AtOrBelow host (orgOf MI s z.val) := by
    rw [orgOf_eq MI s hzl]; exact below_trans (below_of_eqv (eqv_symm owner)) inZone
  have ⟨found, nowhere⟩ := best_zone_max MI hlaw (hg.toW MI none) x a host rest hv hx cls best h
  cases best with
  | none => exact (nowhere rfl _ hzl ofClass below).elim
  | some p =>
    have closest := found p rfl
    by_contra other
    -- the zone `p` is inside zone `z`, which then holds no address of a name in `p`
    have inner : Dns.Name.AtOrBelow (orgOf MI s p.val) (orgOf MI s z.val) :=
      (DnsResponderStoreShare.below_total closest.below below).elim id fun inside =>
        below_of_eqv (eqv_symm (DnsResponderStoreShare.below_of_length inside (closest.most _ hzl ofClass below)))
    have kind := (hg.owned z.val p.val hzl closest.lt (fun same => other (congrArg some (UScalar.eq_of_val_eq same.symm)))
      (ofClass.trans closest.cls_eq.symm) inner y mem (below_trans (below_of_eqv owner) closest.below)).2
    rcases address with type | type <;> rw [type] at kind <;> exact absurd kind (by decide)

/-- `usable`: whether the server may use an address held for the name `host`
at `t` (`Dns.UsableData`). -/
theorem usable_rfc (hlaw : DnsResponderArena.MemoryLawful MI) (hg : StoreGood MI config s) {rp : responder.write.Reply}
    {t : Usize} {host : Dns.Name} (hv : host.Valid) (staged : StagedName MI s rp t host) {cls : U16} {b : Bool}
    (h : responder.resolve.Server.usable MI s t cls = ok b) {y : Dns.RR} (held : y ∈ (dataOf MI s).held) {six : Bool}
    (addr : DnsResponderLookupReferral.AddrOf six cls host y) : b = true ↔ UsableNow MI s y := by
  obtain ⟨type, class_, owner⟩ := addr
  have address := type.imp_right And.right
  obtain ⟨row, inRows, rr⟩ := List.mem_filterMap.mp held
  obtain ⟨j, inUse, isRow⟩ := List.getElem_of_mem inRows
  obtain ⟨_, rowOk⟩ := hg.rows _ inRows
  have hzl := zone_lt rowOk
  have mem : y ∈ zoneRRs MI s row.zone.val := (DnsResponderStore.mem_zoneRRs MI s _ y).mpr ⟨j, inUse, by rw [isRow], isRow ▸ rr⟩
  have zoneMem := zoneOf_mem MI s _ hzl
  -- no other zone holds the address, so the server may use it when its zone may
  suffices b = true ↔ Dns.ZoneDataUsable (zoneOf MI s row.zone.val ((zoneRows MI s)[row.zone.val]'hzl)).1 (zoneRRs MI s row.zone.val) y by
    rw [this]
    refine ⟨fun usable => ⟨held, fun _ => ⟨_, zoneMem, mem, usable⟩⟩, fun usable => ?_⟩
    obtain ⟨z, hz, memz, usable⟩ := usable.2 ⟨_, zoneMem, mem⟩
    obtain ⟨p, hp, rfl⟩ := mem_zones MI s hz
    by_cases same : p = row.zone.val
    · subst same; exact usable
    · have ns := (hg.rrsets p _ hp hzl same y memz y mem (by exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩)).1
      rw [ns] at address; exact absurd address (by decide)
  have hgw := hg.toW MI none
  have hz : row.zone.val < s.zones_len.val := zoneRows_length MI hgw ▸ hzl
  have rclass := ((hg.zones _ zoneMem).in_zone · · |>.1)
  cases (DnsEffect.Responder.Resolve.usable_effect MI s t cls b).mp h with
  | noZone view zone =>
    obtain ⟨_, here⟩ := drop_of_at (staged _ view)
    cases best_zone_address MI hlaw hg hzl mem address class_ hv here owner zone
  | noCut view zone cut =>
    obtain ⟨_, here⟩ := drop_of_at (staged _ view)
    obtain rfl := Option.some.inj (best_zone_address MI hlaw hg hzl mem address class_ hv here owner zone)
    exact iff_of_true rfl (.inl fun c hc above =>
      DnsResponderLookupChain.cut_of_none MI hlaw hgw _ hz _ _ host _ hv here hzl cut c hc (below_trans (below_of_eqv (eqv_symm owner)) above))
  | @cut _ _ i _ view zone cut serves =>
    obtain ⟨_, here⟩ := drop_of_at (staged _ view)
    obtain rfl := Option.some.inj (best_zone_address MI hlaw hg hzl mem address class_ hv here owner zone)
    obtain ⟨hil, r, cand⟩ := (cut_of_spec MI hlaw hgw _ hz _ _ host _ hv here _ hzl
      (DnsResponderLookupNegative.origin_at MI hgw _ hzl) _ cut i rfl).cand
    -- a cut is above the address, so it can only be the address of a name server
    have under : ¬ ∀ c ∈ (zoneOf MI s row.zone.val ((zoneRows MI s)[row.zone.val]'hzl)).1.cuts,
        ¬ Dns.Name.AtOrBelow y.name c := fun none_ => by
      obtain ⟨c, hc, above⟩ := (cutsOf_source _ _).cover r
        ((DnsResponderStore.mem_zoneRRs MI s _ r).mpr ⟨i.val, hil, by rw [cand.zone_eq], cand.rr⟩)
        (by rw [(rrOf_fields cand.rr).1, fin16_val, cand.kind_ns, NS_val]; rfl) cand.below_origin cand.ne_origin
      exact none_ c hc (below_trans (below_of_eqv owner) (below_trans cand.above_name above))
    have notAtCut : ∀ k, y.type.val = k → k ≠ Dns.RRType.a → k ≠ Dns.RRType.aaaa → False := by
      rintro _ rfl h1 h28; exact address.elim h1 h28
    rw [serves_cut_rfc MI hlaw hg hzl hv here serves, Dns.ZoneDataUsable, or_iff_right under, Dns.CutDataUsable, or_iff_right]
    · exact ⟨fun ⟨ns, hns, t, at_⟩ => ⟨address, ns, hns, t, at_.target, at_.atCut, eqv_trans owner at_.host,
          (rclass ns hns).trans (rclass y mem).symm⟩,
        fun ⟨_, ns, hns, t, target, atCut, toHost, _⟩ => ⟨ns, hns, t, target, atCut, eqv_trans (eqv_symm owner) toHost⟩⟩
    · rintro ⟨-, -, -, type⟩
      rcases type with h | h | h | h | h | h | ⟨h, -⟩ <;> exact notAtCut _ h (by decide) (by decide)

end DnsResponderLookupSets
