import DnsEngine.Lemmas.Responder.Store.Push
import DnsEngine.Lemmas.Responder.Store.CutPartner
import DnsEngine.Effect.Responder.Store.DataBelow
import DnsEngine.Effect.Responder.Store.ZonePlaceOk

/-! # What `zone_place_ok` accepts

`zone_place_ok_spec`: an origin `Server::zone_place_ok` accepts is a place for
a new zone (`DnsResponderStoreShare.Place`) inside the zone it answers, read
through `best_zone_max`, `cut_of_spec` and `data_below_spec`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun
open DnsResponderStoreShare (Place below_anti below_cg below_eqv below_tr below_total below_of_length eqv_rf)

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- `data_below` looks for a row of a zone whose origin is not at or below the
name, with an owner that is, but for NS rows and DS rows at the name itself. -/
theorem data_below_rows (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (cls : U16) (n : Dns.Name) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ []) :
    ∃ b, responder.store.Server.data_below MI s x cls = ok b ∧ (b = true ↔ ∃ j < s.records_len.val, ∃ y,
      RowHit MI s (fun r y => r.class = cls ∧ (Dns.Name.AtOrBelow y.name n ∧
      ¬ Dns.Name.AtOrBelow (orgOf MI s r.zone.val) n) ∧
      ¬ (r.kind = responder.store.NS ∨ (r.kind = responder.store.DS ∧ Dns.Name.Equiv y.name n))) j y) := by
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨b, hs, hiff⟩ := DnsEffect.Responder.Store.Scan.build_bool
    (go := DnsEffect.Responder.Store.DataBelow.Pass MI s x cls)
    (hit := fun i v => v = true ∧ DnsEffect.Responder.Store.DataBelow.Hit MI s x cls i)
    (fun j => ∃ y, RowHit MI s (fun r y => r.class = cls ∧ (Dns.Name.AtOrBelow y.name n ∧
      ¬ Dns.Name.AtOrBelow (orgOf MI s r.zone.val) n) ∧
      ¬ (r.kind = responder.store.NS ∨ (r.kind = responder.store.DS ∧ Dns.Name.Equiv y.name n))) j y)
    (n := s.records_len.val) (by scalar_tac)
    (by
      intro i hi
      obtain ⟨hil, y, b1, ho⟩ := owned_by_row MI hlaw hg i hi x 0#usize n [] hv hx
      obtain ⟨zr, hz⟩ := zone_origin MI hlaw hg _ (zone_of_row MI hg hil).1
      obtain ⟨inner, hin, hinv⟩ := DnsEngineNames.zones_below_rfc oc x _ 0#usize _ n _ _
        hz.origin.1 hv (drop_of_nameAt oc hov hz.origin) hx
      obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_below_rfc oc x _ 0#usize y.name n _ _
        ho.row.owner.1 hv (drop_of_nameAt oc hov ho.row.owner) hx
      have huniq : ∀ {y'}, rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y' → y' = y :=
        fun hy' => Option.some.inj (hy'.symm.trans ho.row.rr)
      by_cases hc : ((recordRows MI s)[i.val]'hil).class = cls
      · have hout : (b && (¬ inner)) = true ↔
            Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.AtOrBelow (orgOf MI s
              ((recordRows MI s)[i.val]'hil).zone.val) n := by
          rw [← hbv, ← hinv]; simp
        by_cases hm : (b && (¬ inner)) = true
        · have outer := DnsEffect.Responder.Store.DataBelow.Outer.mk ho.record hc hoc hz.read hin hb hm
          have hkind : ((((recordRows MI s)[i.val]'hil).kind = responder.store.NS) ||
              ((((recordRows MI s)[i.val]'hil).kind = responder.store.DS) && b1)) = true ↔
              ((recordRows MI s)[i.val]'hil).kind = responder.store.NS ∨
                (((recordRows MI s)[i.val]'hil).kind = responder.store.DS ∧ Dns.Name.Equiv y.name n) := by
            rw [← ho.equiv]; simp
          by_cases hk : (((recordRows MI s)[i.val]'hil).kind = responder.store.NS) ||
              ((((recordRows MI s)[i.val]'hil).kind = responder.store.DS) && b1)
          · refine .next (goes := .cut outer ho.owned hk) (fails := ?_)
            rintro ⟨y', hm'⟩
            obtain rfl := huniq hm'.rr
            exact hm'.hit.2.2 (hkind.mp hk)
          · exact .found (holds := ⟨y, { lt := hil, rr := ho.row.rr,
                                         hit := ⟨hc, hout.mp hm, fun h => hk (hkind.mpr h)⟩ }⟩)
              (v := true) (stops := ⟨rfl, .mk outer ho.owned hk⟩) (ne := by simp)
        · refine .next (goes := .notOuter (.mk ho.record hc hoc hz.read hin hb
            (Bool.eq_false_iff.mpr hm))) (fails := ?_)
          rintro ⟨y', hm'⟩
          obtain rfl := huniq hm'.rr
          exact hm (hout.mpr hm'.hit.2.1)
      · exact .next (goes := .other ho.record hc) (fails := fun ⟨_, hm'⟩ => hc hm'.hit.1))
  exact ⟨b, (DnsEffect.Responder.Store.data_below_effect MI s x cls b).mpr hs, hiff⟩

/-- `data_below` answering false: a zone whose origin is not at or below the
name holds only NS RRs there, and DS RRs at the name itself. -/
theorem data_below_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (cls : U16) (n : Dns.Name) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [])
    (h : responder.store.Server.data_below MI s x cls = ok false) :
    ∀ j, j < (zoneRows MI s).length → ∀ a ∈ zoneRRs MI s j, a.rclass = fin16 cls →
      Dns.Name.AtOrBelow a.name n → ¬ Dns.Name.AtOrBelow (orgOf MI s j) n →
      a.type.val = Dns.RRType.ns ∨ (a.type.val = 43 ∧ Dns.Name.Equiv a.name n) := by
  obtain ⟨b, run, hiff⟩ := data_below_rows MI hlaw hg x cls n hv hx
  obtain rfl : b = false := DnsEffect.Lib.ok_inj (run.symm.trans h)
  intro j _ a ha hc hab hne
  obtain ⟨r, hr, rfl, hra⟩ := (mem_zoneRRs MI s j a).mp ha
  obtain ⟨hat, hac, -⟩ := rrOf_fields hra
  by_contra hno
  refine absurd (hiff.mpr ⟨r, lt_records MI hg hr, a, { lt := hr, rr := hra, hit := ⟨fin16_inj
    (hac.symm.trans hc), ⟨hab, hne⟩, fun hk => hno ?_⟩ }⟩) Bool.false_ne_true
  rw [hat, fin16_val]
  exact hk.imp (fun h => by rw [h, NS_val]; rfl) fun h => ⟨by rw [h.1, DS_val], h.2⟩

/-- `zone_place_ok` finds whether the closest zone is at the new origin. -/
theorem place_apex (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) {origin : Slice U8} {on : Dns.Name} (hv : on.Valid) (hx : wireOf origin.val = on.flat) {p : Usize}
    (inUse : p.val < (zoneRows MI s).length) {same : Bool} (outer : DnsEffect.Responder.Store.ZonePlaceOk.Outer MI s origin p same) :
    same = true ↔ Dns.Name.Equiv (orgOf MI s p.val) on := by
  obtain ⟨octets, read, apex⟩ := outer
  obtain ⟨_, octets', isOctets⟩ := octets_ok MI hlaw s
  obtain rfl := DnsEffect.Lib.ok_inj (octets'.symm.trans octets)
  obtain ⟨_, zone⟩ := zone_origin MI hlaw hg p inUse
  obtain rfl := DnsEffect.Lib.ok_inj (zone.read.symm.trans read)
  obtain ⟨_, run, is⟩ := DnsEngineNames.zones_same_name_rfc _ origin _ 0#usize _ on _ [] zone.origin.1 hv
    (drop_of_nameAt _ isOctets zone.origin) (by simpa [wireOf] using hx)
  rwa [DnsEffect.Lib.ok_inj (run.symm.trans apex)] at is

/-- `zone_place_ok` accepting: the origin is a place for a new zone inside the
zone it answers. -/
theorem zone_place_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (hc : Cuts MI s)
    (origin : Slice U8) (cls : U16) (on : Dns.Name) (hv : Dns.Name.Valid on) (hx : wireOf origin.val = on.flat)
    (outer : Option Usize) (h : responder.store.Server.zone_place_ok MI s origin cls = ok (.Ok outer)) :
    Place (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) (cutsAt MI s) (fin16 cls) on
      (outer.map UScalar.val) := by
  have hx0 : (origin.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      on.flat ++ [] := by simpa [wireOf] using hx
  have hB := base_of MI hg
  match (DnsEffect.Responder.Store.zone_place_ok_effect MI s origin cls _).mp h with
  | .topClear (best := best) (data := data) .. =>
    have hno := (best_zone_max MI hlaw hg origin 0#usize on [] hv hx0 cls none best).2 rfl
    refine { around := fun _ h => nomatch h
             fresh := fun j hj hc he => hno j hj hc (below_eqv (eqv_symm he))
             delegated := fun i hi hc h => absurd h (hno i hi hc)
             outer := fun j hj a ha hac hab hne => absurd ?_ (hno j hj ((hB.inZone j hj a ha).1.symm.trans hac)) }
    exact (below_total (hB.inZone j hj a ha).2 hab).resolve_left hne
  | .delegatedClear (p := p) (c := q) (best := best) (outer := outer) (cut := cut) (data := data) .. =>
    have hcz := (best_zone_max MI hlaw hg origin 0#usize on [] hv hx0 cls _ best).1 p rfl
    -- the closest zone is not at the origin, so no zone is
    have hpne : ¬ Dns.Name.Equiv (orgOf MI s p.val) on := mt (place_apex MI hlaw hg hv hx hcz.lt outer).mpr (by simp)
    -- its cut at or above the origin
    have hpcut : ∃ c ∈ cutsAt MI s p.val, Dns.Name.AtOrBelow on c := by
      obtain ⟨onp, honp⟩ := (hg.zoneRowsOk p.val hcz.lt).origin
      obtain ⟨hj, y, hcc⟩ := (cut_of_spec MI hlaw hg p (by rw [← zoneRows_length MI hg]; exact hcz.lt)
        origin 0#usize on [] hv hx0 onp hcz.lt honp _ cut q rfl).cand
      obtain ⟨c, hc, hyc⟩ := (cutsOf_source onp (zoneRRs MI s p.val)).cover y
        ((mem_zoneRRs MI s _ y).mpr ⟨q.val, hj, by rw [hcc.zone_eq], hcc.rr⟩)
        (by rw [(rrOf_fields hcc.rr).1, fin16_val, hcc.kind_ns, NS_val]; rfl) hcc.below_origin hcc.ne_origin
      rw [cutsAt_of MI s hcz.lt, orgOf_nameAt MI s hcz.lt honp]
      exact ⟨c, hc, below_tr hcc.above_name hyc⟩
    -- another zone around the origin is around `p`
    have hfar : ∀ i, i < (zoneRows MI s).length → clOf MI s i = fin16 cls → i ≠ p.val →
        Dns.Name.AtOrBelow on (orgOf MI s i) → Dns.Name.AtOrBelow (orgOf MI s p.val) (orgOf MI s i) := by
      intro i hi hci hip hoi
      refine (below_total hoi hcz.below).resolve_left fun hb => ?_
      exact hB.distinct i p.val hi hcz.lt hip (hci.trans hcz.cls_eq.symm)
        (below_of_length hb (hcz.most i hi hci hoi))
    refine { around := fun p' hp' => ?_, fresh := fun j hj hc he => ?_, delegated := fun i hi hci hoi => ?_,
             outer := fun j hj a ha hac hab hne => ?_ }
    · obtain rfl : p.val = p' := Option.some.inj hp'
      exact { lt := hcz.lt, cls_eq := hcz.cls_eq, below := hcz.below }
    · have hoj := below_eqv (eqv_symm he)
      have hl := hcz.most j hj hc hoj
      rw [DnsResponderNames.equiv_length he] at hl
      exact hpne (eqv_symm (below_of_length hcz.below hl))
    · by_cases hip : i = p.val
      · rw [hip]; exact hpcut
      · obtain ⟨c, hcm, hpc⟩ := hc.nested i p.val hi hcz.lt hip (hci.trans hcz.cls_eq.symm)
          (hfar i hi hci hip hoi)
        exact ⟨c, hcm, below_tr hcz.below hpc⟩
    · obtain ⟨hcj, haj⟩ := hB.inZone j hj a ha
      rcases data_below_spec MI hlaw hg origin cls on hv hx0 data j hj a ha hac hab hne with hns | ⟨hds, he⟩
      · by_cases he : Dns.Name.Equiv a.name on
        · exact Or.inl ⟨Or.inl hns, he⟩
        refine Or.inr ⟨hns, congrArg some ?_, hab, he⟩
        -- a zone further out holds nothing strictly inside `p`
        by_contra hpj
        have hcj' := hcj.symm.trans hac
        have hpo := hfar j hj hcj' (Ne.symm hpj) ((below_total haj hab).resolve_left hne)
        have ha' := (hc.share.owned j p.val hj hcz.lt (Ne.symm hpj) (hcj'.trans hcz.cls_eq.symm) hpo a ha
          (below_tr hab hcz.below)).1
        exact he (below_anti hab (below_cg (eqv_rf _) (eqv_symm ha') hcz.below))
      · exact Or.inl ⟨Or.inr hds, he⟩

end DnsResponderStore
