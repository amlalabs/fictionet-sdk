import DnsEngine.Lemmas.Responder.Store.ZonePlace
import DnsEngine.Effect.Responder.Store.DirectlyInside
import DnsEngine.Effect.Responder.Store.SharesCut
import DnsEngine.Effect.Responder.Store.CutRows

/-! # The rows a new zone takes a copy of

`CutMatch` is the row test of `Server::shares_cut` (`shares_cut_spec`): an NS
row of the CLASS that the new zone, inside zone `outer` if any, takes a copy of
(`DnsResponderStoreShare.SharesCut`). `cutsTo` lists the rows below a bound
that meet it, and `cut_rows` answers how many there are (`cut_rows_spec`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun
open DnsResponderStoreShare (StrictlyBelow DirectlyInside InnerCut SharesCut)

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `j` of `s` is an NS row of CLASS `cls` that a new zone at `on` inside
zone `outer` takes a copy of. -/
def CutMatch (s : responder.Server M Z R B O S X) (cls : U16) (outer : Option Usize) (on : Dns.Name)
    (j : Nat) : Prop :=
  ∃ y, RowHit MI s (fun r y => r.kind = responder.store.NS ∧ r.class = cls ∧
    SharesCut (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) (fin16 cls) on
      (outer.map UScalar.val) r.zone.val y.name) j y

/-- `Free` of row `i`, whose RR is `y`: zone `outer`, if any, holds no NS RR
owned as `y` is. -/
theorem free_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    {row : responder.RecordRow} {y : Dns.RR}
    (hy : NameAt (octetsOf MI s) s.octets_len.val row.owner.val row.owner_len.val y.name)
    {outer : Option Usize} {v : Bool} (h : DnsEffect.Responder.Store.SharesCut.Free MI s row outer v) :
    v = true ↔ ∀ p, outer.map UScalar.val = some p → ∀ a ∈ zoneRRs MI s p,
      a.type.val = Dns.RRType.ns → ¬ Dns.Name.Equiv a.name y.name := by
  cases h with
  | noOuter => simp
  | @outer p o r ho hr =>
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    rw [hoc, ok.injEq] at ho
    subst ho
    obtain ⟨r', hr', hiff⟩ := first_at_spec MI hlaw hg p oc row.owner (some responder.store.NS) y.name _ hy.1
      (drop_of_nameAt oc hov hy)
    rw [hr, ok.injEq] at hr'
    subst hr'
    have hnone : core.option.Option.is_none r = true ↔ r = none := by cases r <;> simp
    rw [hnone, hiff]
    constructor
    · intro hall p' hp' a ha hat
      obtain rfl : p.val = p' := Option.some.inj hp'
      obtain ⟨j, hj, hz, hja⟩ := (mem_zoneRRs MI s _ a).mp ha
      refine hall j hj a hja (UScalar.eq_of_val_eq hz) fun kk hkk => ?_
      obtain rfl := Option.some.inj hkk
      rw [(rrOf_fields hja).1, fin16_val] at hat
      rw [UScalar.eq_equiv, NS_val]; exact hat
    · intro hall j hj a hja hz hk
      exact hall p.val rfl a ((mem_zoneRRs MI s _ a).mpr ⟨j, hj, by rw [hz], hja⟩)
        (by rw [(rrOf_fields hja).1, fin16_val, hk _ rfl, NS_val]; rfl)

/-- `directly_inside`: `DirectlyInside` of zone `k`. -/
theorem directly_inside_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (k : Usize)
    (hk : k.val < (zoneRows MI s).length) (x : Slice U8) (cls : U16) (on : Dns.Name)
    (hv : Dns.Name.Valid on)
    (hx : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = on.flat ++ []) :
    ∃ b, responder.store.Server.directly_inside MI s k x cls = ok b ∧
      (b = true ↔ DirectlyInside (zoneRows MI s).length (orgOf MI s) (clOf MI s) (fin16 cls) on k.val) := by
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨zk, hzk⟩ := zone_origin MI hlaw hg k hk
  obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc oc x _ 0#usize _ on _ _
    hzk.origin.1 hv (drop_of_nameAt oc hov hzk.origin) hx
  cases b
  · refine ⟨false, (DnsEffect.Responder.Store.directly_inside_effect MI s k x cls false).mpr
      (.outside hoc hzk.read hb), ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => absurd (hbv.mpr h.inside) (by simp)
  obtain ⟨v, hs, hiff⟩ := DnsEffect.Responder.Store.Scan.build
    (go := DnsEffect.Responder.Store.DirectlyInside.Pass MI s x cls oc zk.origin)
    (hit := fun i v => v = false ∧
      DnsEffect.Responder.Store.DirectlyInside.Between MI s x cls oc zk.origin i) (miss := true)
    (fun j => clOf MI s j = fin16 cls ∧ StrictlyBelow (orgOf MI s j) on ∧
      StrictlyBelow (orgOf MI s k.val) (orgOf MI s j))
    (n := s.zones_len.val) (by scalar_tac)
    (by
      intro i hi
      obtain ⟨zi, hzi⟩ := zone_origin MI hlaw hg i (by rw [zoneRows_length MI hg]; exact hi)
      obtain ⟨b1, hb1, hb1v⟩ := DnsResponderNames.strictly_below_rfc oc x _ 0#usize _ on _ _
        hzi.origin.1 hv (drop_of_nameAt oc hov hzi.origin) hx
      obtain ⟨b2, hb2, hb2v⟩ := DnsResponderNames.strictly_below_rfc oc oc _ _ _ _ _ _
        hzk.origin.1 hzi.origin.1 (drop_of_nameAt oc hov hzk.origin) (drop_of_nameAt oc hov hzi.origin)
      by_cases hc : zi.class = cls
      · have hci : clOf MI s i.val = fin16 cls := by rw [hzi.cls, hc]
        by_cases hm : (b1 && b2) = true
        · rw [Bool.and_eq_true] at hm
          rw [hm.1] at hb1
          rw [hm.2] at hb2
          exact .found ⟨hci, hb1v.mp hm.1, hb2v.mp hm.2⟩ false ⟨rfl, .mk hzi.read hc hb1 hb2⟩ (by simp)
        · refine .next ?_ (.apart hzi.read hc hb1 hb2 hm)
          exact fun ⟨_, h1, h2⟩ => hm (by rw [hb1v.mpr h1, hb2v.mpr h2]; rfl)
      · exact .next (fun h => hc (fin16_inj (hzi.cls.symm.trans h.1))) (.other hzi.read hc))
    s.zones_len.val 0#usize (by simp)
  refine ⟨v, (DnsEffect.Responder.Store.directly_inside_effect MI s k x cls v).mpr
    (.inside hoc hzk.read hb hs), hiff.trans ?_⟩
  rw [← zoneRows_length MI hg]
  exact ⟨fun h => ⟨hbv.mp rfl, fun i hi hc h1 h2 => h i (Nat.zero_le _) hi ⟨hc, h1, h2⟩⟩,
    fun h i _ hi ⟨hc, h1, h2⟩ => h.nearest i hi hc h1 h2⟩

/-- `shares_cut`: `CutMatch` of row `i`. -/
theorem shares_cut_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (i : Usize)
    (hi : i.val < s.records_len.val) (x : Slice U8) (cls : U16) (on : Dns.Name) (hv : Dns.Name.Valid on)
    (hx : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = on.flat ++ [])
    (outer : Option Usize) (b : Bool) (h : responder.store.Server.shares_cut MI s i x cls outer = ok b) :
    b = true ↔ CutMatch MI s cls outer on i.val := by
  obtain ⟨hil, y, b1, ho⟩ := owned_by_row MI hlaw hg i hi x 0#usize on [] hv hx
  have huniq : ∀ {y'}, rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y' → y' = y :=
    fun hy' => Option.some.inj (hy'.symm.trans ho.row.rr)
  have hread : ∀ {row}, responder.store.Server.record MI s i = ok row →
      row = (recordRows MI s)[i.val]'hil := fun hr => by
    rw [ho.record, ok.injEq] at hr; exact hr.symm
  -- the row's zone and whether its origin owns it
  have hapex : ∀ {row a}, DnsEffect.Responder.Store.SharesCut.Apex MI s i x cls row a →
      row = (recordRows MI s)[i.val]'hil ∧ row.kind = responder.store.NS ∧ row.class = cls ∧
        ¬ Dns.Name.Equiv y.name on ∧ (a = true ↔ Dns.Name.Equiv y.name (orgOf MI s row.zone.val)) := by
    rintro row a ⟨hr, hc, hno, hoc, hz, hsame⟩
    obtain rfl := hread hr
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hc
    rw [ho.owned, ok.injEq] at hno
    obtain ⟨oc, hoc', hov⟩ := octets_ok MI hlaw s
    obtain ⟨zr, hzv⟩ := zone_origin MI hlaw hg _ (zone_of_row MI hg hil).1
    rw [hoc', ok.injEq] at hoc
    rw [hzv.read, ok.injEq] at hz
    rw [← hoc, ← hz] at hsame
    obtain ⟨sn, hsn, hsnv⟩ := DnsEngineNames.zones_same_name_rfc oc oc _ _ y.name _ _ _
      ho.row.owner.1 hzv.origin.1 (drop_of_nameAt oc hov ho.row.owner) (drop_of_nameAt oc hov hzv.origin)
    rw [hsame, ok.injEq] at hsn
    exact ⟨rfl, hc.1, hc.2, fun he => absurd (ho.equiv.mpr he) (by rw [hno]; simp), hsn ▸ hsnv⟩
  match (DnsEffect.Responder.Store.shares_cut_effect MI s i x cls outer b).mp h with
  | .other (read := hr) (cond := hc) =>
    obtain rfl := hread hr
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨y', hm⟩
    simp [hm.hit.1, hm.hit.2.1] at hc
  | .owned (read := hr) (cond := hc) (owned := hb) =>
    obtain rfl := hread hr
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hc
    rw [ho.owned, ok.injEq] at hb
    simp only [true_iff]
    exact ⟨y, { lt := hil, rr := ho.row.rr, hit := ⟨hc.1, hc.2, Or.inl (ho.equiv.mp hb)⟩ }⟩
  | .elsewhere (apex := apex) =>
    obtain ⟨rfl, -, -, hne, ha⟩ := hapex apex
    simp only [Bool.false_eq_true, false_iff] at ha ⊢
    rintro ⟨y', hm⟩
    obtain rfl := huniq hm.rr
    exact hm.hit.2.2.elim hne fun h => ha h.apex
  | .notInside (apex := apex) (inside := inside) =>
    obtain ⟨rfl, -, -, hne, -⟩ := hapex apex
    obtain ⟨v, hd, hdv⟩ := directly_inside_spec MI hlaw hg _ (zone_of_row MI hg hil).1 x cls on hv hx
    rw [inside, ok.injEq] at hd
    subst hd
    simp only [Bool.false_eq_true, false_iff] at hdv ⊢
    rintro ⟨y', hm⟩
    obtain rfl := huniq hm.rr
    exact hm.hit.2.2.elim hne fun h => hdv h.inside
  | .inner (apex := apex) (inside := inside) (free := free) =>
    obtain ⟨rfl, hk, hc, hne, ha⟩ := hapex apex
    obtain ⟨v, hd, hdv⟩ := directly_inside_spec MI hlaw hg _ (zone_of_row MI hg hil).1 x cls on hv hx
    rw [inside, ok.injEq] at hd
    subst hd
    rw [free_spec MI hlaw hg ho.row.owner free]
    constructor
    · exact fun h => ⟨y, { lt := hil, rr := ho.row.rr, hit := ⟨hk, hc, Or.inr {
        apex := ha.mp rfl, inside := hdv.mp rfl, free := h }⟩ }⟩
    · rintro ⟨y', hm⟩
      obtain rfl := huniq hm.rr
      exact hm.hit.2.2.elim (absurd · hne) (·.free)

open Classical in
/-- The rows below `i` that meet `CutMatch`, in order. -/
noncomputable def cutsTo (s : responder.Server M Z R B O S X) (cls : U16) (outer : Option Usize)
    (on : Dns.Name) (i : Nat) :
    List Nat :=
  (List.range i).filter (CutMatch MI s cls outer on)

theorem mem_cutsTo {s : responder.Server M Z R B O S X} {cls : U16} {outer : Option Usize}
    {on : Dns.Name} {i j : Nat} :
    j ∈ cutsTo MI s cls outer on i ↔ j < i ∧ CutMatch MI s cls outer on j := by
  simp [cutsTo]

theorem cutsTo_succ_of {s : responder.Server M Z R B O S X} {cls : U16} {outer : Option Usize}
    {on : Dns.Name} {i : Nat}
    (h : CutMatch MI s cls outer on i) : cutsTo MI s cls outer on (i + 1) = cutsTo MI s cls outer on i ++ [i] := by
  simp [cutsTo, List.range_succ, h]

theorem cutsTo_succ_not {s : responder.Server M Z R B O S X} {cls : U16} {outer : Option Usize}
    {on : Dns.Name} {i : Nat}
    (h : ¬ CutMatch MI s cls outer on i) : cutsTo MI s cls outer on (i + 1) = cutsTo MI s cls outer on i := by
  simp [cutsTo, List.range_succ, h]

theorem cutsTo_length_le {s : responder.Server M Z R B O S X} {cls : U16} {outer : Option Usize}
    {on : Dns.Name} {i m : Nat}
    (h : i ≤ m) : (cutsTo MI s cls outer on i).length ≤ (cutsTo MI s cls outer on m).length :=
  ((List.range_sublist.mpr h).filter _).length_le

/-- `cut_rows` answers how many rows meet `CutMatch`. -/
theorem cut_rows_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (x : Slice U8) (cls : U16) (outer : Option Usize) (on : Dns.Name) (hv : Dns.Name.Valid on)
    (hx : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = on.flat ++ [])
    (r : Usize) (h : responder.store.Server.cut_rows MI s x cls outer = ok r) :
    r.val = (cutsTo MI s cls outer on s.records_len.val).length := by
  have walk : ∀ {i n r : Usize}, DnsEffect.Responder.Store.CutRows MI s x cls outer i n r →
      i.val ≤ s.records_len.val → n.val = (cutsTo MI s cls outer on i.val).length →
      r.val = (cutsTo MI s cls outer on s.records_len.val).length := by
    intro i n r hw
    induction hw with
    | done ge => intro hle hn; rw [show s.records_len.val = _ from Nat.le_antisymm ge hle]; exact hn
    | next lt move succ _ ih =>
      intro _ hn
      refine ih (by omega) ?_
      rw [succ]
      cases move with
      | pass shares =>
        rw [cutsTo_succ_not MI fun hm => absurd ((shares_cut_spec MI hlaw hg _ lt x cls on hv hx _ _ shares).mpr
          hm) (by simp)]
        exact hn
      | counted shares add =>
        rw [cutsTo_succ_of MI ((shares_cut_spec MI hlaw hg _ lt x cls on hv hx _ _ shares).mp rfl)]
        have := add_val add
        simp only [List.length_append, List.length_singleton]
        simp at this
        omega
  exact walk ((DnsEffect.Responder.Store.cut_rows_effect MI s x cls outer r).mp h) (by simp) (by simp [cutsTo])

/-- A store `t` with the zones, the rows and the octets of `s` and more zones,
none strictly below `on`, whose zone `outer` holds what it did: a row of `s`
meets `CutMatch` in one exactly when it does in the other. -/
theorem cutMatch_kept {s t : responder.Server M Z R B O S X} {cls : U16} {outer : Option Usize}
    {on : Dns.Name} (hlen : (zoneRows MI s).length ≤ (zoneRows MI t).length)
    (hview : ∀ k, k < (zoneRows MI s).length → orgOf MI t k = orgOf MI s k ∧ clOf MI t k = clOf MI s k)
    (hmore : ∀ k, (zoneRows MI s).length ≤ k → k < (zoneRows MI t).length →
      ¬ StrictlyBelow (orgOf MI t k) on)
    (hout : ∀ p, outer = some p → zoneRRs MI t p.val = zoneRRs MI s p.val)
    {j : Nat} (hj : j < (recordRows MI s).length) (hjt : j < (recordRows MI t).length)
    (hrow : (recordRows MI t)[j]'hjt = (recordRows MI s)[j]'hj)
    (hrr : rrOf (octetsOf MI t) ((recordRows MI s)[j]'hj) = rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj))
    (hz : ((recordRows MI s)[j]'hj).zone.val < (zoneRows MI s).length) :
    CutMatch MI t cls outer on j ↔ CutMatch MI s cls outer on j := by
  have hinside : DirectlyInside (zoneRows MI t).length (orgOf MI t) (clOf MI t) (fin16 cls) on
      ((recordRows MI s)[j]'hj).zone.val ↔
      DirectlyInside (zoneRows MI s).length (orgOf MI s) (clOf MI s) (fin16 cls) on
        ((recordRows MI s)[j]'hj).zone.val := by
    refine ⟨fun h => ⟨?_, fun i hi hc h1 => ?_⟩, fun h => ⟨?_, fun i hi hc h1 => ?_⟩⟩
    · rw [← (hview _ hz).1]; exact h.inside
    · rw [← (hview _ hz).1, ← (hview i hi).1]
      exact h.nearest i (by omega) (by rw [(hview i hi).2]; exact hc) (by rw [(hview i hi).1]; exact h1)
    · rw [(hview _ hz).1]; exact h.inside
    · by_cases his : i < (zoneRows MI s).length
      · rw [(hview _ hz).1, (hview i his).1]
        exact h.nearest i his (by rw [← (hview i his).2]; exact hc) (by rw [← (hview i his).1]; exact h1)
      · exact absurd h1 (hmore i (by omega) hi)
  have hshares : ∀ m, SharesCut (zoneRows MI t).length (orgOf MI t) (clOf MI t) (zoneRRs MI t) (fin16 cls)
      on (outer.map UScalar.val) ((recordRows MI s)[j]'hj).zone.val m ↔
      SharesCut (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) (fin16 cls) on
        (outer.map UScalar.val) ((recordRows MI s)[j]'hj).zone.val m := by
    intro m
    refine or_congr_right ⟨fun h => ⟨(hview _ hz).1 ▸ h.apex, hinside.mp h.inside, ?_⟩,
      fun h => ⟨(hview _ hz).1 ▸ h.apex, hinside.mpr h.inside, ?_⟩⟩ <;>
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
      have := h.free _ hp
      rw [hout q hq] at *
      exact this
  constructor
  · rintro ⟨y, hm⟩
    have h1 := hm.rr; have h2 := hm.hit
    rw [hrow, hrr] at h1
    rw [hrow, hshares] at h2
    exact ⟨y, { lt := hj, rr := h1, hit := h2 }⟩
  · rintro ⟨y, hm⟩
    exact ⟨y, { lt := hjt, rr := by rw [hrow, hrr]; exact hm.rr, hit := by rw [hrow, hshares]; exact hm.hit }⟩

end DnsResponderStore
