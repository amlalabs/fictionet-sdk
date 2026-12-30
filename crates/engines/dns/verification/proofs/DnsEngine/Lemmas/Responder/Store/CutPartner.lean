import DnsEngine.Lemmas.Responder.Store.Shared
import DnsEngine.Effect.Responder.Store.BestZone
import DnsEngine.Effect.Responder.Store.CutPartner
import DnsEngine.Effect.Responder.Store.DelegationData

/-! # Where `cut_partner` puts a record

`cut_partner` looks for the zone closest above the owner of a record (`ClosestZone`), and for the zone that delegates it (`delegating`).
`cut_partner_ok` says in which zones it puts a record that it takes (`PartnerOut`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Zone row `zr` of zone `i`, with the CLASS and origin the view gives it. -/
structure ZoneView (s : responder.Server M Z R B O S X) (i : Usize) (zr : responder.ZoneRow) : Prop where
  read : responder.store.Server.zone MI s i = ok zr
  cls : clOf MI s i.val = fin16 zr.class
  origin : NameAt (octetsOf MI s) s.octets_len.val zr.origin.val zr.origin_len.val (orgOf MI s i.val)

theorem zone_origin (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (i : Usize)
    (hi : i.val < (zoneRows MI s).length) : ∃ zr, ZoneView MI s i zr := by
  obtain ⟨hil, hz⟩ := zone_view MI hlaw hg i (by rw [← zoneRows_length MI hg]; exact hi)
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk i.val hil).origin
  exact ⟨_, { read := hz, cls := clOf_eq MI s hil, origin := by rw [orgOf_nameAt MI s hil hon]; exact hon }⟩

/-- Zone `b` is of the CLASS with the name at or below its origin, of `l`
labels, the most of every such zone below index `i`. -/
structure BestSoFar (s : responder.Server M Z R B O S X) (n : Dns.Name) (cls : U16) (i l b : Nat) : Prop where
  lt : b < (zoneRows MI s).length
  cls_eq : clOf MI s b = fin16 cls
  below : Dns.Name.AtOrBelow n (orgOf MI s b)
  labels : l = (orgOf MI s b).length
  most : ∀ j, j < i → j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
    Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ l

/-- Zone `b` is of the CLASS with the name at or below its origin, and has the
most labels of every such zone. -/
structure ClosestZone (s : responder.Server M Z R B O S X) (n : Dns.Name) (cls : U16) (b : Nat) : Prop where
  lt : b < (zoneRows MI s).length
  cls_eq : clOf MI s b = fin16 cls
  below : Dns.Name.AtOrBelow n (orgOf MI s b)
  most : ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
    Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ (orgOf MI s b).length

/-- The walk of `best_zone`: the zone it returns is of the CLASS with the name
at or below its origin, and has the most labels of every such zone; none, no
zone of the CLASS has the name at or below its origin. -/
theorem best_zone_walk (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) (cls : U16)
    {i : Usize} {acc : DnsEffect.Responder.Store.BestZone.Acc} {r : Option Usize}
    (hw : DnsEffect.Responder.Store.BestZone MI s x a cls i acc r) :
    (∀ b, acc.best = some b → BestSoFar MI s n cls i.val acc.labels.val b.val) →
    (acc.best = none → ∀ j, j < i.val → j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
      ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) →
    (∀ b, r = some b → ClosestZone MI s n cls b.val) ∧
    (r = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
      ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) := by
  have hlen := zoneRows_length MI hg
  match hw with
  | DnsEffect.Responder.Store.Fold.done (ge := ge) =>
    intro hs hn
    refine ⟨fun b hb => ?_, fun hb j hj hc hbl => hn hb j (by omega) hj hc hbl⟩
    have hb' := hs b hb
    refine { lt := hb'.lt, cls_eq := hb'.cls_eq, below := hb'.below, most := fun j hj hc hbl => ?_ }
    rw [← hb'.labels]
    exact hb'.most j (by omega) hj hc hbl
  | DnsEffect.Responder.Store.Fold.next (i1 := i1) (acc' := acc') (lt := lt) (move := move) (succ := succ)
      (rest := hrest) =>
    have ih := best_zone_walk hlaw hg x a n rest hv hx cls hrest
    intro hs hn
    obtain ⟨hil, hzr⟩ := zone_view MI hlaw hg i lt
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    obtain ⟨on, hon⟩ := (hg.zoneRowsOk i.val hil).origin
    have hoi : orgOf MI s i.val = on := orgOf_nameAt MI s hil hon
    have hci : clOf MI s i.val = fin16 ((zoneRows MI s)[i.val]'hil).class := clOf_eq MI s hil
    -- zone `i` is not taken: the state goes on
    have hskip : (¬ (clOf MI s i.val = fin16 cls ∧ Dns.Name.AtOrBelow n on) ∨
          (acc.best ≠ none ∧ on.length ≤ acc.labels.val)) → acc' = acc →
        (∀ b, r = some b → ClosestZone MI s n cls b.val) ∧
        (r = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) := by
      intro hnc e
      subst e
      refine ih (fun b hb => ?_) (fun hb j hj hjl hc hbl => ?_)
      · have hb' := hs b hb
        refine { lt := hb'.lt, cls_eq := hb'.cls_eq, below := hb'.below, labels := hb'.labels,
                 most := fun j hj hjl hc hbl => ?_ }
        by_cases hji : j = i.val
        · rw [hji] at hc hbl
          rcases hnc with hnc | ⟨-, hle⟩
          · rw [hoi] at hbl; exact (hnc ⟨hc, hbl⟩).elim
          · have : (orgOf MI s j).length = on.length := by rw [hji, hoi]
            omega
        · exact hb'.most j (by omega) hjl hc hbl
      · by_cases hji : j = i.val
        · rw [hji] at hc hbl
          rcases hnc with hnc | ⟨hne, -⟩
          · rw [hoi] at hbl; exact hnc ⟨hc, hbl⟩
          · exact hne hb
        · exact hn hb j (by omega) hjl hc hbl
    -- what the tests of zone `i` read
    have hbelow_of : ∀ {z : responder.ZoneRow} {o : Slice U8} {bb : Bool},
        responder.store.Server.zone MI s i = ok z → responder.store.Server.octets MI s = ok o →
        zones.below x a o z.origin = ok bb → (bb = true ↔ Dns.Name.AtOrBelow n on) := by
      intro z o bb hz ho hb
      rw [hzr, ok.injEq] at hz
      subst hz
      rw [hoc, ok.injEq] at ho
      subst ho
      obtain ⟨bb2, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n on rest _ hv hon.1 hx
        (drop_of_nameAt oc hov hon)
      rw [hbb, ok.injEq] at hb
      subst hb
      exact hbbv
    have hlabels_of : ∀ {z : responder.ZoneRow} {o : Slice U8} {l : Usize},
        responder.store.Server.zone MI s i = ok z → responder.store.Server.octets MI s = ok o →
        zones.labels o z.origin = ok l → l.val = on.length := by
      intro z o l hz ho hl
      rw [hzr, ok.injEq] at hz
      subst hz
      rw [hoc, ok.injEq] at ho
      subst ho
      obtain ⟨lab, hlb, hlbv⟩ := DnsEngineNames.zones_labels_rfc oc _ on _ hon.1
        (drop_of_nameAt oc hov hon)
      rw [hlb, ok.injEq] at hl
      subst hl
      exact hlbv
    match move with
    | .otherClass (read := read) (cls := hcl) .. =>
      rw [hzr, ok.injEq] at read
      subst read
      exact hskip (Or.inl (fun ⟨hc, _⟩ => hcl (by rw [hci] at hc; exact fin16_inj hc))) rfl
    | .notBelow (read := read) (octets := octets) (below := below) .. =>
      refine hskip (Or.inl (fun ⟨_, hb⟩ => ?_)) rfl
      have := (hbelow_of read octets below).mpr hb
      cases this
    | .worse (l := l) (read := read) (octets := octets) (labels := labels) (notBetter := notBetter) .. =>
      have hlv := hlabels_of read octets labels
      cases hb0 : acc.best with
      | none => simp [DnsEffect.Responder.Store.BestZone.better, hb0] at notBetter
      | some b0 =>
        simp only [DnsEffect.Responder.Store.BestZone.better, hb0, decide_eq_false_iff_not] at notBetter
        have hle : l.val ≤ acc.labels.val := by
          simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at notBetter; exact notBetter
        exact hskip (Or.inr ⟨by simp [hb0], by omega⟩) rfl
    | .better (l := l) (read := read) (cls := hcl) (octets := octets) (below := below) (labels := labels)
        (isBetter := isBetter) .. =>
      have hlv := hlabels_of read octets labels
      have hbelow : Dns.Name.AtOrBelow n on := (hbelow_of read octets below).mp rfl
      rw [hzr, ok.injEq] at read
      subst read
      have hcf : clOf MI s i.val = fin16 cls := by rw [hci, hcl]
      refine ih (fun b hb' => ?_) (fun hb' => by simp at hb')
      simp only [Option.some.injEq] at hb'
      subst hb'
      dsimp only
      refine { lt := by rw [hlen]; exact lt, cls_eq := hcf, below := by rw [hoi]; exact hbelow,
               labels := by rw [hoi]; exact hlv, most := fun j hj hjl hcj hbj => ?_ }
      rw [hlv]
      by_cases hji : j = i.val
      · have : (orgOf MI s j).length = on.length := by rw [hji, hoi]
        omega
      · have hj' : j < i.val := by omega
        cases hb0 : acc.best with
        | none => exact absurd hbj (hn hb0 j hj' hjl hcj)
        | some b0 =>
          simp only [DnsEffect.Responder.Store.BestZone.better, hb0, decide_eq_true_eq] at isBetter
          have hlt0 : acc.labels.val < l.val := by
            simp only [gt_iff_lt, UScalar.lt_equiv] at isBetter; exact isBetter
          have := (hs b0 hb0).most j hj' hjl hcj hbj
          omega

/-- `best_zone`: the zone it returns is of the CLASS with the name at or below
its origin, and has the most labels of every such zone; none, no zone of the
CLASS has the name at or below its origin. -/
theorem best_zone_max (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) (cls : U16)
    (r : Option Usize) (h : responder.store.Server.best_zone MI s x a cls = ok r) :
    (∀ b, r = some b → ClosestZone MI s n cls b.val) ∧
    (r = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
      ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) :=
  best_zone_walk MI hlaw hg x a n rest hv hx cls
    ((DnsEffect.Responder.Store.best_zone_effect MI s x a cls r).mp h)
    (fun _ hb => by simp at hb) (fun _ j hj => by simp at hj)

/-- `delegating` naming no zone: no other zone holds an NS RR of the zone's
CLASS at its origin. -/
theorem delegating_none_rrs (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (h : responder.store.Server.delegating MI s zone = ok none) :
    ∀ j, j < (zoneRows MI s).length → j ≠ zone.val → ∀ b ∈ zoneRRs MI s j,
      b.type.val = Dns.RRType.ns → b.rclass = clOf MI s zone.val →
      ¬ Dns.Name.Equiv b.name (orgOf MI s zone.val) := by
  intro j _ hjz b hb hbt hbc hbe
  have hzl : zone.val < (zoneRows MI s).length := by rw [zoneRows_length MI hg]; exact hz
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
  obtain ⟨r, hr, hrz, hrb⟩ := (mem_zoneRRs MI s j b).mp hb
  obtain ⟨hbt', hbc', -⟩ := rrOf_fields hrb
  have hne : ((recordRows MI s)[r]'hr).zone ≠ zone := by
    intro he; apply hjz; rw [← hrz, he]
  have hk : ((recordRows MI s)[r]'hr).kind = responder.store.NS := by
    rw [UScalar.eq_equiv, NS_val]; rw [hbt', fin16_val] at hbt; exact hbt
  have hc : ((recordRows MI s)[r]'hr).class = ((zoneRows MI s)[zone.val]'hzl).class := by
    apply fin16_inj; rw [← hbc', hbc, clOf_eq MI s hzl]
  exact (delegating_cases MI hlaw hg zone hz none h).2 rfl hzl r hr b on hrb hne hk hc hon
    (by rw [← orgOf_nameAt MI s hzl hon]; exact hbe)

/-- An NS RR of `rs` owned by `n`. -/
structure NsOwned (rs : List Dns.RR) (n : Dns.Name) (y : Dns.RR) : Prop where
  mem : y ∈ rs
  ns : y.type.val = Dns.RRType.ns
  owner : Dns.Name.Equiv y.name n

/-- `delegating` naming a zone: it is another of the CLASS, and holds an NS RR at the zone's origin. -/
theorem delegating_some_rrs (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) {outer : Usize} (h : responder.store.Server.delegating MI s zone = ok (some outer)) :
    outer.val < (zoneRows MI s).length ∧ outer.val ≠ zone.val ∧ clOf MI s outer.val = clOf MI s zone.val ∧
      ∃ y, NsOwned (zoneRRs MI s outer.val) (orgOf MI s zone.val) y := by
  obtain ⟨hzl, j, hj, y, origin, reads, rfl, ne, isNs, cls, view, owner⟩ := delegating_spec MI hlaw hg zone hz _ h outer rfl
  obtain ⟨lt, cls'⟩ := zone_of_row MI hg hj
  exact ⟨lt, fun same => ne (UScalar.eq_of_val_eq same), by rw [clOf_eq MI s lt, clOf_eq MI s hzl, cls', cls], y,
    { mem := (mem_zoneRRs MI s _ y).mpr ⟨j, hj, rfl, reads⟩
      ns := by rw [(rrOf_fields reads).1, fin16_val, isNs, NS_val]; rfl
      owner := by rw [orgOf_nameAt MI s hzl view]; exact owner }⟩

/-- The zone `b` a DS RR of zone `Z` owned by `n` is at the origin of: of
`Z`'s CLASS, its origin `n`, and `Z` holds NS RRs owned by `n`. -/
@[mk_iff dsParent_iff]
structure DsParent (s : responder.Server M Z R B O S X) (Z : Nat) (n : Dns.Name) (b : Nat) : Prop where
  lt : b < (zoneRows MI s).length
  ne_zone : b ≠ Z
  class_eq : clOf MI s b = clOf MI s Z
  origin_equiv : Dns.Name.Equiv n (orgOf MI s b)
  ns : ∃ y, NsOwned (zoneRRs MI s Z) n y

/-- An NS RR of zone `Z` owned by `n` that zone `other` holds too: at the
origin of one of them, which the other holds NS RRs at. -/
structure PartnerPair (s : responder.Server M Z R B O S X) (Z : Nat) (n : Dns.Name) (kind : U16)
    (other : Usize) : Prop where
  kind_ns : kind = responder.store.NS
  other_lt : other.val < (zoneRows MI s).length
  ne_zone : other.val ≠ Z
  class_eq : clOf MI s other.val = clOf MI s Z
  place : (Dns.Name.Equiv n (orgOf MI s Z) ∧ ∃ y, NsOwned (zoneRRs MI s other.val) n y) ∨
    (Dns.Name.Equiv n (orgOf MI s other.val) ∧ ∃ y, NsOwned (zoneRRs MI s Z) n y)

/-- Where `cut_partner` puts a record of zone `Z` owned by `n` of TYPE
`kind`: in `Z` only, as `Z`'s own (the zone of the CLASS closest above the
owner, and not an NS RR at `Z`'s origin another zone also holds); in `Z`
only, a DS RR at the origin of a zone `Z` delegates; or in `Z` and the zone
it names, an NS RR at the origin of one of them, which the other holds NS
RRs at. -/
def PartnerOut (s : responder.Server M Z R B O S X) (Z : Nat) (n : Dns.Name) (kind : U16) :
    Option Usize → Prop
  | none =>
    ((∀ j, j < (zoneRows MI s).length → clOf MI s j = clOf MI s Z → Dns.Name.AtOrBelow n (orgOf MI s j) →
        Dns.Name.AtOrBelow (orgOf MI s j) (orgOf MI s Z) → Dns.Name.Equiv (orgOf MI s j) (orgOf MI s Z)) ∧
      (kind = responder.store.NS → Dns.Name.Equiv n (orgOf MI s Z) → ∀ j, j < (zoneRows MI s).length →
        j ≠ Z → ∀ b ∈ zoneRRs MI s j, b.type.val = Dns.RRType.ns → b.rclass = clOf MI s Z →
          ¬ Dns.Name.Equiv b.name (orgOf MI s Z))) ∨
    (kind = responder.store.DS ∧ ∃ b, DsParent MI s Z n b)
  | some other => PartnerPair MI s Z n kind other

/-- What `cut_partner` reads of the closest zone above the owner: it is one of the CLASS, and whether the owner is its origin. -/
theorem closest_found (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) {zone : Usize}
    (hz : zone.val < (zoneRows MI s).length) {owner : Slice U8} {n : Dns.Name} (hv : n.Valid) (hx : wireOf owner.val = n.flat)
    {zr : responder.ZoneRow} {best : Usize} {o : Slice U8} (found : DnsEffect.Responder.Store.CutPartner.Found MI s zone owner zr best o) :
    clOf MI s best.val = clOf MI s zone.val ∧ ClosestZone MI s n zr.class best.val ∧
      ∀ {apex}, DnsEffect.Responder.Store.CutPartner.Inner MI s owner best o apex → (apex = true ↔ Dns.Name.Equiv n (orgOf MI s best.val)) := by
  have here : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by simpa [wireOf] using hx
  obtain ⟨read, closest, octets⟩ := found
  obtain ⟨_, view⟩ := zone_origin MI hlaw hg zone hz
  obtain rfl := DnsEffect.Lib.ok_inj (view.read.symm.trans read)
  have closest := (best_zone_max MI hlaw hg owner 0#usize n [] hv here _ _ closest).1 best rfl
  refine ⟨closest.cls_eq.trans view.cls.symm, closest, fun ⟨read, test⟩ => ?_⟩
  obtain ⟨_, view⟩ := zone_origin MI hlaw hg best closest.lt
  obtain rfl := DnsEffect.Lib.ok_inj (view.read.symm.trans read)
  obtain ⟨_, octets', isOctets⟩ := octets_ok MI hlaw s
  obtain rfl := DnsEffect.Lib.ok_inj (octets'.symm.trans octets)
  obtain ⟨_, run, same⟩ := DnsEngineNames.zones_same_name_rfc _ owner _ 0#usize _ n _ _ view.origin.1 hv
    (drop_of_nameAt _ isOctets view.origin) here
  obtain rfl := DnsEffect.Lib.ok_inj (run.symm.trans test)
  exact same.trans ⟨eqv_symm, eqv_symm⟩

/-- `cut_partner` accepting: `PartnerOut`. -/
theorem cut_partner_ok (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (owner : Slice U8) (kind : U16) (n : Dns.Name)
    (hv : Dns.Name.Valid n) (hx : wireOf owner.val = n.flat) (o : Option Usize)
    (h : responder.store.Server.cut_partner MI s zone owner kind = ok (.Ok o)) :
    PartnerOut MI s zone.val n kind o := by
  have hzl : zone.val < (zoneRows MI s).length := by rw [zoneRows_length MI hg]; exact hz
  -- the zone itself is the closest above the owner
  have own {zr : responder.ZoneRow} (cls : clOf MI s zone.val = fin16 zr.class) (closest : ClosestZone MI s n zr.class zone.val) (j : Nat)
      (hj : j < (zoneRows MI s).length) (same : clOf MI s j = clOf MI s zone.val) (above : Dns.Name.AtOrBelow n (orgOf MI s j))
      (below : Dns.Name.AtOrBelow (orgOf MI s j) (orgOf MI s zone.val)) : Dns.Name.Equiv (orgOf MI s j) (orgOf MI s zone.val) :=
    DnsResponderStoreShare.below_of_length below (closest.most j hj (same.trans cls) above)
  cases (DnsEffect.Responder.Store.cut_partner_effect MI s zone owner kind _).mp h with
  | @delegated _ best _ _ _ found other inner delegates isZone place =>
    subst isZone
    obtain ⟨cls, closest, apex⟩ := closest_found MI hlaw hg hzl hv hx found
    have origin := (apex inner).mp rfl
    obtain ⟨-, ne, -, y, held⟩ := delegating_some_rrs MI hlaw hg best (zoneRows_length MI hg ▸ closest.lt) delegates
    have held := { held with owner := eqv_trans held.owner (eqv_symm origin) : NsOwned _ n y }
    rw [DnsEffect.Responder.Store.delegation_data_eq, ok.injEq, DnsEffect.Responder.Store.delegationData] at place
    split_ifs at place with isNs isDs <;> cases place
    · exact { kind_ns := isNs, other_lt := closest.lt, ne_zone := ne.symm, class_eq := cls, place := .inr ⟨origin, y, held⟩ }
    · exact .inr ⟨isDs, best.val, { lt := closest.lt, ne_zone := ne.symm, class_eq := cls, origin_equiv := origin, ns := ⟨y, held⟩ }⟩
  | @apexNs _ best _ _ _ found same test ns delegates =>
    obtain rfl := UScalar.eq_of_val_eq (show best.val = zone.val by simpa using same)
    obtain ⟨cls, closest, apex⟩ := closest_found MI hlaw hg hzl hv hx found
    obtain ⟨read, -, -⟩ := found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ns
    have origin := (apex (.mk read test)).mp ns.2
    cases o with
    | none => exact .inl ⟨own closest.cls_eq closest, fun _ _ => delegating_none_rrs MI hlaw hg best hz delegates⟩
    | some other =>
      obtain ⟨lt, ne, cls, y, held⟩ := delegating_some_rrs MI hlaw hg best hz delegates
      exact { kind_ns := ns.1, other_lt := lt, ne_zone := ne, class_eq := cls
              place := .inl ⟨origin, y, { held with owner := eqv_trans held.owner (eqv_symm origin) }⟩ }
  | @own _ best _ _ found same test notNs =>
    obtain rfl := UScalar.eq_of_val_eq (show best.val = zone.val by simpa using same)
    obtain ⟨cls, closest, apex⟩ := closest_found MI hlaw hg hzl hv hx found
    obtain ⟨read, -, -⟩ := found
    exact .inl ⟨own closest.cls_eq closest, fun isNs origin => absurd (by simp [isNs, (apex (.mk read test)).mpr origin]) notNs⟩

end DnsResponderStore
