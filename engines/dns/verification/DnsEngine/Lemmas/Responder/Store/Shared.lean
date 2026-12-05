import DnsEngine.Lemmas.Responder.Store.Push
import DnsEngine.Lemmas.Responder.Store.Block
import DnsEngine.Effect.Responder.Store.BestZone
import DnsEngine.Effect.Responder.Store.CutPartner
import DnsEngine.Effect.Responder.Store.DelegationData

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## What two zones share, read from the store

`DnsResponderStoreShare` states the store's policy for data two zones share
over a view of the store; `orgOf`, `clOf`, `zoneRRs` and `cutsAt` are that
view. `Cuts` is the policy the store calls keep: `Share` (`rrsets`, `owned`
and the `MirrorV` fact the writes need) and `NestedV`. -/

section Shared

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

open DnsResponderStoreShare (Base Share OwnedV RRSetsV MirrorV NestedV)

theorem orgOf_eq (s : responder.Server M Z R B O S X) {k : Nat} (hk : k < (zoneRows MI s).length) :
    orgOf MI s k = (zoneOf MI s k (zoneRows MI s)[k]).1.origin := by
  simp only [orgOf, List.getElem?_eq_getElem hk]

theorem clOf_eq (s : responder.Server M Z R B O S X) {k : Nat} (hk : k < (zoneRows MI s).length) :
    clOf MI s k = fin16 (zoneRows MI s)[k].class := by
  simp only [clOf, List.getElem?_eq_getElem hk]

theorem cutsAt_eq (s : responder.Server M Z R B O S X) {k : Nat} (hk : k < (zoneRows MI s).length) :
    cutsAt MI s k = (zoneOf MI s k (zoneRows MI s)[k]).1.cuts := by
  simp only [cutsAt, List.getElem?_eq_getElem hk]

theorem cutsAt_of (s : responder.Server M Z R B O S X) {k : Nat} (hk : k < (zoneRows MI s).length) :
    cutsAt MI s k = cutsOf (orgOf MI s k) (zoneRRs MI s k) := by
  rw [cutsAt_eq MI s hk, orgOf_eq MI s hk]; rfl

theorem orgOf_nameAt (s : responder.Server M Z R B O S X) {k : Nat} (hk : k < (zoneRows MI s).length)
    {lim : Nat} {on : Dns.Name}
    (h : NameAt (octetsOf MI s) lim ((zoneRows MI s)[k]'hk).origin.val ((zoneRows MI s)[k]'hk).origin_len.val on) :
    orgOf MI s k = on := by
  rw [orgOf_eq MI s hk]; simp only [zoneOf, nameAt_of h]; rfl

/-- What every store state `StoreGoodW` holds gives the view. -/
theorem base_of {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) :
    Base (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) := by
  have hz : ∀ k (hk : k < (zoneRows MI s).length),
      RulesSans (zoneOf MI s k (zoneRows MI s)[k]).1 (fin16 (zoneRows MI s)[k].class) (zoneRRs MI s k) :=
    fun k hk => hg.zones _ (zoneOf_mem MI s k hk)
  refine ⟨fun k hk a ha => ?_, fun i j hi hj hij hc => ?_, fun k hk a ha hat => ?_, fun k hk => ?_⟩
  · rw [clOf_eq MI s hk, orgOf_eq MI s hk]
    exact (hz k hk).in_zone a ha
  · rw [orgOf_eq MI s hi, orgOf_eq MI s hj]
    rw [clOf_eq MI s hi, clOf_eq MI s hj] at hc
    exact hg.origins i j hi hj hij (fin16_inj hc)
  · rw [orgOf_eq MI s hk]
    have hs := (hz k hk).structure_sans
    obtain ⟨c, hc, he⟩ := hs.ds_at_cut a ha ((hz k hk).in_zone a ha).1 hat
    intro hae
    exact (hs.cuts_ok c hc).ne_origin (eqv_trans (eqv_symm he) hae)
  · rw [orgOf_eq MI s hk]
    obtain ⟨a, hsoa⟩ := (hz k hk).structure_sans.soa
    exact ⟨a, hsoa.mem, hsoa.owner, hsoa.type⟩

/-- The policy every store call keeps. -/
structure Cuts (s : responder.Server M Z R B O S X) : Prop where
  share : Share (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s)
  nested : NestedV (zoneRows MI s).length (orgOf MI s) (clOf MI s) (cutsAt MI s)
  nodup : ∀ z, z < (zoneRows MI s).length → (zoneRRs MI s z).Pairwise (fun a b => ¬ Dns.SameRR a b)

/-- `StoreGood` holds the policy: a zone holds every NS RR at its origin
another zone holds, since it holds its own apex NS RRs (`rrsets`). -/
theorem Cuts.of_good {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) : Cuts MI s := by
  refine { share := { rrsets := hg.rrsets, owned := hg.owned,
                      mirror := fun p j hp hj hjp b hb hbt hbc hbe => ?_ },
            nested := fun i j hi hj hij hc hji => ?_, nodup := hg.nodup }
  · obtain ⟨r, hns⟩ := apexNs_iff.mp ((zoneRules_iff _ _ _).mp (hg.zones _ (zoneOf_mem MI s p hp))).1
    have hr := hns.mem; have hre := hns.owner; have hrc := hns.rclass; have hrt := hns.type
    rw [orgOf_eq MI s hp] at hbe
    rw [clOf_eq MI s hp] at hbc
    have hrb : Dns.SameRRSet r b :=
      DnsResponderStoreShare.sameSet_ns hrt hbt (eqv_trans hre (eqv_symm hbe)) (hrc.trans hbc.symm)
    exact (hg.rrsets p j hp hj (Ne.symm hjp) r hr b hb hrb).2
  · rw [clOf_eq MI s hi, clOf_eq MI s hj] at hc
    rw [orgOf_eq MI s hi, orgOf_eq MI s hj] at hji
    rw [cutsAt_eq MI s hi, orgOf_eq MI s hj]
    exact hg.nested i j hi hj hij (fin16_inj hc) hji

/-- A store state with the invariant short of zone `w`'s apex NS RRs, those
RRs, and the policy: `StoreGood`. -/
theorem StoreGood.ofCuts {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hw : ∀ p (hp : p < (zoneRows MI s).length), w = some p →
      ApexNs (zoneOf MI s p (zoneRows MI s)[p]).1 (zoneOf MI s p (zoneRows MI s)[p]).2.1
        (zoneOf MI s p (zoneRows MI s)[p]).2.2)
    (hc : Cuts MI s) : StoreGood MI config s :=
  StoreGood.ofW MI hg hw hc.share.rrsets
    (fun i j hi hj hij hcl hji => by
      have := hc.nested i j hi hj hij (by rw [clOf_eq MI s hi, clOf_eq MI s hj, hcl])
        (by rw [orgOf_eq MI s hi, orgOf_eq MI s hj]; exact hji)
      rw [cutsAt_eq MI s hi, orgOf_eq MI s hj] at this
      exact this)
    hc.share.owned hc.nodup

/-- Every zone of a CLASS with another zone's origin strictly below its own
has a cut at or above that origin, over the zones a run serves. -/
def ZonesNested (zones : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) : Prop :=
  ∀ a ∈ zones, ∀ b ∈ zones, a.2.1 = b.2.1 → Dns.Name.AtOrBelow b.1.origin a.1.origin →
    ¬ Dns.Name.Equiv b.1.origin a.1.origin → ∃ c ∈ a.1.cuts, Dns.Name.AtOrBelow b.1.origin c

theorem StoreGood.zonesNested {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) : ZonesNested (dataOf MI s).zones := by
  intro a ha b hb hc hba hne
  simp only [dataOf, List.mem_map] at ha hb
  obtain ⟨⟨zr, i⟩, hi, rfl⟩ := ha
  obtain ⟨⟨zr', j⟩, hj, rfl⟩ := hb
  obtain ⟨hil, hie⟩ := List.mem_zipIdx' hi
  obtain ⟨hjl, hje⟩ := List.mem_zipIdx' hj
  have e1 : zr = (zoneRows MI s)[i] := hie
  have e2 : zr' = (zoneRows MI s)[j] := hje
  subst e1
  subst e2
  by_cases hij : i = j
  · subst hij
    exact absurd (eqv_refl _) hne
  · exact hg.nested i j hil hjl hij (fin16_inj hc) hba

/-- Two store states that read the same zone rows, zone RRs and zones. -/
structure SameView (s s' : responder.Server M Z R B O S X) : Prop where
  rows : zoneRows MI s' = zoneRows MI s
  rrs : ∀ z, zoneRRs MI s' z = zoneRRs MI s z
  zones : ∀ z zr, zr ∈ zoneRows MI s → zoneOf MI s' z zr = zoneOf MI s z zr

theorem SameView.of_frame {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hz : zoneRows MI s' = zoneRows MI s) (hr : recordRows MI s' = recordRows MI s)
    (hf : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val) : SameView MI s s' := by
  obtain ⟨-, h2, h3, -⟩ := dataOf_frame MI hg hz hr hf
  exact ⟨hz, h2, h3⟩

theorem SameView.funs {s s' : responder.Server M Z R B O S X} (hv : SameView MI s s') :
    orgOf MI s' = orgOf MI s ∧ clOf MI s' = clOf MI s ∧ cutsAt MI s' = cutsAt MI s ∧
      zoneRRs MI s' = zoneRRs MI s := by
  refine ⟨funext fun k => ?_, funext fun k => ?_, funext fun k => ?_, funext hv.rrs⟩
  · unfold orgOf
    rw [hv.rows]
    rcases h : (zoneRows MI s)[k]? with _ | zr
    · rfl
    · show (zoneOf MI s' k zr).1.origin = (zoneOf MI s k zr).1.origin
      rw [hv.zones k zr (List.mem_of_getElem? h)]
  · unfold clOf
    rw [hv.rows]
  · unfold cutsAt
    rw [hv.rows]
    rcases h : (zoneRows MI s)[k]? with _ | zr
    · rfl
    · show (zoneOf MI s' k zr).1.cuts = (zoneOf MI s k zr).1.cuts
      rw [hv.zones k zr (List.mem_of_getElem? h)]

theorem Cuts.of_view {s s' : responder.Server M Z R B O S X} (hv : SameView MI s s')
    (hc : Cuts MI s) : Cuts MI s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hv.funs MI
  have hl : (zoneRows MI s').length = (zoneRows MI s).length := by rw [hv.rows]
  exact ⟨by rw [hl, h1, h2, h4]; exact hc.share, by rw [hl, h1, h2, h3]; exact hc.nested,
    by rw [hl, h4]; exact hc.nodup⟩

/-- More RRs only cover more cuts. -/
theorem cutsOf_grow (origin : Dns.Name) (rs rs' : List Dns.RR) (h : ∀ r ∈ rs, r ∈ rs') :
    ∀ c ∈ cutsOf origin rs, ∃ c' ∈ cutsOf origin rs', Dns.Name.AtOrBelow c c' := by
  intro c hc
  obtain ⟨r, hr⟩ := (cutsOf_source origin rs).source c hc
  obtain rfl := hr.name_eq
  exact (cutsOf_source origin rs').cover r (h r hr.mem) hr.ns hr.below hr.ne_origin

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

/-- The zone `b` a DS RR of zone `Z` owned by `n` is at the origin of: of
`Z`'s CLASS, its origin `n`, and `Z` holds NS RRs owned by `n`. -/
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

/-- `cut_partner` accepting: `PartnerOut`. -/
theorem cut_partner_ok (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (owner : Slice U8) (kind : U16) (n : Dns.Name)
    (hv : Dns.Name.Valid n) (hx : wireOf owner.val = n.flat) (o : Option Usize)
    (h : responder.store.Server.cut_partner MI s zone owner kind = ok (.Ok o)) :
    PartnerOut MI s zone.val n kind o := by
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  have hlen := zoneRows_length MI hg
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  have hcz : clOf MI s zone.val = fin16 ((zoneRows MI s)[zone.val]'hzl).class := clOf_eq MI s hzl
  -- the closest zone above the owner is the zone itself
  have hself : ∀ (best : Usize),
      responder.store.Server.best_zone MI s owner 0#usize ((zoneRows MI s)[zone.val]'hzl).class =
        ok (some best) → best = zone →
      ∀ j, j < (zoneRows MI s).length → clOf MI s j = clOf MI s zone.val →
        Dns.Name.AtOrBelow n (orgOf MI s j) → Dns.Name.AtOrBelow (orgOf MI s j) (orgOf MI s zone.val) →
        Dns.Name.Equiv (orgOf MI s j) (orgOf MI s zone.val) := by
    intro best closest heq j hj hcj hnj hjz
    have hbmax := ((best_zone_max MI hlaw hg owner 0#usize n [] hv hy0 _ _ closest).1 best rfl).most
    rw [heq] at hbmax
    exact DnsResponderStoreShare.below_of_length hjz (hbmax j hj (by rw [hcj, hcz]) hnj)
  match (DnsEffect.Responder.Store.cut_partner_effect MI s zone owner kind _).mp h with
  | .delegated (best := best) (found := found) (other := hne) (inner := inner) (delegates := delegates)
      (isZone := isZone) (place := place) .. =>
    match found with
    | .mk (read := read) (closest := closest) (octets := octets) .. =>
    rw [hzr, ok.injEq] at read
    subst read
    rw [hoc, ok.injEq] at octets
    subst octets
    have hcz' := (best_zone_max MI hlaw hg owner 0#usize n [] hv hy0 _ _ closest).1 best rfl
    have hbl := hcz'.lt; have hbc := hcz'.cls_eq
    simp only [bne_iff_ne, ne_eq] at hne
    have hbv : best.val < s.zones_len.val := by rw [← hlen]; exact hbl
    obtain ⟨hbl', hbr⟩ := zone_view MI hlaw hg best hbv
    cases inner with
    | mk read1 test =>
    rw [hbr, ok.injEq] at read1
    subst read1
    obtain ⟨on, hon⟩ := (hg.zoneRowsOk best.val hbl).origin
    obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
      hon.1 hv (drop_of_nameAt oc hov hon) hy0
    rw [test, ok.injEq] at hb
    subst hb
    have hnb : Dns.Name.Equiv n (orgOf MI s best.val) := by
      rw [orgOf_nameAt MI s hbl hon]; exact eqv_symm (hbiff.mp rfl)
    rw [isZone] at delegates
    obtain ⟨hd⟩ := delegating_spec MI hlaw hg best hbv _ delegates zone rfl
    have hj := hd.hj
    have hy := hd.rr_eq
    have hjz := hd.zone_eq
    have hk := hd.kind_ns
    have hon' := hd.origin_at
    have he := hd.name_equiv
    have hyZ : hd.rr ∈ zoneRRs MI s zone.val :=
      (mem_zoneRRs MI s _ hd.rr).mpr ⟨hd.j, hj, by rw [hjz], hy⟩
    have hyt : hd.rr.type.val = Dns.RRType.ns := by
      rw [(rrOf_fields hy).1, fin16_val, hk, NS_val]; rfl
    have hye : Dns.Name.Equiv hd.rr.name n := by
      rw [nameAt_unique hon' hon] at he; exact eqv_trans he (hbiff.mp rfl)
    have hcb : clOf MI s best.val = clOf MI s zone.val := by rw [hbc, hcz]
    have hbz' : best.val ≠ zone.val := fun he' => hne (UScalar.eq_of_val_eq he')
    rw [DnsEffect.Responder.Store.delegation_data_eq, ok.injEq] at place
    unfold DnsEffect.Responder.Store.delegationData at place
    split at place
    · rename_i hk2
      simp only [core.result.Result.Ok.injEq] at place
      subst place
      simp only [PartnerOut]
      exact { kind_ns := hk2, other_lt := hbl, ne_zone := hbz', class_eq := hcb,
              place := Or.inr ⟨hnb, hd.rr, { mem := hyZ, ns := hyt, owner := hye }⟩ }
    · split at place
      · rename_i hk2
        simp only [core.result.Result.Ok.injEq] at place
        subst place
        simp only [PartnerOut]
        have hdp : DsParent MI s zone.val n best.val :=
          { lt := hbl, ne_zone := hbz', class_eq := hcb, origin_equiv := hnb,
            ns := ⟨hd.rr, { mem := hyZ, ns := hyt, owner := hye }⟩ }
        exact Or.inr ⟨hk2, best.val, hdp⟩
      · simp at place
  | .apexNs (best := best) (found := found) (own := hown) (test := test) (ns := hns) (delegates := delegates) .. =>
    match found with
    | .mk (read := read) (closest := closest) (octets := octets) .. =>
    rw [hzr, ok.injEq] at read
    subst read
    rw [hoc, ok.injEq] at octets
    subst octets
    simp only [ne_eq, bne_iff_ne, not_not] at hown
    have hmax := hself best closest hown
    obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
    have hoz : orgOf MI s zone.val = on := orgOf_nameAt MI s hzl hon
    obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
      hon.1 hv (drop_of_nameAt oc hov hon) hy0
    rw [test, ok.injEq] at hb
    subst hb
    have hc := hns
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hnz : Dns.Name.Equiv n (orgOf MI s zone.val) := by
      rw [hoz]; exact eqv_symm (hbiff.mp hc.2)
    cases o with
    | none =>
      simp only [PartnerOut]
      exact Or.inl ⟨hmax, fun _ _ j hj hjz b hb hbt hbc hbe =>
        delegating_none_rrs MI hlaw hg zone hz delegates j hj hjz b hb hbt hbc hbe⟩
    | some other =>
      obtain ⟨hd⟩ := delegating_spec MI hlaw hg zone hz _ delegates other rfl
      have hj := hd.hj
      have hy := hd.rr_eq
      have hjz := hd.zone_eq
      have hne := hd.ne_zone
      have hk := hd.kind_ns
      have hc2 := hd.class_eq
      have hon' := hd.origin_at
      have he := hd.name_equiv
      obtain ⟨hzo, hzoc⟩ := zone_of_row MI hg hj
      rw [hjz] at hzo
      simp only [PartnerOut]
      have hcl2 : clOf MI s other.val = clOf MI s zone.val := by
        rw [clOf_eq MI s hzo, hcz]
        congr 1
        have := hzoc
        simp only [hjz] at this
        rw [this, hc2]
      have hyt : hd.rr.type.val = Dns.RRType.ns := by
        rw [(rrOf_fields hy).1, fin16_val, hk, NS_val]; rfl
      have hye : Dns.Name.Equiv hd.rr.name n := by
        rw [nameAt_unique hon' hon] at he; exact eqv_trans he (hbiff.mp hc.2)
      have hno : NsOwned (zoneRRs MI s other.val) n hd.rr :=
        { mem := (mem_zoneRRs MI s _ hd.rr).mpr ⟨hd.j, hj, by rw [hjz], hy⟩, ns := hyt, owner := hye }
      exact { kind_ns := hc.1, other_lt := hzo, ne_zone := fun he' => hne (UScalar.eq_of_val_eq he'),
              class_eq := hcl2, place := Or.inl ⟨hnz, hd.rr, hno⟩ }
  | .own (best := best) (found := found) (own := hown) (test := test) (notNs := hnotns) .. =>
    match found with
    | .mk (read := read) (closest := closest) (octets := octets) .. =>
    rw [hzr, ok.injEq] at read
    subst read
    rw [hoc, ok.injEq] at octets
    subst octets
    simp only [ne_eq, bne_iff_ne, not_not] at hown
    have hmax := hself best closest hown
    obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
    have hoz : orgOf MI s zone.val = on := orgOf_nameAt MI s hzl hon
    obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
      hon.1 hv (drop_of_nameAt oc hov hon) hy0
    rw [test, ok.injEq] at hb
    subst hb
    simp only [PartnerOut]
    refine Or.inl ⟨hmax, fun hk hnz => ?_⟩
    exfalso
    apply hnotns
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [hoz] at hnz
    exact ⟨hk, hbiff.mpr (eqv_symm hnz)⟩

/-- `block` keeps the invariant. -/
theorem block_good (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (nm : Slice U8)
    (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.block MI s nm = ok (res, s')) : StoreGood MI config s' := by
  obtain ⟨hgw, hz, hr, hf⟩ := block_goodW MI hlaw (hg.toW MI none) nm res h
  exact StoreGood.ofCuts MI hgw (fun _ _ h => by cases h)
    (Cuts.of_view MI (SameView.of_frame MI (hg.toW MI none) hz hr hf) (Cuts.of_good MI hg))

end Shared

end DnsResponderStore
