import DnsEngine.Lemmas.Responder.Store.Push
import DnsEngine.Lemmas.Responder.Store.Block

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
    exact (hs.cuts_ok c hc).2.2.1 (eqv_trans (eqv_symm he) hae)
  · rw [orgOf_eq MI s hk]
    obtain ⟨a, ha, hae, _hr5⟩ := (hz k hk).structure_sans.soa; obtain ⟨-, hat, -⟩ := _hr5
    exact ⟨a, ha, hae, hat⟩

/-- The policy every store call keeps. -/
structure Cuts (s : responder.Server M Z R B O S X) : Prop where
  share : Share (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s)
  nested : NestedV (zoneRows MI s).length (orgOf MI s) (clOf MI s) (cutsAt MI s)
  nodup : ∀ z, z < (zoneRows MI s).length → (zoneRRs MI s z).Pairwise (fun a b => ¬ Dns.SameRR a b)

/-- `StoreGood` holds the policy: a zone holds every NS RR at its origin
another zone holds, since it holds its own apex NS RRs (`rrsets`). -/
theorem Cuts.of_good {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) : Cuts MI s := by
  refine ⟨⟨hg.rrsets, hg.owned, fun p j hp hj hjp b hb hbt hbc hbe => ?_⟩,
    fun i j hi hj hij hc hji => ?_, hg.nodup⟩
  · obtain ⟨r, hr, hre, _hr4⟩ := ((zoneRules_iff _ _ _).mp (hg.zones _ (zoneOf_mem MI s p hp))).1
    obtain ⟨hrc, hrt⟩ := _hr4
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
  obtain ⟨r, hr, hk, _hr3⟩ := (cutsOf_props origin rs).1 c hc; obtain ⟨hb, hne, rfl⟩ := _hr3
  exact (cutsOf_props origin rs').2.2 r (h r hr) hk hb hne

/-- `best_zone_loop`: the zone it returns is of the CLASS with the name at or
below its origin, and has the most labels of every such zone; none, no zone
of the CLASS has the name at or below its origin. -/
theorem best_zone_max (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) (cls : U16) :
    ∀ k (best : Option Usize) (bl i : Usize) r, s.zones_len.val - i.val ≤ k →
      (∀ b, best = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
        Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧ bl.val = (orgOf MI s b.val).length ∧
        ∀ j, j < i.val → j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ bl.val) →
      (best = none → ∀ j, j < i.val → j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
        ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) →
      responder.store.Server.best_zone_loop MI s x a cls best bl i = ok r →
      (∀ b, r = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
        Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧
        ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ (orgOf MI s b.val).length) ∧
      (r = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
        ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) := by
  have hlen := zoneRows_length MI hg
  have hfin : ∀ (best : Option Usize) (bl i : Usize), s.zones_len.val ≤ i.val →
      (∀ b, best = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
        Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧ bl.val = (orgOf MI s b.val).length ∧
        ∀ j, j < i.val → j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ bl.val) →
      (best = none → ∀ j, j < i.val → j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
        ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) →
      (∀ b, best = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
        Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧
        ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ (orgOf MI s b.val).length) ∧
      (best = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
        ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) := by
    intro best bl i hi hs hn
    refine ⟨fun b hb => ?_, fun hb j hj hc hbl => hn hb j (by omega) hj hc hbl⟩
    obtain ⟨h1, h2, h3, _hr2⟩ := hs b hb; obtain ⟨h4, h5⟩ := _hr2
    refine ⟨h1, h2, h3, fun j hj hc hbl => ?_⟩
    rw [← h4]
    exact h5 j (by omega) hj hc hbl
  intro k
  induction k with
  | zero =>
    intro best bl i r hk hs hn h
    rw [responder.store.Server.best_zone_loop] at h
    have : ¬ i < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    exact hfin best bl i (by omega) hs hn
  | succ k ih =>
    intro best bl i r hk hs hn h
    rw [responder.store.Server.best_zone_loop] at h
    by_cases hlt : i < s.zones_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact hfin best bl i (by simpa using hlt) hs hn
    have hi : i.val < s.zones_len.val := by simpa using hlt
    obtain ⟨hil, hzr⟩ := zone_view MI hlaw hg i hi
    simp only [hlt, ↓reduceIte, hzr, bind_ok] at h
    obtain ⟨⟨b1, l1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    obtain ⟨on, hon⟩ := (hg.zoneRowsOk i.val hil).origin
    have hoi : orgOf MI s i.val = on := orgOf_nameAt MI s hil hon
    have hci : clOf MI s i.val = fin16 ((zoneRows MI s)[i.val]'hil).class := clOf_eq MI s hil
    -- zone `i` is not taken: the state goes on
    have hskip : (¬ (clOf MI s i.val = fin16 cls ∧ Dns.Name.AtOrBelow n on) ∨
          (best ≠ none ∧ on.length ≤ bl.val)) → b1 = best → l1 = bl →
        (∀ b, r = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
          Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧
          ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
            Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ (orgOf MI s b.val).length) ∧
        (r = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) := by
      intro hnc e1 e2
      refine ih b1 l1 i1 r (by omega) (fun b hb => ?_) (fun hb j hj hjl hc hbl => ?_) h
      · rw [e1] at hb
        obtain ⟨h1, h2, h3, _hr1⟩ := hs b hb; obtain ⟨h4, h5⟩ := _hr1
        refine ⟨h1, h2, h3, ⟨by rw [e2]; exact h4, fun j hj hjl hc hbl => ?_⟩⟩
        rw [e2]
        by_cases hji : j = i.val
        · rw [hji] at hc hbl
          rcases hnc with hnc | ⟨-, hle⟩
          · rw [hoi] at hbl; exact (hnc ⟨hc, hbl⟩).elim
          · have : (orgOf MI s j).length = on.length := by rw [hji, hoi]
            omega
        · exact h5 j (by omega) hjl hc hbl
      · rw [e1] at hb
        by_cases hji : j = i.val
        · rw [hji] at hc hbl
          rcases hnc with hnc | ⟨hne, -⟩
          · rw [hoi] at hbl; exact hnc ⟨hc, hbl⟩
          · exact hne hb
        · exact hn hb j (by omega) hjl hc hbl
    -- zone `i` is taken
    have htake : clOf MI s i.val = fin16 cls → Dns.Name.AtOrBelow n on →
        (best = none ∨ ∃ b0, best = some b0 ∧ bl.val < on.length) → b1 = some i → l1.val = on.length →
        (∀ b, r = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
          Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧
          ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
            Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ (orgOf MI s b.val).length) ∧
        (r = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) := by
      intro hc hb hbt e1 e2
      refine ih b1 l1 i1 r (by omega) (fun b hb' => ?_) (fun hb' => by rw [e1] at hb'; cases hb') h
      rw [e1, Option.some.injEq] at hb'
      rw [← hb']
      refine ⟨by rw [hlen]; exact hi, hc, by rw [hoi]; exact hb, ⟨by rw [hoi]; exact e2, fun j hj hjl hcj hbj => ?_⟩⟩
      rw [e2]
      by_cases hji : j = i.val
      · have : (orgOf MI s j).length = on.length := by rw [hji, hoi]
        omega
      · have hj' : j < i.val := by omega
        rcases hbt with hbn | ⟨b0, hb0, hlt0⟩
        · exact absurd hbj (hn hbn j hj' hjl hcj)
        · obtain ⟨-, -, -, hrest⟩ := hs b0 hb0
          have := hrest.2 j hj' hjl hcj hbj
          omega
    split at hp
    · rename_i hcz
      have hcf : clOf MI s i.val = fin16 cls := by rw [hci, hcz]
      obtain ⟨o1, ho1, hp⟩ := bind_eq_ok hp
      rw [hoc, ok.injEq] at ho1
      subst ho1
      obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n on rest _ hv hon.1 hx
        (drop_of_nameAt oc hov hon)
      obtain ⟨c2, hc2, hp⟩ := bind_eq_ok hp
      rw [hbb, ok.injEq] at hc2
      subst hc2
      split at hp
      · rename_i hbt
        have hbelow : Dns.Name.AtOrBelow n on := hbbv.mp hbt
        obtain ⟨lab, hlb, hlbv⟩ := DnsEngineNames.zones_labels_rfc oc _ on _ hon.1
          (drop_of_nameAt oc hov hon)
        obtain ⟨l2, hl2, hp⟩ := bind_eq_ok hp
        rw [hlb, ok.injEq] at hl2
        subst hl2
        cases best with
        | none =>
          simp only [bind_ok, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hp
          exact htake hcf hbelow (Or.inl rfl) hp.1.symm (by rw [← hp.2]; exact hlbv)
        | some b0 =>
          simp only [bind_ok] at hp
          by_cases hgt : bl < lab
          · simp only [gt_iff_lt, hgt, decide_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hp
            have hlt2 : bl.val < lab.val := by simpa using hgt
            exact htake hcf hbelow (Or.inr ⟨b0, rfl, by omega⟩) hp.1.symm (by rw [← hp.2]; exact hlbv)
          · simp only [gt_iff_lt, hgt, decide_false, Bool.false_eq_true, ↓reduceIte, ok.injEq,
              Prod.mk.injEq] at hp
            have hle : lab.val ≤ bl.val := by
              simp only [UScalar.lt_equiv, not_lt] at hgt; exact hgt
            exact hskip (Or.inr ⟨by simp, by omega⟩) hp.1.symm hp.2.symm
      · rename_i hbf
        rw [ok.injEq, Prod.mk.injEq] at hp
        exact hskip (Or.inl (fun ⟨_, hb⟩ => hbf (hbbv.mpr hb))) hp.1.symm hp.2.symm
    · rename_i hcz
      rw [ok.injEq, Prod.mk.injEq] at hp
      exact hskip (Or.inl (fun ⟨hc, _⟩ => hcz (by rw [hci] at hc; exact fin16_inj hc)))
        hp.1.symm hp.2.symm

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
    (kind = responder.store.DS ∧ ∃ b, b < (zoneRows MI s).length ∧ b ≠ Z ∧ clOf MI s b = clOf MI s Z ∧
      Dns.Name.Equiv n (orgOf MI s b) ∧
      ∃ y ∈ zoneRRs MI s Z, y.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv y.name n)
  | some other =>
    kind = responder.store.NS ∧ other.val < (zoneRows MI s).length ∧ other.val ≠ Z ∧
      clOf MI s other.val = clOf MI s Z ∧
      ((Dns.Name.Equiv n (orgOf MI s Z) ∧
          ∃ y ∈ zoneRRs MI s other.val, y.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv y.name n) ∨
        (Dns.Name.Equiv n (orgOf MI s other.val) ∧
          ∃ y ∈ zoneRRs MI s Z, y.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv y.name n))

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
  unfold responder.store.Server.cut_partner at h
  simp only [hzr, bind_ok] at h
  obtain ⟨ob, hob, h⟩ := bind_eq_ok h
  have hbz := best_zone_max MI hlaw hg owner 0#usize n [] hv hy0 _ (s.zones_len.val + 1) none 0#usize
    0#usize ob (by omega) (by simp) (fun _ j hj => by simp at hj) hob
  have hcz : clOf MI s zone.val = fin16 ((zoneRows MI s)[zone.val]'hzl).class := clOf_eq MI s hzl
  cases ob with
  | none => simp at h
  | some best =>
    obtain ⟨hbl, hbc, -, hbmax⟩ := hbz.1 best rfl
    simp only [hoc, bind_ok] at h
    split at h
    · rename_i hne
      simp only [bne_iff_ne, ne_eq] at hne
      have hbv : best.val < s.zones_len.val := by rw [← hlen]; exact hbl
      obtain ⟨hbl', hbr⟩ := zone_view MI hlaw hg best hbv
      obtain ⟨on, hon⟩ := (hg.zoneRowsOk best.val hbl).origin
      obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
        hon.1 hv (drop_of_nameAt oc hov hon) hy0
      simp only [hbr, hb, bind_ok] at h
      cases b
      · simp at h
      simp only [↓reduceIte] at h
      have hnb : Dns.Name.Equiv n (orgOf MI s best.val) := by
        rw [orgOf_nameAt MI s hbl hon]; exact eqv_symm (hbiff.mp rfl)
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => simp at h
      | some outer =>
        simp only at h
        split at h
        · rename_i hout
          obtain ⟨_hd⟩ := delegating_spec MI hlaw hg best hbv _ ho2 outer rfl
          have hzl2 := _hd.hzl; let j := _hd.j; have hj := _hd.hj; let y := _hd.rr; let on' := _hd.origin
          have hy := _hd.rr_eq; have hjz := _hd.zone_eq; have hne2 := _hd.ne_zone
          have hk := _hd.kind_ns; have hc2 := _hd.class_eq; have hon' := _hd.origin_at; have he := _hd.name_equiv
          have hyZ : y ∈ zoneRRs MI s zone.val :=
            (mem_zoneRRs MI s _ y).mpr ⟨j, hj, by rw [hjz, hout], hy⟩
          have hyt : y.type.val = Dns.RRType.ns := by
            rw [(rrOf_fields hy).1, fin16_val, hk, NS_val]; rfl
          have hye : Dns.Name.Equiv y.name n := by
            rw [nameAt_unique hon' hon] at he; exact eqv_trans he (hbiff.mp rfl)
          have hcb : clOf MI s best.val = clOf MI s zone.val := by rw [hbc, hcz]
          have hbz' : best.val ≠ zone.val := fun he' => hne (UScalar.eq_of_val_eq he')
          unfold responder.store.delegation_data at h
          split at h
          · rename_i hk2
            simp only [ok.injEq, core.result.Result.Ok.injEq] at h
            subst h
            simp only [PartnerOut]
            exact ⟨hk2, hbl, hbz', ⟨hcb, Or.inr ⟨hnb, y, hyZ, ⟨hyt, hye⟩⟩⟩⟩
          · split at h
            · rename_i hk2
              simp only [ok.injEq, core.result.Result.Ok.injEq] at h
              subst h
              simp only [PartnerOut]
              exact Or.inr ⟨hk2, best.val, hbl, ⟨hbz', hcb, hnb, ⟨y, hyZ, hyt, hye⟩⟩⟩
            · simp at h
        · simp at h
    · rename_i heq
      simp only [bne_iff_ne, ne_eq, not_not] at heq
      obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
      have hoz : orgOf MI s zone.val = on := orgOf_nameAt MI s hzl hon
      obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
        hon.1 hv (drop_of_nameAt oc hov hon) hy0
      simp only [hb, bind_ok] at h
      rw [heq] at hbmax
      have hmax : ∀ j, j < (zoneRows MI s).length → clOf MI s j = clOf MI s zone.val →
          Dns.Name.AtOrBelow n (orgOf MI s j) → Dns.Name.AtOrBelow (orgOf MI s j) (orgOf MI s zone.val) →
          Dns.Name.Equiv (orgOf MI s j) (orgOf MI s zone.val) := by
        intro j hj hcj hnj hjz
        exact DnsResponderStoreShare.below_of_length hjz (hbmax j hj (by rw [hcj, hcz]) hnj)
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
        simp only [ok.injEq, core.result.Result.Ok.injEq] at h
        rw [← h]
        have hnz : Dns.Name.Equiv n (orgOf MI s zone.val) := by
          rw [hoz]; exact eqv_symm (hbiff.mp hc.2)
        cases o2 with
        | none =>
          simp only [PartnerOut]
          exact Or.inl ⟨hmax, fun _ _ j hj hjz b hb hbt hbc hbe =>
            delegating_none_rrs MI hlaw hg zone hz ho2 j hj hjz b hb hbt hbc hbe⟩
        | some other =>
          obtain ⟨_hd⟩ := delegating_spec MI hlaw hg zone hz _ ho2 other rfl
          have hzl2 := _hd.hzl; let j := _hd.j; have hj := _hd.hj; let y := _hd.rr; let on' := _hd.origin
          have hy := _hd.rr_eq; have hjz := _hd.zone_eq; have hne := _hd.ne_zone
          have hk := _hd.kind_ns; have hc2 := _hd.class_eq; have hon' := _hd.origin_at; have he := _hd.name_equiv
          obtain ⟨hzo, hzoc⟩ := zone_of_row MI hg hj
          rw [hjz] at hzo
          simp only [PartnerOut]
          refine ⟨hc.1, hzo, fun he' => hne (UScalar.eq_of_val_eq he'), ⟨?_, Or.inl ⟨hnz, y, (mem_zoneRRs MI s _ y).mpr ⟨j, hj, by rw [hjz], hy⟩, ⟨?_, ?_⟩⟩⟩⟩
          · rw [clOf_eq MI s hzo, hcz]
            congr 1
            have := hzoc
            simp only [hjz] at this
            rw [this, hc2]
          · rw [(rrOf_fields hy).1, fin16_val, hk, NS_val]; rfl
          · rw [nameAt_unique hon' hon] at he; exact eqv_trans he (hbiff.mp hc.2)
      · rename_i hc
        simp only [ok.injEq, core.result.Result.Ok.injEq] at h
        subst h
        simp only [PartnerOut]
        refine Or.inl ⟨hmax, fun hk hnz => ?_⟩
        exfalso
        apply hc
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
