import DnsEngine.Lemmas.Responder.Store.Push
import DnsEngine.Lemmas.Responder.Store.Block

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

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
    (hc : Cuts MI s) (hm : MarkedW MI none s) : StoreGood MI config s :=
  StoreGood.ofW MI hg hw hc.share.rrsets
    (fun i j hi hj hij hcl hji => by
      have := hc.nested i j hi hj hij (by rw [clOf_eq MI s hi, clOf_eq MI s hj, hcl])
        (by rw [orgOf_eq MI s hi, orgOf_eq MI s hj]; exact hji)
      rw [cutsAt_eq MI s hi, orgOf_eq MI s hj] at this
      exact this)
    hc.share.owned hc.nodup hm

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
  data : dataOf MI s' = { dataOf MI s with blocked := blockedNames MI s' }

theorem SameView.of_frame {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hz : zoneRows MI s' = zoneRows MI s) (hr : recordRows MI s' = recordRows MI s)
    (hf : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val) : SameView MI s s' := by
  obtain ⟨-, h2, h3, h4⟩ := dataOf_frame MI hg hz hr hf
  exact ⟨hz, h2, h3, h4⟩

theorem SameView.same {s s' : responder.Server M Z R B O S X} (view : SameView MI s s') (names : blockedNames MI s' = blockedNames MI s) :
    dataOf MI s' = dataOf MI s := by
  rw [view.data, names]; rfl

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

/-- The marks stay right when the rows stay and the octets grow. -/
theorem Marked.of_frame {config : responder.Config} {s s' : responder.Server M Z R B O S X} {w : Option Nat} {but : Nat → Dns.Name → Prop}
    (hm : Marked MI s but) (hg : StoreGoodW MI w config s) (hz : zoneRows MI s' = zoneRows MI s) (hr : recordRows MI s' = recordRows MI s)
    (hf : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val) : Marked MI s' but := by
  obtain ⟨-, -, cuts, -⟩ := (SameView.of_frame MI hg hz hr hf).funs
  intro row mem isNs x hx
  rw [hr] at mem
  obtain ⟨_, ok⟩ := hg.rows row mem
  rw [cuts]
  exact hm row mem isNs x ((rrOf_frame ok hf).symm.trans hx)

/-- More RRs only cover more cuts. -/
theorem cutsOf_grow (origin : Dns.Name) (rs rs' : List Dns.RR) (h : ∀ r ∈ rs, r ∈ rs') :
    ∀ c ∈ cutsOf origin rs, ∃ c' ∈ cutsOf origin rs', Dns.Name.AtOrBelow c c' := by
  intro c hc
  obtain ⟨r, hr⟩ := (cutsOf_source origin rs).source c hc
  obtain rfl := hr.name_eq
  exact (cutsOf_source origin rs').cover r (h r hr.mem) hr.ns hr.below hr.ne_origin

/-- `block` keeps the invariant. -/
theorem block_good (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (nm : names.Name)
    (named : NameOk nm) (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.block MI s nm = ok (res, s')) : StoreGood MI config s' := by
  obtain ⟨_, named⟩ := named
  have ⟨hgw, hz, hr, hf, _, _, _, _⟩ := block_out MI hlaw (hg.toW MI none) named h
  exact StoreGood.ofCuts MI hgw (fun _ _ h => by cases h)
    (Cuts.of_view MI (SameView.of_frame MI (hg.toW MI none) hz hr hf) (Cuts.of_good MI hg))
    (hg.marked.of_frame MI (hg.toW MI none) hz hr hf)

end Shared

end DnsResponderStore
