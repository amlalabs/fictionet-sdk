import DnsResponderLookupNegative

/-! # Exact answers, CNAME chains and DNAME of a complete answer

The zone rules of `ResponderFullOk` (`Dns.ZoneAnswerComplete`,
`Dns.ZoneWildcardRules`) quantify over every zone the responder serves. This
file holds the parts of `DnsResponderLookupDone.ContentOk.zones` for an exact
answer, a CNAME chain and DNAME (RFC 1034 4.3.2 step 3a, RFC 6672 3.2), and
what they rest on.

* `zoneWildcardRules_of_parts`: `ZoneWildcardRules` from its three parts, the
  DNAME part, the absent-name part (wildcards and NXDOMAIN) and the
  existing-name part, each for every reached name of the zone.
* `Nested`: an outer zone of a class has a cut at or above the origin of
  every inner zone of that class. `contains_unique`: then at most one zone of
  a class contains a name (RFC 2181 6: "Each zone comprises that subset of
  the DNS tree that is at or below the zone's origin, and that is above the
  cuts that separate the zone from its children").
* `name_exists_spec`, `best_zone_some`, `best_zone_none`: what the store's
  scans return, as the spec's names. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupNegative (AInv negative_ainv additional_ainv)

namespace DnsResponderLookupExact

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-! ## `ZoneWildcardRules` from its parts -/

/-- The DNAME part of `Dns.ZoneWildcardRules` at the reached name `n` (RFC
6672 3.1, 3.2 step 3c). -/
def DnamePart (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR) (full : Dns.Message)
    (qn : Dns.Question) (n : Dns.Name) : Prop :=
  ¬ z.NameExists cls configured n →
    ∀ d ∈ configured, d.rclass = cls → d.type.val = 39 →
      Dns.Name.AtOrBelow d.name z.origin → Dns.Name.AtOrBelow n d.name → ¬ Dns.Name.Equiv n d.name →
      ∀ target, d.rdata = .fields [] [target] [] →
        (n.dnameSubstitute d.name target = .yxdomain →
          full.rcode = Dns.Rcode.yxDomain ∧ full.header.aa = true ∧
          ∃ x ∈ full.answer, Dns.SameRR x d) ∧
        (∀ n', n.dnameSubstitute d.name target = .redirected n' →
          (full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain ∨
            (full.rcode = Dns.Rcode.yxDomain ∧ ∃ d2 ∈ full.answer, d2.type.val = 39 ∧ d2.rclass = cls ∧
              ∃ n2, Dns.AnswerName qn full.answer cls n2 ∧ Dns.Name.AtOrBelow n2 d2.name ∧
                ¬ Dns.Name.Equiv n2 d2.name ∧ ∃ t2, d2.rdata = .fields [] [t2] [] ∧
                  n2.dnameSubstitute d2.name t2 = .yxdomain)) ∧
          full.header.aa = true ∧
          (∃ x ∈ full.answer, Dns.SameRR x d) ∧
          (∃ c ∈ full.answer, Dns.Name.Equiv c.name n ∧ Dns.CnameSynthesizable d c ∧
            c.ttlRaw = d.ttlRaw))

/-- The absent-name part of `Dns.ZoneWildcardRules` at the reached name `n`
for the question `qn` (RFC 1034 4.3.2 step 3c, 4.3.3, RFC 4592). -/
def AbsentPart (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR) (full : Dns.Message)
    (qn : Dns.Question) (n : Dns.Name) : Prop :=
  ¬ z.NameExists cls configured n → ¬ z.DnameMatch cls configured n →
    ((∃ src, Dns.WildcardSource z cls configured n src ∧
        (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
          ¬ ∃ c ∈ configured, c.rclass = cls ∧ Dns.Name.Equiv c.name src ∧
            c.type.val = Dns.RRType.cname)) →
      full.rcode ≠ Dns.Rcode.nxDomain) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
      ∀ a ∈ configured, a.rclass = cls → Dns.Name.Equiv a.name src →
        (Dns.QuestionSelectsType qn.qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) →
        ∃ x ∈ full.answer, Dns.SameRR x { a with «name» := n }) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.nxDomain →
      qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
      ∀ c ∈ configured, c.rclass = cls → Dns.Name.Equiv c.name src →
        c.type.val = Dns.RRType.cname →
        ∃ x ∈ full.answer, Dns.SameRR x { c with «name» := n }) ∧
    ((¬ ∃ src, Dns.WildcardSource z cls configured n src) →
      full.rcode = Dns.Rcode.nxDomain ∧ full.header.aa = true)

/-- The existing-name part of `Dns.ZoneWildcardRules` at the reached name
`n` for the question `qn` (RFC 1034 4.3.2 step 3a, RFC 2308 2.1). -/
def ExistsPart (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR) (full : Dns.Message)
    (qn : Dns.Question) (n : Dns.Name) : Prop :=
  z.NameExists cls configured n →
    ((qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
        ¬ ∃ c ∈ configured, c.rclass = cls ∧ Dns.Name.Equiv c.name n ∧
          c.type.val = Dns.RRType.cname) →
      full.rcode ≠ Dns.Rcode.nxDomain) ∧
    ∀ x ∈ full.answer, Dns.Name.Equiv x.name n → x.rclass = cls →
      (∃ a ∈ configured, Dns.SameRR a x) ∨ (∃ d ∈ configured, Dns.CnameSynthesizable d x)

/-- `Dns.ZoneWildcardRules` is its three parts at every reached name of the
zone. -/
theorem zoneWildcardRules_of_parts (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR)
    (q full : Dns.Message)
    (hd : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n → z.Contains n →
      DnamePart z cls configured full qn n)
    (ha : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n → z.Contains n →
      AbsentPart z cls configured full qn n)
    (he : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n → z.Contains n →
      ExistsPart z cls configured full qn n) :
    Dns.ZoneWildcardRules z cls configured q full := fun qn hqn hc n han hz =>
  ⟨hd qn hqn hc n han hz.1, ha qn hqn hc n han hz.1, he qn hqn hc n han hz.1⟩

/-! ## One zone contains a name -/

/-- Two suffixes of one list: the shorter is a suffix of the longer. -/
theorem suffix_total {α : Type} {a b c : List α} (ha : a <:+ c) (hb : b <:+ c) : a <:+ b ∨ b <:+ a := by
  rcases le_total a.length b.length with h | h
  · exact Or.inl (List.suffix_of_suffix_length_le ha hb h)
  · exact Or.inr (List.suffix_of_suffix_length_le hb ha h)

/-- Two zones each with a cut at or above the other's origin when that
origin is at or below its own contain no name in common. -/
theorem contains_unique {zi zj : Dns.Zone} {n : Dns.Name} (hi : zi.Contains n) (hj : zj.Contains n)
    (hij : Dns.Name.AtOrBelow zj.origin zi.origin → ∃ c ∈ zi.cuts, Dns.Name.AtOrBelow zj.origin c)
    (hji : Dns.Name.AtOrBelow zi.origin zj.origin → ∃ c ∈ zj.cuts, Dns.Name.AtOrBelow zi.origin c) :
    False := by
  rcases suffix_total hi.1 hj.1 with h | h
  · obtain ⟨c, hc, hb⟩ := hij h
    exact hi.2 c hc (below_trans hj.1 hb)
  · obtain ⟨c, hc, hb⟩ := hji h
    exact hj.2 c hc (below_trans hi.1 hb)

/-- An outer zone of a class has a cut at or above the origin of every other
zone of that class at or below its origin: the store's zones nest along
their cuts (`Server::add_zone` refuses a zone in an outer zone that does not
delegate it, and an outer zone added after an inner one). -/
def Nested (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) : Prop :=
  ∀ i j (hi : i < (zoneRows MI s).length) (hj : j < (zoneRows MI s).length), i ≠ j →
    (zoneRows MI s)[i].class = (zoneRows MI s)[j].class →
    Dns.Name.AtOrBelow (zoneOf MI s j (zoneRows MI s)[j]).1.origin (zoneOf MI s i (zoneRows MI s)[i]).1.origin →
    ∃ c ∈ (zoneOf MI s i (zoneRows MI s)[i]).1.cuts,
      Dns.Name.AtOrBelow (zoneOf MI s j (zoneRows MI s)[j]).1.origin c

/-- With nested zones, two zones of one class that contain a name are the
same zone row. -/
theorem contains_row_unique (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X}
    (hN : Nested MI s) {n : Dns.Name} (i j : Nat) (hi : i < (zoneRows MI s).length)
    (hj : j < (zoneRows MI s).length) (hc : (zoneRows MI s)[i].class = (zoneRows MI s)[j].class)
    (hzi : (zoneOf MI s i (zoneRows MI s)[i]).1.Contains n)
    (hzj : (zoneOf MI s j (zoneRows MI s)[j]).1.Contains n) : i = j := by
  by_contra hne
  exact contains_unique hzi hzj (hN i j hi hj hne hc) (hN j i hj hi (Ne.symm hne) hc.symm)

/-- The zones served, as zone rows: every zone of `dataOf` is the zone of a
row in use. -/
theorem mem_zones (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} (h : zd ∈ (dataOf MI s).zones) :
    ∃ p, ∃ hp : p < (zoneRows MI s).length, zd = zoneOf MI s p (zoneRows MI s)[p] := by
  simp only [dataOf, List.mem_map] at h
  obtain ⟨⟨row, p⟩, hm, rfl⟩ := h
  obtain ⟨hlt, hrow⟩ := List.mem_zipIdx' hm
  have e : row = (zoneRows MI s)[p] := hrow
  subst e
  exact ⟨p, hlt, rfl⟩

/-! ## The store's scans as the spec's names -/

/-- The RRs of zone `z` are the RRs of its record rows. -/
theorem mem_zoneRRs (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Nat)
    (y : Dns.RR) :
    y ∈ zoneRRs MI s z ↔ ∃ j, ∃ hj : j < (recordRows MI s).length,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧ ((recordRows MI s)[j]'hj).zone.val = z := by
  simp only [zoneRRs, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hr, hz⟩, hy⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact ⟨j, hj, hy, hz⟩
  · rintro ⟨j, hj, hy, hz⟩
    exact ⟨_, ⟨List.getElem_mem hj, hz⟩, hy⟩

variable (MI : responder.Memory M Z R B O S X)

/-- `name_exists`: true exactly when a row of zone `z` is owned by the name
or a name below it. -/
theorem name_exists_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ b, responder.store.Server.name_exists MI s z x a = ok b ∧
      (b = true ↔ ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
        ((recordRows MI s)[j]'hj).zone = z ∧ Dns.Name.AtOrBelow y.name n) := by
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨b, hb, hiff⟩ := scan_true s.records_len.val
    (responder.store.Server.name_exists_loop MI s z x a)
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ Dns.Name.AtOrBelow y.name n)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      have hf := responder.store.Server.name_exists_loop.eq_1 MI s z x a i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      rw [hf]
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.name_exists_loop MI s z x a) i
        (records_room hi)
      by_cases hz : ((recordRows MI s)[i.val]'hil).zone = z
      · rw [ite_t hz]
        obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_below_rfc oc x _ a y.name n _ _ hy.owner.1 hv
          (drop_of_nameAt oc hov hy.owner) hx
        simp only [hoc, hc, bind_ok]
        cases c
        · right
          refine ⟨?_, i1, hi1, by simpa using hnext⟩
          rintro ⟨h, y', hy', -, hb'⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hcv.mpr hb') (by simp)
        · left
          exact ⟨⟨hil, y, hy.rr, hz, hcv.mp rfl⟩, rfl⟩
      · rw [ite_f hz]
        right
        refine ⟨?_, i1, hi1, hnext⟩
        rintro ⟨h, y', -, hz', -⟩
        exact hz hz')
    (by
      intro i hi
      rw [responder.store.Server.name_exists_loop]
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp [this])
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨b, hb, ?_⟩
  rw [hiff]
  constructor
  · rintro ⟨j, -, -, h⟩; exact ⟨j, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, by simp, lt_records MI hg hj, ⟨hj, h⟩⟩


/-- The origin of zone row `p`, as the spec's name. -/
noncomputable def originOf (s : responder.Server M Z R B O S X) (p : Nat) (hp : p < (zoneRows MI s).length) :
    Dns.Name :=
  (zoneOf MI s p (zoneRows MI s)[p]).1.origin

/-- A zone row's origin is in line in the octets arena. -/
theorem origin_at {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (p : Nat) (hp : p < (zoneRows MI s).length) :
    NameAt (octetsOf MI s) s.octets_len.val ((zoneRows MI s)[p]).origin.val
      ((zoneRows MI s)[p]).origin_len.val (originOf MI s p hp) := by
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk p hp).origin
  have e : originOf MI s p hp = on := by
    simp only [originOf, zoneOf, nameAt_of hon, Option.getD_some]
  rw [e]; exact hon

/-- What `best_zone`'s loop keeps: the best zone so far is of the class, at
or above the name, with the most labels of those before `i`, its labels in
`bl`; with none so far, no zone before `i` of the class is at or above the
name. -/
def BestSoFar (s : responder.Server M Z R B O S X) (cls : U16) (n : Dns.Name) (best : Option Usize)
    (bl : Usize) (i : Nat) : Prop :=
  (∀ b, best = some b → ∃ hb : b.val < (zoneRows MI s).length, ((zoneRows MI s)[b.val]).class = cls ∧
    Dns.Name.AtOrBelow n (originOf MI s b.val hb) ∧ bl.val = (originOf MI s b.val hb).length ∧
    ∀ j (hj : j < (zoneRows MI s).length), j < i → ((zoneRows MI s)[j]).class = cls →
      Dns.Name.AtOrBelow n (originOf MI s j hj) → (originOf MI s j hj).length ≤ bl.val) ∧
  (best = none → ∀ j (hj : j < (zoneRows MI s).length), j < i → ((zoneRows MI s)[j]).class = cls →
      ¬ Dns.Name.AtOrBelow n (originOf MI s j hj))

theorem best_zone_loop_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (a : Usize) (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∀ k (best : Option Usize) (bl i : Usize) r, s.zones_len.val - i.val ≤ k →
      BestSoFar MI s cls n best bl i.val →
      responder.store.Server.best_zone_loop MI s x a cls best bl i = ok r →
      ∃ bl' : Usize, BestSoFar MI s cls n r bl' (zoneRows MI s).length := by
  have hzl := zoneRows_length MI hg
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  intro k
  induction k with
  | zero =>
    intro best bl i r hk hbest h
    rw [responder.store.Server.best_zone_loop] at h
    have : ¬ i < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    refine ⟨bl, fun b hb => ?_, fun hb j hj _ => hbest.2 hb j hj (by omega)⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hbest.1 b hb
    exact ⟨h1, h2, h3, h4, fun j hj _ => h5 j hj (by omega)⟩
  | succ k ih =>
    intro best bl i r hk hbest h
    rw [responder.store.Server.best_zone_loop] at h
    by_cases hlt : i < s.zones_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      refine ⟨bl, fun b hb => ?_, fun hb j hj _ => hbest.2 hb j hj (by simp only [UScalar.lt_equiv] at hlt; omega)⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hbest.1 b hb
      exact ⟨h1, h2, h3, h4, fun j hj _ => h5 j hj (by simp only [UScalar.lt_equiv] at hlt; omega)⟩
    have hi : i.val < s.zones_len.val := by simpa using hlt
    obtain ⟨hil, hzr⟩ := zone_view MI hlaw hg i hi
    simp only [hlt, ↓reduceIte, hzr, bind_ok] at h
    obtain ⟨⟨b1, l1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v := add_val hi1
    apply ih b1 l1 i1 r (by simp at hi1v; omega) ?_ h
    have hor := origin_at MI hg i.val hil
    -- the zone row `i` and the name
    have hkeep : ∀ (hnot : ((zoneRows MI s)[i.val]).class = cls →
        Dns.Name.AtOrBelow n (originOf MI s i.val hil) → best ≠ none ∧
          ∀ b, best = some b → (originOf MI s i.val hil).length ≤ bl.val),
        BestSoFar MI s cls n best bl i1.val := by
      intro hnot
      have e : i1.val = i.val + 1 := by simpa using hi1v
      refine ⟨fun b hb => ?_, fun hb j hj hji hc hbl => ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hbest.1 b hb
        refine ⟨h1, h2, h3, h4, fun j hj hji hc hbl => ?_⟩
        by_cases hje : j = i.val
        · subst hje; exact (hnot hc hbl).2 b hb
        · exact h5 j hj (by omega) hc hbl
      · by_cases hje : j = i.val
        · subst hje; exact (hnot hc hbl).1 hb
        · exact hbest.2 hb j hj (by omega) hc hbl
    split at hp
    · rename_i hc
      have hc' : ((zoneRows MI s)[i.val]).class = cls := by simpa using hc
      obtain ⟨o1, ho1, hp⟩ := bind_eq_ok hp
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨c1, hc1, hp⟩ := bind_eq_ok hp
      obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n (originOf MI s i.val hil) _ _ hv
        hor.1 hx (drop_of_nameAt oc hov hor)
      rw [hcb, ok.injEq] at hc1; subst hc1
      split at hp
      · rename_i hb1
        obtain ⟨l2, hl2, hp⟩ := bind_eq_ok hp
        obtain ⟨l3, hl3, hl3v⟩ := DnsEngineNames.zones_labels_rfc oc _ (originOf MI s i.val hil) _ hor.1
          (drop_of_nameAt oc hov hor)
        rw [hl3, ok.injEq] at hl2; subst hl2
        obtain ⟨bt, hbt, hp⟩ := bind_eq_ok hp
        have hbl1 := hcv.mp hb1
        split at hp
        · rename_i hbt1
          rw [ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          have e : i1.val = i.val + 1 := by simpa using hi1v
          refine ⟨fun b hb => ?_, fun hb => by cases hb⟩
          simp only [Option.some.injEq] at hb; subst hb
          refine ⟨hil, hc', hbl1, hl3v, fun j hj hji hcj hblj => ?_⟩
          by_cases hje : j = i.val
          · subst hje; omega
          · cases best with
            | none => exact absurd hblj (hbest.2 rfl j hj (by omega) hcj)
            | some b0 =>
              obtain ⟨-, -, -, -, h5⟩ := hbest.1 b0 rfl
              have := h5 j hj (by omega) hcj hblj
              simp only [ok.injEq] at hbt; subst hbt
              simp only [decide_eq_true_eq, gt_iff_lt] at hbt1
              have : bl.val < l3.val := by scalar_tac
              omega
        · rename_i hbt1
          rw [ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          apply hkeep
          intro _ _
          cases best with
          | none => simp only [ok.injEq] at hbt; subst hbt; simp at hbt1
          | some b0 =>
            refine ⟨by simp, fun b hb => ?_⟩
            simp only [Option.some.injEq] at hb; subst hb
            simp only [ok.injEq] at hbt; subst hbt
            simp only [decide_eq_true_eq, gt_iff_lt, not_lt] at hbt1
            have : l3.val ≤ bl.val := by scalar_tac
            omega
      · rename_i hb1
        rw [ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact hkeep (fun _ hbl => absurd (hcv.mpr hbl) (by simpa using hb1))
    · rename_i hc
      rw [ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact hkeep (fun hc' _ => absurd (by simpa using hc') hc)


/-- `best_zone`: the zone row of the class at or above the name with the
most labels, or none when no zone row of the class is at or above it. -/
theorem best_zone_full (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (a : Usize) (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {r : Option Usize}
    (h : responder.store.Server.best_zone MI s x a cls = ok r) :
    ∃ bl : Usize, BestSoFar MI s cls n r bl (zoneRows MI s).length :=
  best_zone_loop_spec MI hlaw hg x a cls n rest hv hx _ none 0#usize 0#usize r le_rfl
    ⟨fun _ h => (by cases h), fun _ j _ hj => absurd hj (by simp)⟩ h


/-! ## `node`: a name with data in its zone -/

theorem i32_add_val {x y z : I32} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := IScalar.add_equiv x y; simp only [h] at this; exact this.2.1

/-- The name `m` in line at `at_` of the staged octets. -/
def StagedName (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ : Usize)
    (m : Dns.Name) : Prop :=
  ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
    Dns.Wire.At (wireOf (st.val.take rp.staged.val)) at_.val m.flat

theorem StagedName.moves (hlaw : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {at_ : Usize} {m : Dns.Name} (h : StagedName MI s rp at_ m)
    (hm : Moves MI rp.staged.val s rp s' rp') : StagedName MI s' rp' at_ m := by
  intro st' h'
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  obtain ⟨st'', h'', -, htk⟩ := hm.keeps.stage hst
  rw [h', ok.injEq] at h''; subst h''
  have h1 := h st hst
  rw [← htk] at h1
  exact at_take_mono hm.staged h1

theorem StagedName.head {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ : Usize}
    {m : Dns.Name} (h : StagedName MI s rp at_ m) (c : U16) (a b : Bool) :
    StagedName MI s { rp with rcode := c, aa := a, blocked := b } at_ m := h

theorem keeps_rows {k : Nat} {s s' : responder.Server M Z R B O S X} (h : Keeps MI k s s') :
    recordRows MI s' = recordRows MI s ∧ octetsOf MI s' = octetsOf MI s ∧ s'.records_len = s.records_len ∧
      s'.zones_len = s.zones_len := by
  obtain ⟨t, t2, rfl, -, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- An RR of a row of zone `z` owned by `m` that QTYPE `qtype` selects. -/
def SelRR (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (qtype : U16) (m : Dns.Name)
    (x : Dns.RR) : Prop :=
  ∃ r ∈ rows, rrOf o r = some x ∧ r.zone = z ∧ Dns.QuestionSelectsType qtype.val r.kind.val ∧
    Dns.Name.Equiv x.name m

/-- Every RR of a row of `rows` of zone `z` owned by `m` that QTYPE `qtype`
selects has a copy in `A`. -/
def SelIn (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (qtype : U16) (m : Dns.Name)
    (A : List Dns.RR) : Prop :=
  ∀ r ∈ rows, ∀ y, rrOf o r = some y → r.zone = z → Dns.QuestionSelectsType qtype.val r.kind.val →
    Dns.Name.Equiv y.name m → ∃ x ∈ A, Dns.SameRR x y

theorem selIn_mono {rows : List responder.RecordRow} {o : Dns.Bytes} {z : Usize} {qtype : U16}
    {m : Dns.Name} {A A' : List Dns.RR} (h : SelIn rows o z qtype m A) (hA : ∀ x ∈ A, x ∈ A') :
    SelIn rows o z qtype m A' := fun r hr y hy hz hs he => by
  obtain ⟨x, hx, hxy⟩ := h r hr y hy hz hs he; exact ⟨x, hA x hx, hxy⟩

/-- `add` to the answer section, owner the row's own, with the answer
section's RRs: they gain the row's RR. -/
theorem add_answer_ainv (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (i : Usize) (hi : i.val < s.records_len.val)
    {r : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp .Answer i .Own = ok (r, s', rp')) :
    Moves MI rp.staged.val s rp s' rp' ∧ SameHead rp rp' ∧
    ∀ d, r = .Ok d → ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y ∧
      AInv MI config held .Answer (A ++ [y]) s' rp' ∧
      d.val + ((recordRows MI s)[i.val]'hil).data_len.val = rp'.staged.val ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp'.staged.val)) d.val (Dns.flatRData y.rdata) := by
  obtain ⟨hg, hd, L, hb, hf, ho, ha⟩ := hI
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := add_moves MI hlaw s rp .Answer i .Own rp.staged.val le_rfl Ls hLs h
  obtain ⟨hg', hd'⟩ := keeps_good MI hmv.keeps hg
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg rp L .Answer i .Own [] hi hb ho
    (fun a l h => by cases h) h
  refine ⟨hmv, ⟨e1, e2, e3⟩, fun d hdd => ?_⟩
  obtain ⟨hil, y, hy, hb', hdl, hat⟩ := hadd d hdd
  have hyh := held_of_row MI s i.val hil hy
  rw [hd] at hyh
  refine ⟨hil, y, hy, ⟨hg', by rw [hd', hd], _, hb', allFrom_add hf (Or.inl ⟨y, hyh, rfl⟩) (by simp [rank]),
    open_add _ ho, ?_⟩, hdl, hat⟩
  show L.an ++ [{ y with «name» := y.name }] = A ++ [y]
  rw [ha]

/-- The end of `node`'s scan (node_loop0): NODATA with the zone's SOA when nothing
was added, otherwise the additional addresses; the answer section as it is. -/
theorem node_loop0_end (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {held : List Dns.RR}
    {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (z at_ : Usize) (qtype : U16) (fresh : Bool)
    (hz : z.val < s.zones_len.val) (added : I32) (i : Usize) (hi : s.records_len.val ≤ i.val)
    {r s' rp'} (h : responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp')) :
    ∀ st, r = .Ok st → st = .Done ∧ ∃ ph, AInv MI config held ph A s' rp' ∧
      rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
      (added = 0#i32 → rp'.rcode = responder.write.NOERROR) ∧ (added ≠ 0#i32 → rp'.rcode = rp.rcode) := by
  intro st hst
  rw [responder.resolve.Server.node_loop0] at h
  simp only [lt_false hi, ↓reduceIte] at h
  split at h
  · rename_i h0
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨-, hn1⟩ := negative_ainv MI hlaw hI (by simp [rank]) z hz _ h1
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      cases hst
      obtain ⟨I1, hrc, haa, hbl⟩ := hn1 (branch_cont hcf)
      exact ⟨rfl, _, I1, haa, hbl, fun _ => hrc, fun h' => absurd h0 h'⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      cases hst
  · rename_i h0
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨⟨e1, e2, e3⟩, hn1⟩ := additional_ainv MI hlaw hI h1
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      cases hst
      exact ⟨rfl, _, hn1 (branch_cont hcf), e2, e3, fun h' => absurd h' h0, fun _ => e1⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      cases hst

/-- The end of `node`'s scan (node_loop1): NODATA with the zone's SOA when nothing
was added, otherwise the additional addresses; the answer section as it is. -/
theorem node_loop1_end (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {held : List Dns.RR}
    {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (z at_ : Usize) (qtype : U16) (fresh : Bool)
    (hz : z.val < s.zones_len.val) (added : I32) (i : Usize) (hi : s.records_len.val ≤ i.val)
    {r s' rp'} (h : responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp')) :
    ∀ st, r = .Ok st → st = .Done ∧ ∃ ph, AInv MI config held ph A s' rp' ∧
      rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
      (added = 0#i32 → rp'.rcode = responder.write.NOERROR) ∧ (added ≠ 0#i32 → rp'.rcode = rp.rcode) := by
  intro st hst
  rw [responder.resolve.Server.node_loop1] at h
  simp only [lt_false hi, ↓reduceIte] at h
  split at h
  · rename_i h0
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨-, hn1⟩ := negative_ainv MI hlaw hI (by simp [rank]) z hz _ h1
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      cases hst
      obtain ⟨I1, hrc, haa, hbl⟩ := hn1 (branch_cont hcf)
      exact ⟨rfl, _, I1, haa, hbl, fun _ => hrc, fun h' => absurd h0 h'⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      cases hst
  · rename_i h0
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨⟨e1, e2, e3⟩, hn1⟩ := additional_ainv MI hlaw hI h1
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      cases hst
      exact ⟨rfl, _, hn1 (branch_cont hcf), e2, e3, fun h' => absurd h' h0, fun _ => e1⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      cases hst


theorem sameRR_refl' (a : Dns.RR) : Dns.SameRR a a := ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩

/-- `node`'s scan (node_loop0) never goes on to another name. -/
theorem node_loop0_no_next (hlaw : DnsResponderArena.MemoryLawful MI) (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ a l, r ≠ .Ok (.Next a l) := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val ≤ i.val →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ a l, r ≠ .Ok (.Next a l) := by
    intro s rp added i r s' rp' hi h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false hi, ↓reduceIte] at h
    intro a l
    split at h
    all_goals
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        simp
  intro n
  induction n with
  | zero => intro s rp added i r s' rp' hn h; exact hend s rp added i r s' rp' (by omega) h
  | succ n ih =>
    intro s rp added i r s' rp' hn h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨row, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨oc, -, h⟩ := bind_eq_ok h
      obtain ⟨st, -, h⟩ := bind_eq_ok h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      split at h
      · split at h
        all_goals
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, -, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            have hrl : s1.records_len = s.records_len := by
              first
                | exact (keeps_rows MI (add_moves MI hlaw s rp _ _ _ 0 (Nat.zero_le _) _
                    (stageLen_of MI hlaw s).choose_spec h1).1.keeps).2.2.1
                | exact (keeps_rows MI (add_once_moves MI hlaw 0 _ s rp _ (Nat.zero_le _)
                    (stageLen_of MI hlaw s).choose_spec h1).keeps).2.2.1
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hrl]; omega) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            intro a l; simp
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      exact ih s rp added i1 r s' rp' (by omega) h

/-- `node`'s scan (node_loop1) never goes on to another name. -/
theorem node_loop1_no_next (hlaw : DnsResponderArena.MemoryLawful MI) (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ a l, r ≠ .Ok (.Next a l) := by
  have hfin : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) {T : Type}
      (k : Result ((core.result.Result T responder.resolve.Full) × responder.Server M Z R B O S X ×
        responder.write.Reply)) r s' rp',
      (do
        let (r, self1, reply1) ← k
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok responder.resolve.Step.Done, self1, reply1)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            responder.resolve.Step (core.convert.FromSame responder.resolve.Full) residual
          ok (r1, self1, reply1)) = ok (r, s', rp') → ∀ a l, r ≠ .Ok (.Next a l) := by
    intro s rp T k r s' rp' h a l
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      simp
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val ≤ i.val →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ a l, r ≠ .Ok (.Next a l) := by
    intro s rp added i r s' rp' hi h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [lt_false hi, ↓reduceIte] at h
    intro a l
    split at h
    all_goals
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        simp
  intro n
  induction n with
  | zero => intro s rp added i r s' rp' hn h; exact hend s rp added i r s' rp' (by omega) h
  | succ n ih =>
    intro s rp added i r s' rp' hn h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨row, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨oc, -, h⟩ := bind_eq_ok h
      obtain ⟨st, -, h⟩ := bind_eq_ok h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      split at h
      · split at h
        all_goals
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, -, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            have hrl : s1.records_len = s.records_len := by
              first
                | exact (keeps_rows MI (add_moves MI hlaw s rp _ _ _ 0 (Nat.zero_le _) _
                    (stageLen_of MI hlaw s).choose_spec h1).1.keeps).2.2.1
                | exact (keeps_rows MI (add_once_moves MI hlaw 0 _ s rp _ (Nat.zero_le _)
                    (stageLen_of MI hlaw s).choose_spec h1).keeps).2.2.1
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hrl]; omega) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            intro a l; simp
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      exact ih s rp added i1 r s' rp' (by omega) h

/-- A CNAME row of zone `z` owned by `m`. -/
def CnameAt (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (m : Dns.Name) : Prop :=
  ∃ r ∈ rows, ∃ y, rrOf o r = some y ∧ r.zone = z ∧ r.kind = responder.store.CNAME ∧ Dns.Name.Equiv y.name m

/-! ## `same_data`: the same RDATA, as `RData.canon` compares it -/

/-- Two RDATAs of one format with the same octets are the same RDATA. -/
theorem flat_inj {fmt : Dns.RDataFormat} {r1 r2 : Dns.RData} (h1 : Dns.Wire.RData.Fits fmt r1)
    (h2 : Dns.Wire.RData.Fits fmt r2) (he : Dns.flatRData r1 = Dns.flatRData r2) : r1 = r2 := by
  obtain ⟨t1, e1⟩ := Dns.Wire.decodeRData_enc (Dns.flatRData r1) false [] fmt r1 h1 (s := 0)
    (Dns.Wire.at_whole _)
  obtain ⟨t2, e2⟩ := Dns.Wire.decodeRData_enc (Dns.flatRData r1) false [] fmt r2 h2 (s := 0)
    (by rw [he]; exact Dns.Wire.at_whole _)
  rw [← he, e1] at e2
  simp only [Except.ok.injEq, Prod.mk.injEq] at e2
  exact e2.1

/-- The octets at `a` of `x` and at `b` of `y` agree for `alen` octets. -/
theorem same_octets_loop_true (x y : Slice U8) (a alen b : Usize) :
    ∀ k (i : Usize), alen.val - i.val ≤ k →
      responder.store.same_octets_loop x a alen y b i = ok true →
      ∀ j, i.val ≤ j → j < alen.val →
        Dns.octet (wireOf x.val) (a.val + j) = Dns.octet (wireOf y.val) (b.val + j) := by
  intro k
  induction k with
  | zero =>
    intro i hk h j hj1 hj2; omega
  | succ k ih =>
    intro i hk h j hj1 hj2
    rw [responder.store.same_octets_loop] at h
    split at h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
      have hi1v := add_val hi1
      have hi3v := add_val hi3
      obtain ⟨c1', hc1', hc1v⟩ := octet_spec x i1
      obtain ⟨c2', hc2', hc2v⟩ := octet_spec y i3
      rw [hc1', ok.injEq] at hc1; subst hc1
      rw [hc2', ok.injEq] at hc2; subst hc2
      split at h
      · rw [ok.injEq] at h; cases h
      · rename_i hne
        simp only [bne_iff_ne, ne_eq, not_not] at hne
        obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
        have hi5v := add_one_val hi5
        by_cases hji : j = i.val
        · subst hji
          rw [← hi1v, ← hi3v, ← hc1v, ← hc2v, hne]
        · exact ih i5 (by omega) h j (by omega) hj2
    · rename_i hlt
      have : alen.val ≤ i.val := by simpa using hlt
      omega

/-- Octets that agree one by one, read from two places that hold `p` and
`q` of one length, are the same list. -/
theorem eq_of_octets {x y p q : Dns.Bytes} {a b : Nat} (hp : Dns.Wire.At x a p) (hq : Dns.Wire.At y b q)
    (hl : p.length = q.length)
    (h : ∀ j, j < p.length → Dns.octet x (a + j) = Dns.octet y (b + j)) : p = q := by
  apply List.ext_getElem hl
  intro j h1 h2
  have e1 := Dns.Wire.at_octet hp h1
  have e2 := Dns.Wire.at_octet hq h2
  have := h j h1
  rw [e1, e2] at this
  exact UInt8.toNat_inj.mp this

theorem same_octets_true (x y : Slice U8) (a alen b blen : Usize)
    (h : responder.store.same_octets x a alen y b blen = ok true) :
    alen.val = blen.val ∧ ∀ j, j < alen.val →
      Dns.octet (wireOf x.val) (a.val + j) = Dns.octet (wireOf y.val) (b.val + j) := by
  unfold responder.store.same_octets at h
  split at h
  · rw [ok.injEq] at h; cases h
  · rename_i hne
    simp only [bne_iff_ne, ne_eq, not_not] at hne
    subst hne
    exact ⟨rfl, fun j hj => same_octets_loop_true x y a alen b _ 0#usize le_rfl h j (by simp) hj⟩

/-- The formats whose RDATA is one name (RFC 1035 3.3): NS, MD, MF, CNAME,
MB, MG, MR, PTR. -/
theorem name_format (k c : Nat) (hk : (2 ≤ k ∧ k ≤ 5) ∨ (7 ≤ k ∧ k ≤ 9) ∨ k = 12) :
    ∃ C : Dns.Name → Dns.RData, (∀ n, (C n).canon = C (Dns.Name.canon n)) ∧
      (∀ n, Dns.flatRData (C n) = n.flat) ∧
      ∀ r, Dns.Wire.RData.Fits (Dns.rdataFormat k c) r → ∃ n, r = C n ∧ n.Valid := by
  have key : ∀ (fmt : Dns.RDataFormat) (C : Dns.Name → Dns.RData),
      (∀ n, (C n).canon = C (Dns.Name.canon n)) → (∀ n, Dns.flatRData (C n) = n.flat) →
      (∀ r, Dns.Wire.RData.Fits fmt r → ∃ n, r = C n ∧ n.Valid) → Dns.rdataFormat k c = fmt →
      ∃ C : Dns.Name → Dns.RData, (∀ n, (C n).canon = C (Dns.Name.canon n)) ∧
        (∀ n, Dns.flatRData (C n) = n.flat) ∧
        ∀ r, Dns.Wire.RData.Fits (Dns.rdataFormat k c) r → ∃ n, r = C n ∧ n.Valid := by
    intro fmt C h1 h2 h3 hf; rw [hf]; exact ⟨C, h1, h2, h3⟩
  have ext : ∀ fmt f ns t, (fmt = .ns ∨ fmt = .md ∨ fmt = .mf ∨ fmt = .cname ∨ fmt = .mb ∨ fmt = .mg ∨
      fmt = .mr ∨ fmt = .ptr) → ¬ Dns.Wire.RData.Fits fmt (.fields f ns t) := by
    intro fmt f ns t hfm hf
    rcases hfm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (obtain ⟨-, hl, -⟩ := hf; simp [Dns.Wire.ExtLayout] at hl)
  have one : ∀ (fmt : Dns.RDataFormat) (C : Dns.Name → Dns.RData),
      (fmt = .ns ∨ fmt = .md ∨ fmt = .mf ∨ fmt = .cname ∨ fmt = .mb ∨ fmt = .mg ∨ fmt = .mr ∨ fmt = .ptr) →
      (∀ r, Dns.Wire.RData.Fits fmt r → (∃ n, r = C n ∧ n.Valid) ∨ ∃ f ns t, r = .fields f ns t) →
      ∀ r, Dns.Wire.RData.Fits fmt r → ∃ n, r = C n ∧ n.Valid := by
    intro fmt C hfm h r hr
    rcases h r hr with h | ⟨f, ns, t, rfl⟩
    · exact h
    · exact absurd hr (ext fmt f ns t hfm)
  have hk' : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 12 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key .ns .ns (fun _ => rfl) (fun _ => rfl) (one .ns .ns (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns])
  · exact key .md .md (fun _ => rfl) (fun _ => rfl) (one .md .md (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md])
  · exact key .mf .mf (fun _ => rfl) (fun _ => rfl) (one .mf .mf (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf])
  · exact key .cname .cname (fun _ => rfl) (fun _ => rfl) (one .cname .cname (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (DnsResponderLookupBuilt.rdataFormat_cname c)
  · exact key .mb .mb (fun _ => rfl) (fun _ => rfl) (one .mb .mb (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb])
  · exact key .mg .mg (fun _ => rfl) (fun _ => rfl) (one .mg .mg (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg])
  · exact key .mr .mr (fun _ => rfl) (fun _ => rfl) (one .mr .mr (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg,
        Dns.RRType.mr])
  · exact key .ptr .ptr (fun _ => rfl) (fun _ => rfl) (one .ptr .ptr (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg,
        Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr])


/-- A name at `a` of `x`, read as `zones_same_name_rfc` asks. -/
theorem drop_of_at' {x : Slice U8} {a : Nat} {b : Dns.Bytes} (h : Dns.Wire.At (wireOf x.val) a b) :
    ∃ rest, (x.val.drop a).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = b ++ rest := by
  obtain ⟨post, hp⟩ := h
  exact ⟨post, by simpa [wireOf, List.map_drop] using hp⟩

theorem name_end_at (x : Slice U8) (a : Usize) (n : Dns.Name) (hv : n.Valid)
    (h : Dns.Wire.At (wireOf x.val) a.val n.flat) (hm : a.val + n.flat.length ≤ Usize.max) :
    ∃ e, zones.name_end x a = ok e ∧ e.val = a.val + n.flat.length := by
  unfold zones.name_end
  exact name_end_loop_flat x n a hv.1 h hm

theorem rdataFormat_soa (c : Nat) : Dns.rdataFormat 6 c = .soa := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa]

theorem rdataFormat_minfo (c : Nat) : Dns.rdataFormat 14 c = .minfo := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa,
    Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr,
    Dns.RRType.hinfo, Dns.RRType.minfo]

theorem rdataFormat_mx (c : Nat) : Dns.rdataFormat 15 c = .mx := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa,
    Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr,
    Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx]

theorem soa_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 6 c) r) :
    ∃ mn rn s1 s2 s3 s4 s5, r = .soa mn rn s1 s2 s3 s4 s5 ∧ mn.Valid ∧ rn.Valid := by
  rw [rdataFormat_soa] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, rfl, h⟩
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

theorem minfo_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 14 c) r) :
    ∃ m1 m2, r = .minfo m1 m2 ∧ m1.Valid ∧ m2.Valid := by
  rw [rdataFormat_minfo] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact ⟨_, _, rfl, h⟩
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

theorem mx_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 15 c) r) :
    ∃ p n, r = .mx p n ∧ n.Valid := by
  rw [rdataFormat_mx] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact ⟨_, _, rfl, h⟩
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

theorem flat_pos (n : Dns.Name) : 0 < n.flat.length := by
  rw [Dns.Wire.length_flat]; cases n <;> simp [Dns.Name.wireLength]

/-- `same_data` saying yes: the two RDATAs are the same as `RData.canon`
compares them, and the same RDATA outright for a TYPE whose RDATA is not
compared without case (RFC 1035 3.3, RFC 3597 6). -/
theorem same_data_true (kind : U16) (c : Nat) (x y : Slice U8) (a alen b blen : Usize) (rx ry : Dns.RData)
    (hfx : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) rx)
    (hfy : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) ry)
    (hax : Dns.Wire.At (wireOf x.val) a.val (Dns.flatRData rx)) (hlx : alen.val = (Dns.flatRData rx).length)
    (hay : Dns.Wire.At (wireOf y.val) b.val (Dns.flatRData ry)) (hly : blen.val = (Dns.flatRData ry).length)
    (hmx : a.val + alen.val ≤ Usize.max) (hmy : b.val + blen.val ≤ Usize.max)
    (h : responder.store.same_data kind x a alen y b blen = ok true) :
    rx.canon = ry.canon ∧
      (¬ ((2 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 ∨ kind.val = 14 ∨ kind.val = 15) → rx = ry) := by
  unfold responder.store.same_data at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  unfold responder.store.one_name at hb1
  rw [ok.injEq] at hb1
  split at h
  · rename_i hb
    have hk : (2 ≤ kind.val ∧ kind.val ≤ 5) ∨ (7 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 := by
      subst hb1; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h3
      · left; constructor <;> scalar_tac
      · right; left; constructor <;> scalar_tac
      · right; right; rw [h3]; rfl
    obtain ⟨C, hC, hCf, hCr⟩ := name_format kind.val c hk
    obtain ⟨n1, rfl, hn1⟩ := hCr rx hfx
    obtain ⟨n2, rfl, hn2⟩ := hCr ry hfy
    rw [hCf] at hax hay
    obtain ⟨r1, hr1⟩ := drop_of_at' hax
    obtain ⟨r2, hr2⟩ := drop_of_at' hay
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b n1 n2 r1 r2 hn1 hn2 hr1 hr2
    rw [hres, ok.injEq] at h; subst h
    have he : Dns.Name.canon n1 = Dns.Name.canon n2 := hiff.mp rfl
    refine ⟨by rw [hC, hC, he], fun hnot => absurd ?_ hnot⟩
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
    · left; omega
    · left; omega
    · right; left; exact h3
  · rename_i hb
    have hnb : ¬ ((2 ≤ kind.val ∧ kind.val ≤ 5) ∨ (7 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12) := by
      subst hb1; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      intro hk
      rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩ | k3
      · exact h1 (by scalar_tac) (by scalar_tac)
      · exact h2 (by scalar_tac) (by scalar_tac)
      · exact h3 (by scalar_tac)
    split at h
    · rename_i hsm
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hsm
      have hk6 : kind.val = 6 ∨ kind.val = 14 := by
        rcases hsm with h1 | h1
        · left; rw [h1]; exact SOA_val
        · right; rw [h1]; rfl
      unfold responder.store.same_two_names at h
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
      rcases hk6 with hk6 | hk6
      · -- SOA: two names and five numbers
        rw [hk6] at hfx hfy
        obtain ⟨mn, rn, s1, s2, s3, s4, s5, rfl, hmn, hrn⟩ := soa_shape hfx
        obtain ⟨mn', rn', t1, t2, t3, t4, t5, rfl, hmn', hrn'⟩ := soa_shape hfy
        simp only [Dns.flatRData, List.append_assoc] at hax hay hlx hly
        obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
        obtain ⟨hax2, hax3⟩ := Dns.Wire.at_append.mp hax2
        obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
        obtain ⟨hay2, hay3⟩ := Dns.Wire.at_append.mp hay2
        obtain ⟨r1, hr1⟩ := drop_of_at' hax1
        obtain ⟨r2, hr2⟩ := drop_of_at' hay1
        obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b mn mn' r1 r2 hmn hmn' hr1 hr2
        rw [hres, ok.injEq] at hc1; subst hc1
        split at h
        swap
        · rw [ok.injEq] at h; cases h
        rename_i hc1
        obtain ⟨a2, ha2, ha2v⟩ := name_end_at x a mn hmn hax1 (by simp only [List.length_append] at hlx; omega)
        obtain ⟨b2, hb2, hb2v⟩ := name_end_at y b mn' hmn' hay1 (by simp only [List.length_append] at hly; omega)
        obtain ⟨a2', ha2', h⟩ := bind_eq_ok h
        rw [ha2, ok.injEq] at ha2'; subst ha2'
        obtain ⟨b2', hb2', h⟩ := bind_eq_ok h
        rw [hb2, ok.injEq] at hb2'; subst hb2'
        rw [← ha2v] at hax2 hax3; rw [← hb2v] at hay2 hay3
        obtain ⟨q1, hq1⟩ := drop_of_at' hax2
        obtain ⟨q2, hq2⟩ := drop_of_at' hay2
        obtain ⟨res2, hres2, hiff2⟩ := DnsEngineNames.zones_same_name_rfc x y a2 b2 rn rn' q1 q2 hrn hrn' hq1 hq2
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
        rw [hres2, ok.injEq] at hc2; subst hc2
        split at h
        swap
        · rw [ok.injEq] at h; cases h
        rename_i hc2
        split at h
        · rename_i h14; exfalso
          have : kind.val = 14 := by rw [h14]; rfl
          omega
        obtain ⟨a3, ha3, ha3v⟩ := name_end_at x a2 rn hrn hax2
          (by simp only [List.length_append] at hlx; omega)
        obtain ⟨b3, hb3, hb3v⟩ := name_end_at y b2 rn' hrn' hay2
          (by simp only [List.length_append] at hly; omega)
        obtain ⟨a3', ha3', h⟩ := bind_eq_ok h
        rw [ha3, ok.injEq] at ha3'; subst ha3'
        obtain ⟨b3', hb3', h⟩ := bind_eq_ok h
        rw [hb3, ok.injEq] at hb3'; subst hb3'
        obtain ⟨i, hi, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        have hiv := sub_val hi
        have hi1v := sub_val hi1
        have hi2v := sub_val hi2
        have hi3v := sub_val hi3
        obtain ⟨heql, hoct⟩ := same_octets_true x y a3 i1 b3 i3 h
        rw [← ha3v] at hax3; rw [← hb3v] at hay3
        simp only [List.length_append] at hlx hly
        have htl : ([s1, s2, s3, s4, s5].flatMap fun n => Dns.beBytes 4 n.val) =
            ([t1, t2, t3, t4, t5].flatMap fun n => Dns.beBytes 4 n.val) := by
          refine eq_of_octets hax3 hay3 ?_ ?_
          · simp [Dns.Wire.length_beBytes]
          · intro j hj
            have hj' : j < i1.val := by
              have : i1.val = ([s1, s2, s3, s4, s5].flatMap fun n => Dns.beBytes 4 n.val).length := by omega
              omega
            exact hoct j hj'
        have hz : Dns.RData.soa mn rn t1 t2 t3 t4 t5 = Dns.RData.soa mn rn s1 s2 s3 s4 s5 := by
          refine flat_inj (fmt := .soa)
            (show Dns.Wire.RData.Fits .soa (.soa mn rn t1 t2 t3 t4 t5) from ⟨hmn, hrn⟩)
            (show Dns.Wire.RData.Fits .soa (.soa mn rn s1 s2 s3 s4 s5) from ⟨hmn, hrn⟩) ?_
          show mn.flat ++ rn.flat ++ _ = mn.flat ++ rn.flat ++ _
          rw [htl]
        simp only [Dns.RData.soa.injEq] at hz
        obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl⟩ := hz
        have he1 : Dns.Name.canon mn = Dns.Name.canon mn' := hiff.mp hc1
        have he2 : Dns.Name.canon rn = Dns.Name.canon rn' := hiff2.mp hc2
        refine ⟨by simp only [Dns.RData.canon, he1, he2], fun hnot => absurd (Or.inl ⟨by omega, by omega⟩) hnot⟩
      · -- MINFO: two names
        rw [hk6] at hfx hfy
        obtain ⟨m1, m2, rfl, hm1, hm2⟩ := minfo_shape hfx
        obtain ⟨m1', m2', rfl, hm1', hm2'⟩ := minfo_shape hfy
        simp only [Dns.flatRData] at hax hay hlx hly
        obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
        obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
        obtain ⟨r1, hr1⟩ := drop_of_at' hax1
        obtain ⟨r2, hr2⟩ := drop_of_at' hay1
        obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b m1 m1' r1 r2 hm1 hm1' hr1 hr2
        rw [hres, ok.injEq] at hc1; subst hc1
        split at h
        swap
        · rw [ok.injEq] at h; cases h
        rename_i hc1
        obtain ⟨a2, ha2, ha2v⟩ := name_end_at x a m1 hm1 hax1 (by simp only [List.length_append] at hlx; omega)
        obtain ⟨b2, hb2, hb2v⟩ := name_end_at y b m1' hm1' hay1 (by simp only [List.length_append] at hly; omega)
        obtain ⟨a2', ha2', h⟩ := bind_eq_ok h
        rw [ha2, ok.injEq] at ha2'; subst ha2'
        obtain ⟨b2', hb2', h⟩ := bind_eq_ok h
        rw [hb2, ok.injEq] at hb2'; subst hb2'
        rw [← ha2v] at hax2; rw [← hb2v] at hay2
        obtain ⟨q1, hq1⟩ := drop_of_at' hax2
        obtain ⟨q2, hq2⟩ := drop_of_at' hay2
        obtain ⟨res2, hres2, hiff2⟩ := DnsEngineNames.zones_same_name_rfc x y a2 b2 m2 m2' q1 q2 hm2 hm2' hq1 hq2
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
        rw [hres2, ok.injEq] at hc2; subst hc2
        split at h
        swap
        · rw [ok.injEq] at h; cases h
        rename_i hc2
        have he1 : Dns.Name.canon m1 = Dns.Name.canon m1' := hiff.mp hc1
        have he2 : Dns.Name.canon m2 = Dns.Name.canon m2' := hiff2.mp hc2
        exact ⟨by simp only [Dns.RData.canon, he1, he2], fun hnot => absurd (Or.inr (Or.inr (Or.inl hk6))) hnot⟩
    · rename_i hsm
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsm
      split at h
      · -- MX: a preference and a name
        rename_i hmx15
        have hk15 : kind.val = 15 := by rw [hmx15]; unfold responder.store.MX; rfl
        rw [hk15] at hfx hfy
        obtain ⟨p, n, rfl, hn⟩ := mx_shape hfx
        obtain ⟨p', n', rfl, hn'⟩ := mx_shape hfy
        simp only [Dns.flatRData] at hax hay hlx hly
        have hbl : ∀ q : Fin (2 ^ 16), (Dns.beBytes 2 q.val).length = 2 := fun q => by simp [Dns.Wire.length_beBytes]
        simp only [List.length_append, hbl] at hlx hly
        have hp1 := flat_pos n
        have hp2 := flat_pos n'
        unfold responder.store.same_mx at h
        split at h
        · rename_i hsmall
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hsmall
          exfalso
          rcases hsmall with h1 | h1 <;> scalar_tac
        obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
        obtain ⟨b1', hb1', h⟩ := bind_eq_ok h
        obtain ⟨o4, ho4, h⟩ := bind_eq_ok h
        have ha1v := add_val ha1
        have hb1v := add_val hb1'
        obtain ⟨o1', ho1', ho1v⟩ := octet_spec x a
        obtain ⟨o2', ho2', ho2v⟩ := octet_spec y b
        obtain ⟨o3', ho3', ho3v⟩ := octet_spec x a1
        obtain ⟨o4', ho4', ho4v⟩ := octet_spec y b1'
        rw [ho1', ok.injEq] at ho1; subst ho1
        rw [ho2', ok.injEq] at ho2; subst ho2
        rw [ho3', ok.injEq] at ho3; subst ho3
        rw [ho4', ok.injEq] at ho4; subst ho4
        split at h
        · rw [ok.injEq] at h; cases h
        rename_i hne
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hne
        obtain ⟨he0, he1⟩ := hne
        obtain ⟨a6, ha6, h⟩ := bind_eq_ok h
        obtain ⟨b6, hb6, h⟩ := bind_eq_ok h
        have ha6v := add_val ha6
        have hb6v := add_val hb6
        obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
        obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
        rw [hbl] at hax2 hay2
        have ha6' : a6.val = a.val + 2 := by rw [ha6v]; rfl
        have hb6' : b6.val = b.val + 2 := by rw [hb6v]; rfl
        rw [← ha6'] at hax2; rw [← hb6'] at hay2
        obtain ⟨q1, hq1⟩ := drop_of_at' hax2
        obtain ⟨q2, hq2⟩ := drop_of_at' hay2
        obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a6 b6 n n' q1 q2 hn hn' hq1 hq2
        rw [hres, ok.injEq] at h; subst h
        have hpp : Dns.beBytes 2 p.val = Dns.beBytes 2 p'.val := by
          refine eq_of_octets hax1 hay1 (by rw [hbl, hbl]) ?_
          intro j hj
          rw [hbl] at hj
          have hj' : j = 0 ∨ j = 1 := by omega
          rcases hj' with rfl | rfl
          · simp only [Nat.add_zero]; rw [← ho1v, ← ho2v, he0]
          · have e1 : a1.val = a.val + 1 := by rw [ha1v]; rfl
            have e2 : b1'.val = b.val + 1 := by rw [hb1v]; rfl
            rw [← e1, ← e2, ← ho3v, ← ho4v, he1]
        have hz : Dns.RData.mx p' n = Dns.RData.mx p n := by
          refine flat_inj (fmt := .mx) (show Dns.Wire.RData.Fits .mx (.mx p' n) from hn)
            (show Dns.Wire.RData.Fits .mx (.mx p n) from hn) ?_
          show Dns.beBytes 2 p'.val ++ n.flat = Dns.beBytes 2 p.val ++ n.flat
          rw [hpp]
        simp only [Dns.RData.mx.injEq] at hz
        obtain ⟨rfl, -⟩ := hz
        have he : Dns.Name.canon n = Dns.Name.canon n' := hiff.mp rfl
        exact ⟨by simp only [Dns.RData.canon, he], fun hnot => absurd (Or.inr (Or.inr (Or.inr hk15))) hnot⟩
      · -- every other TYPE: the same octets
        obtain ⟨hl, hoct⟩ := same_octets_true x y a alen b blen h
        have hfe : Dns.flatRData rx = Dns.flatRData ry :=
          eq_of_octets hax hay (by omega) (fun j hj => hoct j (by omega))
        have hr := flat_inj hfx hfy hfe
        subst hr
        exact ⟨rfl, fun _ => rfl⟩


/-! ## `add_once`: a zone row in the answer section once -/

/-- `same_as_row` saying yes: the staged record and the zone row stand for
the same RR (`SameRR`, RFC 2181 5). -/
theorem same_as_row_true (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {k : Nat}
    {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR} (hr : RowFlat (st.val.take k) r x)
    {row : responder.RecordRow} {y : Dns.RR}
    (hy : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.same_as_row MI s r row = ok true) : Dns.SameRR x y := by
  obtain ⟨hk41, htype, hcls, httl, hnend, hnat, hdend, hdat, hdle, hxv, hfits⟩ := hr
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨sec, st0, hsec, hst0, -, -, hroom, hmax⟩ := hg.sizes.arenas
  rw [hst, ok.injEq] at hst0; subst hst0
  have hlim := hg.sizes.octets
  have hoclen : (octetsOf MI s).length = oc.val.length := by rw [hov, wireOf_length]
  unfold responder.resolve.Server.same_as_row at h
  split at h
  · rw [ok.injEq] at h; cases h
  rename_i hc
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hc
  obtain ⟨hck, hcc⟩ := hc
  obtain ⟨st', hst', h⟩ := bind_eq_ok h
  rw [hst, ok.injEq] at hst'; subst hst'
  obtain ⟨o', ho', h⟩ := bind_eq_ok h
  rw [hoc, ok.injEq] at ho'; subst ho'
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨rest1, hrest1⟩ := drop_of_at hnat
  obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_same_name_rfc st oc _ _ x.name y.name _ _ hxv hy.owner.1
    hrest1 (drop_of_nameAt oc hov hy.owner)
  rw [hcb, ok.injEq] at hb; subst hb
  split at h
  swap
  · rw [ok.injEq] at h; cases h
  rename_i hcb'
  have hname : Dns.Name.Equiv x.name y.name := hcv.mp hcb'
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hiv : i.val = r.data.end.val - r.data.start.val := by
    unfold fictionet_codec.parse.Span.len at hi
    simp only [lift, bind_ok, ok.injEq] at hi
    rw [← hi, DnsEncWalk.usize_sat_val]
  obtain ⟨hyt, hyc, -⟩ := rrOf_fields hy.rr
  have hfy := (rowOk_rrFits hy hlim).1.2.2.1
  rw [hyt, hyc, fin16_val, fin16_val] at hfy
  have hfx : Dns.Wire.RData.Fits (Dns.rdataFormat row.kind.val row.class.val) x.rdata := by
    rw [← hck, ← hcc, ← htype, ← hcls]; exact hfits
  have hylen : row.data_len.val = (Dns.flatRData y.rdata).length := by
    have := congrArg List.length hy.flat
    have hd := hy.data
    simp only [Dns.slice, List.length_take, List.length_drop] at this
    omega
  have hPl : (st.val.take k).length ≤ st.length := by simp [Slice.length]
  have hax : Dns.Wire.At (wireOf st.val) r.data.start.val (Dns.flatRData x.rdata) :=
    at_prefix (List.take_prefix _ _) hdat
  have hay : Dns.Wire.At (wireOf oc.val) row.data.val (Dns.flatRData y.rdata) := by
    rw [← hov]; exact at_of_slice hy.flat
  obtain ⟨hcan, heq⟩ := same_data_true row.kind row.class.val st oc r.data.start i row.data row.data_len
    x.rdata y.rdata hfx hfy hax (by rw [hiv, hdend]; omega) hay hylen
    (by
      rw [hiv]
      have h1 := hdle
      have h2 : (st.val.take k).length ≤ st.val.length := by simp
      have h3 : st.length = st.val.length := rfl
      omega)
    (by have := hy.data; omega) h
  have htv : x.type = y.type := by
    apply Fin.ext; rw [hyt, fin16_val, htype, hck]
  have hcv' : x.rclass = y.rclass := by
    apply Fin.ext; rw [hyc, fin16_val, hcls, hcc]
  have hrd : (x.type.val = 24 ∨ x.type.val = 46 ∨ x.type.val = 30) → x.rdata = y.rdata := by
    intro ht
    apply heq
    rw [htype, hck] at ht
    omega
  refine ⟨⟨hname, hcv', htv, ?_, fun h30 => hrd (Or.inr (Or.inr h30))⟩, hcan⟩
  unfold Dns.RR.covered
  rw [← htv]
  split
  · rename_i h2446
    rw [hrd (by rcases h2446 with h | h <;> simp [h])]
  · rfl


theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ n (h1 : n < l1.length) (h2 : n < l2.length), R (l1[n]'h1) (l2[n]'h2)
  | _, _, .nil, n, h1, _ => absurd h1 (by simp)
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ hl, n + 1, h1, h2 => forall₂_getElem hl n (by simpa using h1) (by simpa using h2)

/-- `add_once` of zone row `d`, with the answer section's RRs: the row's RR
`y` is already there (a SameRR copy, RFC 2181 5: "servers should suppress
such duplicates") and nothing changes, or it goes at the end. -/
theorem add_once_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (d : Usize) (hd : d.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) :
    SameHead rp rp' ∧ Moves MI rp.staged.val s rp s' rp' ∧
    (r = .Ok () → ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y ∧
      ((AInv MI config held .Answer A s' rp' ∧ ∃ x ∈ A, Dns.SameRR x y) ∨
        AInv MI config held .Answer (A ++ [y]) s' rp')) := by
  have hmv := add_once_moves MI hlaw rp.staged.val _ s rp d le_rfl (stageLen_of MI hlaw s).choose_spec h
  refine ⟨?_, hmv, ?_⟩
  · exact (DnsResponderLookupBuilt.add_once_inv MI hlaw hI.toInv d hd h).1
  have hg := hI.good
  obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) d hd
  unfold responder.resolve.Server.add_once at h
  obtain ⟨row, hrow', h⟩ := bind_eq_ok h
  rw [hrec, ok.injEq] at hrow'; subst hrow'
  have hI' := hI
  obtain ⟨-, -, L, hb, hf, ho, ha⟩ := hI'
  obtain ⟨st, rows, hst, hrows, hstg, hA, -, -, -, hcnt, fA, -, -, -⟩ := hb
  suffices H : ∀ m (n : Usize) r s' rp', rp.answers.val - n.val ≤ m →
      responder.resolve.Server.add_once_loop MI s rp d ((recordRows MI s)[d.val]'hil) n = ok (r, s', rp') →
      r = .Ok () → ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR),
        rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y ∧
        ((AInv MI config held .Answer A s' rp' ∧ ∃ x ∈ A, Dns.SameRR x y) ∨
          AInv MI config held .Answer (A ++ [y]) s' rp') from H _ 0#usize r s' rp' le_rfl h
  intro m
  induction m with
  | zero =>
    intro n r s' rp' hn h hr
    rw [responder.resolve.Server.add_once_loop] at h
    simp only [lt_false (by omega : rp.answers.val ≤ n.val), ↓reduceIte] at h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨-, -, hadd⟩ := add_answer_ainv MI hlaw hI d hd h1
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hil', y', hy', I1, -, -⟩ := hadd _ (branch_cont hcf)
      exact ⟨hil', y', hy', Or.inr I1⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      cases hr
  | succ m ih =>
    intro n r s' rp' hn h hr
    rw [responder.resolve.Server.add_once_loop] at h
    split at h
    · rename_i hlt
      have hnl : n.val < rp.answers.val := by simpa using hlt
      have hnr : n.val < rows.length := by have := optN_le rp; omega
      obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
      rw [row_spec MI s rows hrows n hnr, ok.injEq] at hr0; subst hr0
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      split at h
      · rename_i hbt
        subst hbt
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        have hsl : n.val < (rows.val.slice 0 rp.answers.val).length := by
          rw [List.slice_length]; simp [Slice.length] at hnr ⊢; omega
        have hal : n.val < L.an.length := by rw [hA]; exact hnl
        have hrf := forall₂_getElem fA n.val hsl hal
        have e : (rows.val.slice 0 rp.answers.val)[n.val]'hsl = rows.val[n.val]'(by simpa [Slice.length] using hnr) := by
          simp [List.slice]
        rw [e] at hrf
        have hsame := same_as_row_true MI hlaw hg hst hrf hrow hb
        refine ⟨hil, y, hrow.rr, Or.inl ⟨hI, L.an[n.val]'hal, ?_, hsame⟩⟩
        rw [← ha]; exact List.getElem_mem hal
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih n1 r s' rp' (by omega) h hr
    · rename_i hlt
      have hnl : rp.answers.val ≤ n.val := by simpa using hlt
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, -, hadd⟩ := add_answer_ainv MI hlaw hI d hd h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hil', y', hy', I1, -, -⟩ := hadd _ (branch_cont hcf)
        exact ⟨hil', y', hy', Or.inr I1⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        cases hr

/-- `node`'s scan (node_loop0): every row of zone `z` owned by the name `m` that the
QTYPE selects has a SameRR copy in the answer section after it, and the
answer section gains such rows only; RCODE kept, or NOERROR (NODATA). -/
theorem node_loop0_scan (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (A0 : List Dns.RR) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val - i.val ≤ n →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val → StagedName MI s rp at_ m →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val ≤ i.val →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
    intro s rp added i Bs r s' rp' hi hI hz hB hS h st hst
    obtain ⟨hdn, ph, I1, haa, hbl, h0, h1⟩ := node_loop0_end MI hlaw hI z at_ qtype fresh hz added i hi h st hst
    have hlen : (recordRows MI s).length ≤ i.val := by
      rw [recordRows_length MI (hI.good.toW MI none)]; exact hi
    rw [List.take_of_length_le hlen] at hS
    refine ⟨hdn, Bs, ph, I1, hB, hS, haa, hbl, ?_⟩
    by_cases ha0 : added = 0#i32
    · exact Or.inr (h0 ha0)
    · exact Or.inl (h1 ha0)
  intro n
  induction n with
  | zero =>
    intro s rp added i Bs r s' rp' hn hI hz hm hB hS h
    exact hend s rp added i Bs r s' rp' (by omega) hI hz hB hS h
  | succ n ih =>
    intro s rp added i Bs r s' rp' hn hI hz hm hB hS h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i Bs r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hI hz
        hB hS h
    have hi : i.val < s.records_len.val := by simpa using hlt
    have hg := hI.good
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hi
    have htk : (recordRows MI s).take (i.val + 1) =
        (recordRows MI s).take i.val ++ [(recordRows MI s)[i.val]'hil] := List.take_succ_eq_append_getElem hil
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok, hsb] at h
    -- a row that is not selected leaves everything as it is
    have hskip : ∀ (i1 : Usize), i1.val = i.val + 1 →
        (∀ y', rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y' →
          ((recordRows MI s)[i.val]'hil).zone = z →
          Dns.QuestionSelectsType qtype.val ((recordRows MI s)[i.val]'hil).kind.val →
          ¬ Dns.Name.Equiv y'.name m) →
        responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i1 = ok (r, s', rp') →
        ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
          (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
          SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
          rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
          (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
      intro i1 hi1 hnot h'
      refine ih s rp added i1 Bs r s' rp' (by omega) hI hz hm hB ?_ h'
      rw [hi1, htk]
      intro r0 hr0 y' hy' hz' hs' he'
      rcases List.mem_append.mp hr0 with hr0 | hr0
      · exact hS r0 hr0 y' hy' hz' hs' he'
      · rw [List.mem_singleton] at hr0; subst hr0
        exact absurd he' (hnot y' hy' hz' hs')
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hcz, hcb⟩ := hc
      have hsel := hsbv.mp hcb
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ at_ y.name m _ _ hrow.owner.1 hmv
        (drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at hb1; subst hb1
      split at h
      · rename_i hb1
        have heqv := hcv.mp hb1
        have hselrow : SelRR (recordRows MI s) (octetsOf MI s) z qtype m y :=
          ⟨_, List.getElem_mem hil, hrow.rr, hcz, hsel, heqv⟩
        -- the rest of the scan from the state after this row
        have hnext : ∀ (s1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) (a1 : I32) (i1 : Usize)
            (Bs1 : List Dns.RR), Moves MI rp.staged.val s rp s1 rp1 → SameHead rp rp1 → i1.val = i.val + 1 →
            AInv MI config held .Answer (A0 ++ Bs1) s1 rp1 →
            (∀ x ∈ Bs1, x ∈ Bs ∨ x = y) → (∃ x ∈ A0 ++ Bs1, Dns.SameRR x y) → (∀ x ∈ A0 ++ Bs, x ∈ A0 ++ Bs1) →
            responder.resolve.Server.node_loop0 MI s1 rp1 z at_ qtype fresh a1 i1 = ok (r, s', rp') →
            ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
              (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
              SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
              rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
              (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
          intro s1 rp1 a1 i1 Bs1 hm1 hsh hi1v I1 hBs1 hcopy hsub h
          obtain ⟨e1, e2, e3⟩ := hsh
          obtain ⟨erows, eoct, erl, ezl⟩ := keeps_rows MI hm1.keeps
          have := ih s1 rp1 a1 i1 Bs1 r s' rp' (by rw [erl]; omega) I1 (by rw [ezl]; exact hz)
            (StagedName.moves MI hlaw hm hm1)
            (by
              rw [erows, eoct]
              intro x hx
              rcases hBs1 x hx with hx | rfl
              · exact hB x hx
              · exact hselrow)
            (by
              rw [erows, eoct, hi1v, htk]
              intro r0 hr0 y0 hy0 hz0 hs0 he0
              rcases List.mem_append.mp hr0 with hr0 | hr0
              · obtain ⟨x, hx, hxy⟩ := hS r0 hr0 y0 hy0 hz0 hs0 he0
                exact ⟨x, hsub x hx, hxy⟩
              · rw [List.mem_singleton] at hr0; subst hr0
                rw [hrow.rr, Option.some.injEq] at hy0; subst hy0
                exact hcopy)
            h
          rw [erows, eoct] at this
          intro st0 hst0
          obtain ⟨hdn, Bs', ph, I', hB', hS', haa, hbl, hrc⟩ := this st0 hst0
          exact ⟨hdn, Bs', ph, I', hB', hS', haa.trans e2, hbl.trans e3,
            by rcases hrc with h1 | h1
               · exact Or.inl (h1.trans e1)
               · exact Or.inr h1⟩
        split at h
        · -- fresh: `add`
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, hsh, hadd1⟩ := add_answer_ainv MI hlaw hI i hi h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨hil', y', hy', I1, -, -⟩ := hadd1 val (branch_cont hcf)
            rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            exact hnext s1 rp1 a1 i1 (Bs ++ [y]) hm1 hsh (add_one_val hi1)
              (by rw [← List.append_assoc]; exact I1)
              (fun x hx => by
                rcases List.mem_append.mp hx with hx | hx
                · exact Or.inl hx
                · exact Or.inr (List.mem_singleton.mp hx))
              ⟨y, by simp, sameRR_refl' _⟩
              (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            intro st0 hst0; cases hst0
        · -- not fresh: `add_once`
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hsh, hm1, hadd1⟩ := add_once_ainv MI hlaw hI i hi h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨hil', y', hy', hcase⟩ := hadd1 (branch_cont hcf)
            rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            rcases hcase with ⟨I1, hcopy⟩ | I1
            · exact hnext s1 rp1 a1 i1 Bs hm1 hsh (add_one_val hi1) I1 (fun x hx => Or.inl hx) hcopy
                (fun x hx => hx) h
            · exact hnext s1 rp1 a1 i1 (Bs ++ [y]) hm1 hsh (add_one_val hi1)
                (by rw [← List.append_assoc]; exact I1)
                (fun x hx => by
                  rcases List.mem_append.mp hx with hx | hx
                  · exact Or.inl hx
                  · exact Or.inr (List.mem_singleton.mp hx))
                ⟨y, by simp, sameRR_refl' _⟩
                (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            intro st0 hst0; cases hst0
      · rename_i hb1
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        exact hskip i1 (add_one_val hi1) (fun y' hy' _ _ he => by
          rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
          exact hb1 (hcv.mpr he)) h
    · rename_i hc
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      exact hskip i1 (add_one_val hi1) (fun y' hy' hz' hs' _ => hc (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hz', hsbv.mpr hs'⟩)) h


/-- `node`'s scan (node_loop1): every row of zone `z` owned by the name `m` that the
QTYPE selects has a SameRR copy in the answer section after it, and the
answer section gains such rows only; RCODE kept, or NOERROR (NODATA). -/
theorem node_loop1_scan (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (A0 : List Dns.RR) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val - i.val ≤ n →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val → StagedName MI s rp at_ m →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val ≤ i.val →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
    intro s rp added i Bs r s' rp' hi hI hz hB hS h st hst
    obtain ⟨hdn, ph, I1, haa, hbl, h0, h1⟩ := node_loop1_end MI hlaw hI z at_ qtype fresh hz added i hi h st hst
    have hlen : (recordRows MI s).length ≤ i.val := by
      rw [recordRows_length MI (hI.good.toW MI none)]; exact hi
    rw [List.take_of_length_le hlen] at hS
    refine ⟨hdn, Bs, ph, I1, hB, hS, haa, hbl, ?_⟩
    by_cases ha0 : added = 0#i32
    · exact Or.inr (h0 ha0)
    · exact Or.inl (h1 ha0)
  intro n
  induction n with
  | zero =>
    intro s rp added i Bs r s' rp' hn hI hz hm hB hS h
    exact hend s rp added i Bs r s' rp' (by omega) hI hz hB hS h
  | succ n ih =>
    intro s rp added i Bs r s' rp' hn hI hz hm hB hS h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i Bs r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hI hz
        hB hS h
    have hi : i.val < s.records_len.val := by simpa using hlt
    have hg := hI.good
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hi
    have htk : (recordRows MI s).take (i.val + 1) =
        (recordRows MI s).take i.val ++ [(recordRows MI s)[i.val]'hil] := List.take_succ_eq_append_getElem hil
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [responder.resolve.Server.node_loop1] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok, hsb] at h
    -- a row that is not selected leaves everything as it is
    have hskip : ∀ (i1 : Usize), i1.val = i.val + 1 →
        (∀ y', rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y' →
          ((recordRows MI s)[i.val]'hil).zone = z →
          Dns.QuestionSelectsType qtype.val ((recordRows MI s)[i.val]'hil).kind.val →
          ¬ Dns.Name.Equiv y'.name m) →
        responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i1 = ok (r, s', rp') →
        ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
          (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
          SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
          rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
          (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
      intro i1 hi1 hnot h'
      refine ih s rp added i1 Bs r s' rp' (by omega) hI hz hm hB ?_ h'
      rw [hi1, htk]
      intro r0 hr0 y' hy' hz' hs' he'
      rcases List.mem_append.mp hr0 with hr0 | hr0
      · exact hS r0 hr0 y' hy' hz' hs' he'
      · rw [List.mem_singleton] at hr0; subst hr0
        exact absurd he' (hnot y' hy' hz' hs')
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hcz, hcb⟩ := hc
      have hsel := hsbv.mp hcb
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ at_ y.name m _ _ hrow.owner.1 hmv
        (drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at hb1; subst hb1
      split at h
      · rename_i hb1
        have heqv := hcv.mp hb1
        have hselrow : SelRR (recordRows MI s) (octetsOf MI s) z qtype m y :=
          ⟨_, List.getElem_mem hil, hrow.rr, hcz, hsel, heqv⟩
        -- the rest of the scan from the state after this row
        have hnext : ∀ (s1 : responder.Server M Z R B O S X) (rp1 : responder.write.Reply) (a1 : I32) (i1 : Usize)
            (Bs1 : List Dns.RR), Moves MI rp.staged.val s rp s1 rp1 → SameHead rp rp1 → i1.val = i.val + 1 →
            AInv MI config held .Answer (A0 ++ Bs1) s1 rp1 →
            (∀ x ∈ Bs1, x ∈ Bs ∨ x = y) → (∃ x ∈ A0 ++ Bs1, Dns.SameRR x y) → (∀ x ∈ A0 ++ Bs, x ∈ A0 ++ Bs1) →
            responder.resolve.Server.node_loop1 MI s1 rp1 z at_ qtype fresh a1 i1 = ok (r, s', rp') →
            ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
              (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
              SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
              rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
              (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
          intro s1 rp1 a1 i1 Bs1 hm1 hsh hi1v I1 hBs1 hcopy hsub h
          obtain ⟨e1, e2, e3⟩ := hsh
          obtain ⟨erows, eoct, erl, ezl⟩ := keeps_rows MI hm1.keeps
          have := ih s1 rp1 a1 i1 Bs1 r s' rp' (by rw [erl]; omega) I1 (by rw [ezl]; exact hz)
            (StagedName.moves MI hlaw hm hm1)
            (by
              rw [erows, eoct]
              intro x hx
              rcases hBs1 x hx with hx | rfl
              · exact hB x hx
              · exact hselrow)
            (by
              rw [erows, eoct, hi1v, htk]
              intro r0 hr0 y0 hy0 hz0 hs0 he0
              rcases List.mem_append.mp hr0 with hr0 | hr0
              · obtain ⟨x, hx, hxy⟩ := hS r0 hr0 y0 hy0 hz0 hs0 he0
                exact ⟨x, hsub x hx, hxy⟩
              · rw [List.mem_singleton] at hr0; subst hr0
                rw [hrow.rr, Option.some.injEq] at hy0; subst hy0
                exact hcopy)
            h
          rw [erows, eoct] at this
          intro st0 hst0
          obtain ⟨hdn, Bs', ph, I', hB', hS', haa, hbl, hrc⟩ := this st0 hst0
          exact ⟨hdn, Bs', ph, I', hB', hS', haa.trans e2, hbl.trans e3,
            by rcases hrc with h1 | h1
               · exact Or.inl (h1.trans e1)
               · exact Or.inr h1⟩
        split at h
        · -- fresh: `add`
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, hsh, hadd1⟩ := add_answer_ainv MI hlaw hI i hi h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨hil', y', hy', I1, -, -⟩ := hadd1 val (branch_cont hcf)
            rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            exact hnext s1 rp1 a1 i1 (Bs ++ [y]) hm1 hsh (add_one_val hi1)
              (by rw [← List.append_assoc]; exact I1)
              (fun x hx => by
                rcases List.mem_append.mp hx with hx | hx
                · exact Or.inl hx
                · exact Or.inr (List.mem_singleton.mp hx))
              ⟨y, by simp, sameRR_refl' _⟩
              (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            intro st0 hst0; cases hst0
        · -- not fresh: `add_once`
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hsh, hm1, hadd1⟩ := add_once_ainv MI hlaw hI i hi h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨hil', y', hy', hcase⟩ := hadd1 (branch_cont hcf)
            rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            rcases hcase with ⟨I1, hcopy⟩ | I1
            · exact hnext s1 rp1 a1 i1 Bs hm1 hsh (add_one_val hi1) I1 (fun x hx => Or.inl hx) hcopy
                (fun x hx => hx) h
            · exact hnext s1 rp1 a1 i1 (Bs ++ [y]) hm1 hsh (add_one_val hi1)
                (by rw [← List.append_assoc]; exact I1)
                (fun x hx => by
                  rcases List.mem_append.mp hx with hx | hx
                  · exact Or.inl hx
                  · exact Or.inr (List.mem_singleton.mp hx))
                ⟨y, by simp, sameRR_refl' _⟩
                (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            intro st0 hst0; cases hst0
      · rename_i hb1
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        exact hskip i1 (add_one_val hi1) (fun y' hy' _ _ he => by
          rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
          exact hb1 (hcv.mpr he)) h
    · rename_i hc
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      exact hskip i1 (add_one_val hi1) (fun y' hy' hz' hs' _ => hc (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hz', hsbv.mpr hs'⟩)) h


/-- `node` at the name `m` of zone `z` (RFC 1034 4.3.2 step 3a). With QTYPE
neither CNAME nor `*` and a CNAME row of the zone at `m`: that row's RR goes to
the answer section and the lookup goes on to its target. Otherwise, on a reply
with no answer yet: every row of the zone owned by `m` that the QTYPE selects
goes to the answer, and nothing else; with none, NODATA (RCODE NOERROR). -/
theorem node_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (z at_ len : Usize) (hz : z.val < s.zones_len.val)
    (m : Dns.Name) (hmv : m.Valid) (hm : StagedName MI s rp at_ m) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (∀ a l, r = .Ok (.Next a l) → rp.qtype ≠ responder.store.CNAME ∧ rp.qtype ≠ responder.resolve.ANY ∧
      SameHead rp rp' ∧ ∃ c ∈ recordRows MI s, ∃ y, rrOf (octetsOf MI s) c = some y ∧ c.zone = z ∧
        c.kind = responder.store.CNAME ∧ Dns.Name.Equiv y.name m ∧
        AInv MI config held .Answer (A ++ [y]) s' rp' ∧
        ∃ t, y.rdata = .cname t ∧ t.Valid ∧ l.val = t.flat.length ∧ StagedName MI s' rp' a t) ∧
    (r = .Ok .Done →
      (rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY ∨
        ¬ CnameAt (recordRows MI s) (octetsOf MI s) z m) ∧
      ∃ Bs ph, AInv MI config held ph (A ++ Bs) s' rp' ∧
        (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z rp.qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z rp.qtype m (A ++ Bs) ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR)) := by
  have hg := hI.good
  have hloop : ∀ fresh,
      (responder.resolve.Server.node_loop0 MI s rp z at_ rp.qtype fresh 0#i32 0#usize = ok (r, s', rp') ∨
        responder.resolve.Server.node_loop1 MI s rp z at_ rp.qtype fresh 0#i32 0#usize = ok (r, s', rp')) →
      ∀ st, r = .Ok st → st = .Done ∧
      ∃ Bs ph, AInv MI config held ph (A ++ Bs) s' rp' ∧
        (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z rp.qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z rp.qtype m (A ++ Bs) ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
    intro fresh hl st hst
    have hI' : AInv MI config held .Answer (A ++ []) s rp := by simpa using hI
    have hS0 : SelIn ((recordRows MI s).take (0#usize).val) (octetsOf MI s) z rp.qtype m (A ++ []) := by
      intro r0 hr0; simp at hr0
    rcases hl with hl | hl
    · exact node_loop0_scan MI hlaw z at_ rp.qtype m hmv A fresh _ s rp 0#i32 0#usize [] r s' rp' le_rfl hI' hz hm
        (fun x hx => by simp at hx) hS0 hl st hst
    · exact node_loop1_scan MI hlaw z at_ rp.qtype m hmv A fresh _ s rp 0#i32 0#usize [] r s' rp' le_rfl hI' hz hm
        (fun x hx => by simp at hx) hS0 hl st hst
  unfold responder.resolve.Server.node at h
  split at h
  · rename_i hq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
    split at h
    · obtain ⟨o', ho', hiff⟩ := first_at_spec MI hlaw (hg.toW MI none) z st at_ (some responder.store.CNAME) m rest
        hmv hrest
      rw [ho, ok.injEq] at ho'; subst ho'
      have hnoc : ¬ CnameAt (recordRows MI s) (octetsOf MI s) z m := by
        rintro ⟨c, hc, y, hy, hcz, hck, he⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        exact (hiff.mp rfl) j hj y hy hcz (fun kk hkk => by cases hkk; exact hck) he
      refine ⟨fun a l hal => ?_, fun hst' => ?_⟩
      · exact absurd hal (node_loop0_no_next MI hlaw z at_ rp.qtype _ _ s rp 0#i32 0#usize r s' rp' le_rfl h a l)
      · exact ⟨Or.inr (Or.inr hnoc), (hloop _ (Or.inl h) _ hst').2⟩
    · rename_i c
      obtain ⟨hil, y, hc, hy, hcz, hk, he⟩ := first_at_some MI hlaw hg z st at_ _ m rest hmv hrest c ho
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, hsh, hadd⟩ := add_answer_ainv MI hlaw hI c hc h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        obtain ⟨hil', y', hy', I1, hdl, hat⟩ := hadd val hr1
        obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [hm1.keeps.record] at hrow
        obtain ⟨hil2, y2, hrec, hrowok⟩ := row_view MI hlaw (hg.toW MI none) c hc
        rw [hrec, ok.injEq] at hrow; subst hrow
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hy, Option.some.injEq] at hy'; subst hy'
        refine ⟨fun a l hal => ?_, fun hst' => ?_⟩
        · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
          obtain ⟨rfl, rfl⟩ := hal
          rw [hrowok.rr, Option.some.injEq] at hy; subst hy
          obtain ⟨t, ht, htv, -⟩ := DnsResponderLookupBuilt.cname_target hrowok hg.sizes.octets (hk _ rfl)
          have hdlen : (Dns.flatRData y2.rdata).length = ((recordRows MI s)[c.val]'hil).data_len.val := by
            have := congrArg List.length hrowok.flat
            have hd := hrowok.data
            have := hg.sizes.octets
            simp only [Dns.slice, List.length_take, List.length_drop] at *
            omega
          refine ⟨hq1, hq2, hsh, _, List.getElem_mem hil, y2, hrowok.rr, hcz, hk _ rfl, he, I1, t, ht, htv,
            by rw [← hdlen, ht]; rfl, fun st h => ?_⟩
          have := hat st h; rw [ht] at this; exact this
        · cases hst'
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        exact ⟨fun a l hal => (by cases hal), fun hst' => (by cases hst')⟩
  · rename_i hq
    refine ⟨fun a l hal => ?_, fun hst' => ?_⟩
    · exact absurd hal (node_loop1_no_next MI hlaw z at_ rp.qtype _ _ s rp 0#i32 0#usize r s' rp' le_rfl h a l)
    · have hq' : rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, not_not] at hq
        by_cases h1 : rp.qtype = responder.store.CNAME
        · exact Or.inl h1
        · exact Or.inr (hq h1)
      exact ⟨by rcases hq' with h1 | h1 <;> simp [h1], (hloop _ (Or.inr h) _ hst').2⟩




/-! ## `dname`: a name below a DNAME -/

/-- `inv_restage` with the answer section's RRs. -/
theorem ainv_restage (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (t : S) (i : Usize) (hm : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t } }
      { rp with staged := i })
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → i.val ≤ st.length) :
    AInv MI config held ph A { s with arenas := { s.arenas with stage := t } } { rp with staged := i } := by
  obtain ⟨hg, hd, L, hb, hf, ho, ha⟩ := hI
  obtain ⟨hg', hd'⟩ := keeps_good MI hm.keeps hg
  refine ⟨hg', by rw [hd', hd], L, ?_, hf, ho, ha⟩
  obtain ⟨st, rows, hst, hrows, hstg, hA, hN, hG, hE, hcnt, fA, fN, fG, fE⟩ := hb
  obtain ⟨st', hst', hl, htk⟩ := hm.keeps.stage hst
  have hi := hm.staged
  have hp : st.val.take rp.staged.val <+: st'.val.take i.val := by
    rw [← htk]
    have : st'.val.take rp.staged.val = (st'.val.take i.val).take rp.staged.val := by
      rw [List.take_take, Nat.min_eq_left (by simpa using hi)]
    rw [this]; exact List.take_prefix _ _
  exact ⟨st', rows, hst', hrows, by rw [hl]; exact hle st hst, hA, hN, hG, hE, hcnt, forall₂_prefix hp fA,
    forall₂_prefix hp fN, forall₂_prefix hp fG, forall₂_prefix hp fE⟩

/-- The CNAME `dname` makes for the name `m` below the DNAME `y` with target
`t`: owned by `m`, the DNAME's CLASS and TTL, pointing at `m` with the
DNAME's owner replaced by `t` (RFC 6672 3.1). -/
def synthCname (m : Dns.Name) (y : Dns.RR) (t : Dns.Name) : Dns.RR :=
  ⟨m, fin16 responder.store.CNAME, y.rclass, y.ttlRaw, .cname (m.take (m.length - y.name.length) ++ t)⟩

/-- `dname` at the name `m` below the DNAME row `d` of target `t` (RFC 6672
3.2 step 3c): the DNAME's RR goes to the answer section unless a SameRR copy
is there; then YXDOMAIN when the name with the DNAME's owner replaced by `t`
is longer than 255 octets (RFC 6672 2.2), otherwise the synthesized CNAME
(`synthCname`) goes at the end and the lookup goes on to that name. -/
theorem dname_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (d at_ len : Usize) (hd : d.val < s.records_len.val)
    (hdk : ∀ hj : d.val < (recordRows MI s).length, ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME)
    (m : Dns.Name) (hmv : m.Valid) (hml : len.val = m.flat.length) (hm : StagedName MI s rp at_ m) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR) (t : Dns.Name),
      rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y ∧ y.rdata = .fields [] [t] [] ∧ t.Valid ∧
      y.type.val = 39 ∧
      (r = .Ok .Done → ∃ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) ∧
        ((AInv MI config held .Answer A1 s' rp' ∧ rp'.rcode = responder.write.YXDOMAIN ∧ rp'.aa = rp.aa ∧
          rp'.blocked = rp.blocked ∧ y.name.length ≤ m.length ∧
          255 < (Dns.Name.flat (m.take (m.length - y.name.length) ++ t)).length) ∨
         ((rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY) ∧ SameHead rp rp' ∧
          y.name.length ≤ m.length ∧ Dns.Name.Valid (m.take (m.length - y.name.length) ++ t) ∧
          AInv MI config held .Answer (A1 ++ [synthCname m y t]) s' rp'))) ∧
      (∀ a l, r = .Ok (.Next a l) → ∃ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) ∧
        SameHead rp rp' ∧ y.name.length ≤ m.length ∧
        Dns.Name.Valid (m.take (m.length - y.name.length) ++ t) ∧
        l.val = (Dns.Name.flat (m.take (m.length - y.name.length) ++ t)).length ∧
        StagedName MI s' rp' a (m.take (m.length - y.name.length) ++ t) ∧
        AInv MI config held .Answer (A1 ++ [synthCname m y t]) s' rp' ∧
        rp.qtype ≠ responder.store.CNAME ∧ rp.qtype ≠ responder.resolve.ANY) := by
  obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hI.good.toW MI none) d hd
  obtain ⟨t, hyt, htv, hy39⟩ := dname_target hrow hI.good.sizes.octets (hdk hil)
  obtain ⟨hyty, hycl, hytt⟩ := rrOf_fields hrow.rr
  refine ⟨hil, y, t, hrow.rr, hyt, htv, hy39, ?_⟩
  unfold responder.resolve.Server.dname at h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hsh1, hm1, hadd1⟩ := add_once_ainv MI hlaw hI d hd h1
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  obtain ⟨hil', y', hy', hcase⟩ := hadd1 (branch_cont hcf)
  rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
  obtain ⟨A1, hA1, I1⟩ : ∃ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) ∧
      AInv MI config held .Answer A1 s1 rp1 := by
    rcases hcase with ⟨I1, hc⟩ | I1
    · exact ⟨A, Or.inl ⟨rfl, hc⟩, I1⟩
    · exact ⟨A ++ [y], Or.inr rfl, I1⟩
  have hn1 := StagedName.moves MI hlaw hm hm1
  obtain ⟨row, hrow1, h⟩ := bind_eq_ok h
  rw [hm1.keeps.record, hrec, ok.injEq] at hrow1; subst hrow1
  obtain ⟨st1, hst1, h⟩ := bind_eq_ok h
  obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
  obtain ⟨above, habove, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  have hi3v := add_val hi3
  have hov : octetsOf MI s = wireOf oc.val := by
    obtain ⟨oc', hoc', hov⟩ := octets_ok MI hlaw s
    have hoc1 : responder.store.Server.octets MI s1 = responder.store.Server.octets MI s := by
      obtain ⟨t1, t2, he, -, -⟩ := hm1.keeps; rw [he]; rfl
    rw [hoc1, hoc', ok.injEq] at hoc; rw [hov, hoc]
  -- the DNAME's owner, its labels
  obtain ⟨av, hav, havv⟩ := DnsEngineNames.zones_labels_rfc oc _ y.name _ hrow.owner.1
    (drop_of_nameAt oc hov hrow.owner)
  rw [hav, ok.injEq] at habove
  have hav' : above.val = y.name.length := by rw [← habove]; exact havv
  -- the name at `at_`, its labels and the octets of its first `i1` labels
  obtain ⟨rest, hrest⟩ := drop_of_at (hn1 st1 hst1)
  obtain ⟨iv, hiv, hivv⟩ := DnsEngineNames.zones_labels_rfc st1 at_ m rest hmv hrest
  rw [hi, ok.injEq] at hiv; subst hiv
  have hi1v := sub_val hi1
  have hle : y.name.length ≤ m.length := by omega
  have hi1m : i1.val = m.length - y.name.length := by omega
  obtain ⟨pos, hpos, hposd⟩ := skip_spec st1 at_ i1 m rest (by omega) hmv.1 hrest
  rw [hi2, ok.injEq] at hpos; subst hpos
  have hprev := sub_val hpre
  have hflat := flat_split m i1.val
  have hfl0 : 0 < (Dns.Name.flat (m.drop i1.val)).length := by simp [flat_eq]
  have hpre_len : pre.val = (encs (m.take i1.val)).length := by
    have e1 := congrArg List.length hrest
    have e2 := congrArg List.length hposd
    rw [hflat] at e1
    simp only [List.length_map, List.length_drop, List.length_append] at e1 e2
    omega
  have hA : wireOf ((st1.val.drop at_.val).take pre.val) = encs (m.take i1.val) := by
    have : wireOf ((st1.val.drop at_.val).take pre.val) =
        ((st1.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv)).take pre.val := by
      simp [wireOf, List.map_take]
    rw [this, hrest, hflat, List.append_assoc, hpre_len, List.take_left]
  have hB : wireOf ((oc.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
      ((recordRows MI s)[d.val]'hil).data_len.val) = t.flat := by
    rw [wireOf_seg, ← hov, hrow.flat, hyt]
    simp [Dns.flatRData]
  have htl : t.flat.length = ((recordRows MI s)[d.val]'hil).data_len.val := by
    rw [← hB, wireOf_length, List.length_take, List.length_drop]
    have := hrow.data; have := hI.good.sizes.octets
    have : (octetsOf MI s).length = oc.val.length := by rw [hov, wireOf_length]
    omega
  have hm'len0 : (Dns.Name.flat (m.take i1.val ++ t)).length = i3.val := by
    rw [flat_append, List.length_append, ← hpre_len, htl, hi3v]
  rw [← hi1m]
  split at h
  · rename_i hg3
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun _ => ⟨A1, hA1, Or.inl ⟨I1.head _ _ _, rfl, hsh1.2.1, hsh1.2.2, hle, ?_⟩⟩, fun a l h => (by cases h)⟩
    rw [hm'len0]
    simp only [responder.names.NAME_MAX, gt_iff_lt] at hg3; scalar_tac
  rename_i hg3
  have hi3le : i3.val ≤ 255 := by
    simp only [responder.names.NAME_MAX, gt_iff_lt, not_lt] at hg3; scalar_tac
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
  obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  rename_i nm
  obtain ⟨t2, st2, i', hs2, hst2, hl2, hnm, hrp2, hi'v, hfit2, hi'le, hP2⟩ :=
    stage_again_prefix MI hlaw s1 rp1 at_ pre st1 hst1 h2
  obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre rp1.staged.val le_rfl Ls1 hLs1 h2
  subst hs2 hrp2 hnm
  have I2 := ainv_restage MI hlaw I1 t2 i' hm2
    (fun st h' => by rw [hst1, ok.injEq] at h'; subst h'; exact hi'le)
  obtain ⟨⟨o3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have hoc2 : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref
      ({ s1 with arenas := { s1.arenas with stage := t2 } } : responder.Server M Z R B O S X).arenas.octets =
      ok oc := hoc
  obtain ⟨t3, st3, hs3, hst3, hl3, hc3⟩ := stage_octets_prefix MI hlaw _ _ _ _ st2 hst2
    (by rw [hl2]; exact hi'le) oc hoc2 h3
  have hm3 := (stage_octets_moves MI hlaw _ { rp1 with staged := i' } _ _ i'.val le_rfl _
    (hm2.keeps.stageLen hLs1 hlaw) h3).1
  rcases hc3 with ⟨ho3, hrp3, -⟩ | ⟨ho3, hfit3, hroom3, i'', hi''v, hrp3, hP3⟩
  · subst ho3
    simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  subst ho3
  simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  have I3 := ainv_restage MI hlaw I2 t3 i'' (by rw [← hrp3]; exact hs3 ▸ hm3) (fun st h' => by
    rw [hst2, ok.injEq] at h'; subst h'; rw [hi''v]; exact hroom3)
  subst hs3 hrp3
  obtain ⟨e4, he4, h⟩ := bind_eq_ok h
  obtain ⟨e5, he5, h⟩ := bind_eq_ok h
  obtain ⟨e6, he6, h⟩ := bind_eq_ok h
  obtain ⟨⟨r4, s4, rp4⟩, h4, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have he4v := add_val he4
  have he5v := add_val he5
  have he6v := add_val he6
  -- the staged octets
  obtain ⟨-, -, L1, ⟨st1', rows1, hst1', -, hstg1, -⟩, -⟩ := I1
  rw [hst1, ok.injEq] at hst1'; subst hst1'
  have hP1l : (st1.val.take rp1.staged.val).length = rp1.staged.val := by
    simp only [List.length_take, Slice.length] at hstg1 ⊢; omega
  set SA := (st1.val.drop at_.val).take pre.val with hAdef
  set SB := (oc.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
    ((recordRows MI s)[d.val]'hil).data_len.val with hBdef
  have hP : st3.val.take i''.val = st1.val.take rp1.staged.val ++ (SA ++ SB) := by
    rw [hP3, hP2, List.append_assoc]
  set m' : Dns.Name := m.take i1.val ++ t with hm'
  have hm'flat : m'.flat = wireOf (SA ++ SB) := by
    rw [hm', flat_append, wireOf_append, hA, hB]
  have hm'len : m'.flat.length = i3.val := hm'len0
  have hm'v : m'.Valid := by
    refine valid_append (fun l hl => hmv.1 l (List.mem_of_mem_take hl)) htv.1 (by rw [← hm', hm'len]; exact hi3le)
  have hatm : Dns.Wire.At (wireOf (st3.val.take i''.val)) rp1.staged.val m'.flat := by
    rw [hP, hm'flat]
    have := at_mid (st1.val.take rp1.staged.val) (SA ++ SB) []
    rwa [List.append_nil, hP1l] at this
  have hp13 : st1.val.take rp1.staged.val <+: st3.val.take i''.val := by rw [hP]; exact List.prefix_append _ _
  let x : Dns.RR := ⟨m, fin16 responder.store.CNAME, fin16 ((recordRows MI s)[d.val]'hil).«class»,
    fin32 ((recordRows MI s)[d.val]'hil).ttl, .cname m'⟩
  have hx : ∀ st : Slice U8, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t3 = ok st →
      RowFlat (st.val.take i''.val)
        { «name» := { wire := { start := at_, «end» := e4 } }, kind := responder.store.CNAME,
          «class» := ((recordRows MI s)[d.val]'hil).«class», ttl := ((recordRows MI s)[d.val]'hil).ttl,
          data := { start := rp1.staged, «end» := e6 } } x := by
    intro st h'
    rw [hst3, ok.injEq] at h'; subst h'
    refine ⟨by rw [CNAME_val]; decide, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hmv, ?_⟩
    · show e4.val = at_.val + m.flat.length; rw [he4v, hml]
    · show Dns.Wire.At _ at_.val m.flat; exact at_prefix hp13 (hn1 st1 hst1)
    · show e6.val = rp1.staged.val + (Dns.flatRData (.cname m')).length
      show e6.val = rp1.staged.val + m'.flat.length
      rw [he6v, he5v, hm'len, hi3v]; omega
    · show Dns.Wire.At _ rp1.staged.val (Dns.flatRData (.cname m')); exact hatm
    · show e6.val ≤ (st3.val.take i''.val).length
      rw [hP, List.length_append, hP1l, ← wireOf_length (SA ++ SB), ← hm'flat, hm'len, he6v, he5v, hi3v]; omega
    · show Dns.Wire.RData.Fits (Dns.rdataFormat (fin16 responder.store.CNAME).val _) (.cname m')
      rw [fin16_val, CNAME_val, rdataFormat_cname]; exact hm'v
  have g3 := I3.good
  have d3 := I3.data
  obtain ⟨-, -, L3, hb3, hf3, ho3, ha3⟩ := I3
  obtain ⟨e1, ee2, ee3, ee4, hpush⟩ := push_built MI hlaw _ _ L3 .Answer _ x hb3 ho3 hx h4
  have hm4 := push_moves MI hlaw _ _ .Answer _ 0 (Nat.zero_le _) h4
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  obtain ⟨g4, d4⟩ := keeps_good MI hm4.keeps g3
  have hyh := held_of_row MI s _ hil hrow.rr
  have hfx : FromZones held x := by
    rw [hI.data] at hyh
    refine Or.inr (Or.inr ⟨y, hyh, hy39, ?_, ?_, ?_, m', rfl, hm'v⟩)
    · show (fin16 responder.store.CNAME).val = 5
      rw [fin16_val, CNAME_val]
    · show fin16 _ = y.rclass; rw [hycl]
    · show fin32 _ = y.ttlRaw; rw [hytt]
  have hs4 : s4.arenas.stage = t3 := by
    obtain ⟨-, rows3, -, hrows3, -⟩ := hb3
    obtain ⟨t4, rfl, -⟩ := push_spec MI hlaw _ _ .Answer _ rows3 hrows3 h4
    rfl
  have hxe : x = synthCname m y t := by
    unfold synthCname; rw [hycl, hytt, ← hi1m]
  have answerInv : AInv MI config held .Answer (A1 ++ [synthCname m y t]) s4 rp4 := by
    rw [← hxe]
    exact ⟨g4, by rw [d4, d3], _, hpush (branch_cont hcf1),
      allFrom_add hf3 hfx (by simp [rank]), open_add _ ho3,
      by rw [show (L3.add .Answer x).an = L3.an ++ [x] from rfl, ha3]⟩
  have headSame : SameHead rp rp4 :=
    ⟨ee2.trans hsh1.1, ee3.trans hsh1.2.1, ee4.trans hsh1.2.2⟩
  have queryType : rp4.qtype = rp.qtype :=
    hm4.qtype.trans (hm3.qtype.trans (hm2.qtype.trans hm1.qtype))
  split at h
  · rename_i stop
    have stopType : rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY := by
      simpa only [queryType, Bool.or_eq_true, decide_eq_true_eq] using stop
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ => ⟨A1, hA1, Or.inr ⟨stopType, headSame, hle, hm'v, answerInv⟩⟩,
      fun _ _ impossible => by cases impossible⟩
  · rename_i follows
    have followType : rp.qtype ≠ responder.store.CNAME ∧ rp.qtype ≠ responder.resolve.ANY := by
      constructor <;> intro same <;> apply follows <;> simp [queryType, same]
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
    simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
    obtain ⟨rfl, rfl⟩ := hal
    refine ⟨A1, hA1, headSame, hle, hm'v, hm'len.symm, ?_, answerInv, followType⟩
    intro st h'
    rw [hs4, hst3, ok.injEq] at h'; subst h'
    rw [e1]; exact hatm

/-! ## `followed`: a CNAME loop -/

/-- `followed` at the name `m`: true exactly when a CNAME in the answer
section is owned by `m` (RFC 1034 3.6.2: the name was followed before). -/
theorem followed_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (at_ : Usize) (m : Dns.Name) (hmv : m.Valid)
    (hm : StagedName MI s rp at_ m) {b : Bool}
    (h : responder.resolve.Server.followed MI s rp at_ = ok b) :
    b = true ↔ ∃ x ∈ A, x.type.val = Dns.RRType.cname ∧ Dns.Name.Equiv x.name m := by
  obtain ⟨-, -, L, hb, -, -, ha⟩ := hI
  obtain ⟨st, rows, hst, hrows, hstg, hA, -, -, -, hcnt, fA, -, -, -⟩ := hb
  unfold responder.resolve.Server.followed at h
  obtain ⟨st', hst', h⟩ := bind_eq_ok h
  rw [hst, ok.injEq] at hst'; subst hst'
  obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
  have hsl : ∀ n, n < rp.answers.val → n < (rows.val.slice 0 rp.answers.val).length := by
    intro n hn; rw [List.slice_length]; simp [Slice.length] at hcnt ⊢; have := optN_le rp; omega
  have hal : ∀ n, n < rp.answers.val → n < L.an.length := by intro n hn; rw [hA]; exact hn
  have hrow : ∀ n (hn : n < rp.answers.val), ∃ hr : n < rows.val.length,
      RowFlat (st.val.take rp.staged.val) (rows.val[n]'hr) (L.an[n]'(hal n hn)) := by
    intro n hn
    have hr : n < rows.val.length := by simp [Slice.length] at hcnt; have := optN_le rp; omega
    refine ⟨hr, ?_⟩
    have := forall₂_getElem fA n (hsl n hn) (hal n hn)
    have e : (rows.val.slice 0 rp.answers.val)[n]'(hsl n hn) = rows.val[n]'hr := by simp [List.slice]
    rwa [e] at this
  suffices H : ∀ k (n : Usize) b, rp.answers.val - n.val ≤ k →
      responder.resolve.Server.followed_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp at_ st n = ok b →
      (b = true ↔ ∃ j, n.val ≤ j ∧ ∃ hj : j < rp.answers.val, (L.an[j]'(hal j hj)).type.val = Dns.RRType.cname ∧
        Dns.Name.Equiv (L.an[j]'(hal j hj)).name m) by
    rw [H _ 0#usize b le_rfl h, ← ha]
    constructor
    · rintro ⟨j, -, hj, ht, he⟩; exact ⟨_, List.getElem_mem _, ht, he⟩
    · rintro ⟨x, hx, ht, he⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact ⟨j, by simp, by rw [← hA]; exact hj, ht, he⟩
  intro k
  induction k with
  | zero =>
    intro n b hn h
    rw [responder.resolve.Server.followed_loop] at h
    simp only [lt_false (by omega : rp.answers.val ≤ n.val), ↓reduceIte, ok.injEq] at h
    subst h
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj1 hj2; omega
  | succ k ih =>
    intro n b hn h
    rw [responder.resolve.Server.followed_loop] at h
    split at h
    swap
    · rename_i hlt
      have : rp.answers.val ≤ n.val := by simpa using hlt
      rw [ok.injEq] at h; subst h
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj1 hj2; omega
    rename_i hlt
    have hnl : n.val < rp.answers.val := by simpa using hlt
    obtain ⟨hr, hrf⟩ := hrow n.val hnl
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    change responder.write.Server.row MI s n = ok r0 at hr0
    have hrs : responder.write.Server.row MI s n = ok (rows.val[n.val]'hr) := row_spec MI s rows hrows n hr
    rw [hrs, ok.injEq] at hr0; subst hr0
    obtain ⟨hk41, htype, -, -, -, hnat, -, -, -, hxv, -⟩ := hrf
    have hstep : ∀ n1 : Usize, n1.val = n.val + 1 →
        (∀ j, n.val ≤ j → ∀ hj : j < rp.answers.val, j = n.val →
          ¬ ((L.an[j]'(hal j hj)).type.val = Dns.RRType.cname ∧ Dns.Name.Equiv (L.an[j]'(hal j hj)).name m)) →
        responder.resolve.Server.followed_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
          s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
          s.scratch rp at_ st n1 = ok b →
        (b = true ↔ ∃ j, n.val ≤ j ∧ ∃ hj : j < rp.answers.val, (L.an[j]'(hal j hj)).type.val = Dns.RRType.cname ∧
          Dns.Name.Equiv (L.an[j]'(hal j hj)).name m) := by
      intro n1 hn1 hnot h'
      rw [ih n1 b (by omega) h']
      constructor
      · rintro ⟨j, hj1, hj, hjc⟩; exact ⟨j, by omega, hj, hjc⟩
      · rintro ⟨j, hj1, hj, hjc⟩
        by_cases hje : j = n.val
        · exact absurd hjc (hnot j hj1 hj hje)
        · exact ⟨j, by omega, hj, hjc⟩
    split at h
    · rename_i hck
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      obtain ⟨rest1, hrest1⟩ := drop_of_at hnat
      obtain ⟨c', hc', hcv⟩ := DnsEngineNames.zones_same_name_rfc st st _ at_ _ m _ _ hxv hmv hrest1 hrest
      rw [hc', ok.injEq] at hc; subst hc
      split at h
      · rename_i hct
        rw [ok.injEq] at h; subst h
        refine ⟨fun _ => ⟨n.val, le_rfl, hnl, ?_, hcv.mp hct⟩, fun _ => rfl⟩
        rw [htype, hck, CNAME_val]; rfl
      · rename_i hcf
        obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        exact hstep n1 (add_one_val hn1) (fun j _ hj hje ⟨_, he⟩ => by
          subst hje; exact hcf (hcv.mpr he)) h
    · rename_i hck
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      exact hstep n1 (add_one_val hn1) (fun j _ hj hje ⟨ht, _⟩ => by
        subst hje; apply hck; rw [htype] at ht
        have : (rows.val[n.val]'hr).kind.val = responder.store.CNAME.val := by rw [CNAME_val]; exact ht
        scalar_tac) h

end DnsResponderLookupExact

#print axioms DnsResponderLookupExact.zoneWildcardRules_of_parts
#print axioms DnsResponderLookupExact.contains_row_unique
#print axioms DnsResponderLookupExact.mem_zones
#print axioms DnsResponderLookupExact.mem_zoneRRs
#print axioms DnsResponderLookupExact.name_exists_spec
#print axioms DnsResponderLookupExact.best_zone_full
#print axioms DnsResponderLookupExact.node_ainv
#print axioms DnsResponderLookupExact.same_data_true
#print axioms DnsResponderLookupExact.same_as_row_true
#print axioms DnsResponderLookupExact.add_once_ainv
#print axioms DnsResponderLookupExact.dname_ainv
#print axioms DnsResponderLookupExact.followed_spec
