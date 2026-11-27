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
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt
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
  refine ⟨hil, y, hy, ⟨hg', by rw [hd', hd], _, hb', allFrom_add hf (Or.inl ⟨y, hyh, rfl⟩),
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

/-- `node`'s scan (node_loop0) on a reply with no answer yet (`fresh`): every row of
zone `z` owned by the name `m` that the QTYPE selects goes to the answer
section, and nothing else. -/
theorem node_loop0_fresh (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (A0 : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val - i.val ≤ n →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val → StagedName MI s rp at_ m →
      0 ≤ added.val → (added = 0#i32 ↔ Bs = []) →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype true added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (Bs' = [] → rp'.rcode = responder.write.NOERROR) ∧ (Bs' ≠ [] → rp'.rcode = rp.rcode) := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val ≤ i.val →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val →
      (added = 0#i32 ↔ Bs = []) →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype true added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (Bs' = [] → rp'.rcode = responder.write.NOERROR) ∧ (Bs' ≠ [] → rp'.rcode = rp.rcode) := by
    intro s rp added i Bs r s' rp' hi hI hz hadd hB hS h st hst
    obtain ⟨hdn, ph, I1, haa, hbl, h0, h1⟩ := node_loop0_end MI hlaw hI z at_ qtype true hz added i hi h st hst
    have hlen : (recordRows MI s).length ≤ i.val := by
      rw [recordRows_length MI (hI.good.toW MI none)]; exact hi
    rw [List.take_of_length_le hlen] at hS
    refine ⟨hdn, Bs, ph, I1, hB, hS, haa, hbl, fun hb => h0 ?_, fun hb => h1 ?_⟩
    · exact hadd.mpr hb
    · intro he; exact hb (hadd.mp he)
  intro n
  induction n with
  | zero =>
    intro s rp added i Bs r s' rp' hn hI hz hm hpos hadd hB hS h
    exact hend s rp added i Bs r s' rp' (by omega) hI hz hadd hB hS h
  | succ n ih =>
    intro s rp added i Bs r s' rp' hn hI hz hm hpos hadd hB hS h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i Bs r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hI hz
        hadd hB hS h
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
        responder.resolve.Server.node_loop0 MI s rp z at_ qtype true added i1 = ok (r, s', rp') →
        ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
          (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
          SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
          rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
          (Bs' = [] → rp'.rcode = responder.write.NOERROR) ∧ (Bs' ≠ [] → rp'.rcode = rp.rcode) := by
      intro i1 hi1 hnot h'
      refine ih s rp added i1 Bs r s' rp' (by omega) hI hz hm hpos hadd hB ?_ h'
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
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hm1, ⟨e1, e2, e3⟩, hadd1⟩ := add_answer_ainv MI hlaw hI i hi h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rename_i val
          obtain ⟨hil', y', hy', I1, -, -⟩ := hadd1 val (branch_cont hcf)
          rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have ha1v := i32_add_val ha1
          have hi1v := add_one_val hi1
          obtain ⟨erows, eoct, erl, ezl⟩ := keeps_rows MI hm1.keeps
          have := ih s1 rp1 a1 i1 (Bs ++ [y]) r s' rp' (by rw [erl]; omega)
            (by rw [← List.append_assoc]; exact I1) (by rw [ezl]; exact hz)
            (StagedName.moves MI hlaw hm hm1) (by rw [ha1v]; simp; omega)
            ⟨fun he => by
              have h' := congrArg (fun x : I32 => x.val) he
              simp only [ha1v] at h'; simp at h'; omega, fun he => by simp at he⟩
            (by
              rw [erows, eoct]
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hB x hx
              · rw [List.mem_singleton] at hx; subst hx
                exact ⟨_, List.getElem_mem hil, hrow.rr, hcz, hsel, heqv⟩)
            (by
              rw [erows, eoct, hi1v, htk]
              intro r0 hr0 y0 hy0 hz0 hs0 he0
              rcases List.mem_append.mp hr0 with hr0 | hr0
              · obtain ⟨x, hx, hxy⟩ := hS r0 hr0 y0 hy0 hz0 hs0 he0
                exact ⟨x, by rw [← List.append_assoc]; exact List.mem_append_left _ hx, hxy⟩
              · rw [List.mem_singleton] at hr0; subst hr0
                rw [hrow.rr, Option.some.injEq] at hy0; subst hy0
                exact ⟨y, by simp, sameRR_refl' _⟩)
            h
          rw [erows, eoct] at this
          intro st0 hst0
          obtain ⟨hdn, Bs', ph, I', hB', hS', haa, hbl, h0, h1'⟩ := this st0 hst0
          exact ⟨hdn, Bs', ph, I', hB', hS', haa.trans e2, hbl.trans e3, h0,
            fun hne => (h1' hne).trans e1⟩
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

/-- `node`'s scan (node_loop1) on a reply with no answer yet (`fresh`): every row of
zone `z` owned by the name `m` that the QTYPE selects goes to the answer
section, and nothing else. -/
theorem node_loop1_fresh (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (A0 : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val - i.val ≤ n →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val → StagedName MI s rp at_ m →
      0 ≤ added.val → (added = 0#i32 ↔ Bs = []) →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype true added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (Bs' = [] → rp'.rcode = responder.write.NOERROR) ∧ (Bs' ≠ [] → rp'.rcode = rp.rcode) := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize)
      (Bs : List Dns.RR) r s' rp', s.records_len.val ≤ i.val →
      AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val →
      (added = 0#i32 ↔ Bs = []) →
      (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) →
      SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m (A0 ++ Bs) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype true added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
        (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (Bs' = [] → rp'.rcode = responder.write.NOERROR) ∧ (Bs' ≠ [] → rp'.rcode = rp.rcode) := by
    intro s rp added i Bs r s' rp' hi hI hz hadd hB hS h st hst
    obtain ⟨hdn, ph, I1, haa, hbl, h0, h1⟩ := node_loop1_end MI hlaw hI z at_ qtype true hz added i hi h st hst
    have hlen : (recordRows MI s).length ≤ i.val := by
      rw [recordRows_length MI (hI.good.toW MI none)]; exact hi
    rw [List.take_of_length_le hlen] at hS
    refine ⟨hdn, Bs, ph, I1, hB, hS, haa, hbl, fun hb => h0 ?_, fun hb => h1 ?_⟩
    · exact hadd.mpr hb
    · intro he; exact hb (hadd.mp he)
  intro n
  induction n with
  | zero =>
    intro s rp added i Bs r s' rp' hn hI hz hm hpos hadd hB hS h
    exact hend s rp added i Bs r s' rp' (by omega) hI hz hadd hB hS h
  | succ n ih =>
    intro s rp added i Bs r s' rp' hn hI hz hm hpos hadd hB hS h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i Bs r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hI hz
        hadd hB hS h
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
        responder.resolve.Server.node_loop1 MI s rp z at_ qtype true added i1 = ok (r, s', rp') →
        ∀ st, r = .Ok st → st = .Done ∧ ∃ Bs' ph, AInv MI config held ph (A0 ++ Bs') s' rp' ∧
          (∀ x ∈ Bs', SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) ∧
          SelIn (recordRows MI s) (octetsOf MI s) z qtype m (A0 ++ Bs') ∧
          rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
          (Bs' = [] → rp'.rcode = responder.write.NOERROR) ∧ (Bs' ≠ [] → rp'.rcode = rp.rcode) := by
      intro i1 hi1 hnot h'
      refine ih s rp added i1 Bs r s' rp' (by omega) hI hz hm hpos hadd hB ?_ h'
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
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨hm1, ⟨e1, e2, e3⟩, hadd1⟩ := add_answer_ainv MI hlaw hI i hi h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rename_i val
          obtain ⟨hil', y', hy', I1, -, -⟩ := hadd1 val (branch_cont hcf)
          rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have ha1v := i32_add_val ha1
          have hi1v := add_one_val hi1
          obtain ⟨erows, eoct, erl, ezl⟩ := keeps_rows MI hm1.keeps
          have := ih s1 rp1 a1 i1 (Bs ++ [y]) r s' rp' (by rw [erl]; omega)
            (by rw [← List.append_assoc]; exact I1) (by rw [ezl]; exact hz)
            (StagedName.moves MI hlaw hm hm1) (by rw [ha1v]; simp; omega)
            ⟨fun he => by
              have h' := congrArg (fun x : I32 => x.val) he
              simp only [ha1v] at h'; simp at h'; omega, fun he => by simp at he⟩
            (by
              rw [erows, eoct]
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hB x hx
              · rw [List.mem_singleton] at hx; subst hx
                exact ⟨_, List.getElem_mem hil, hrow.rr, hcz, hsel, heqv⟩)
            (by
              rw [erows, eoct, hi1v, htk]
              intro r0 hr0 y0 hy0 hz0 hs0 he0
              rcases List.mem_append.mp hr0 with hr0 | hr0
              · obtain ⟨x, hx, hxy⟩ := hS r0 hr0 y0 hy0 hz0 hs0 he0
                exact ⟨x, by rw [← List.append_assoc]; exact List.mem_append_left _ hx, hxy⟩
              · rw [List.mem_singleton] at hr0; subst hr0
                rw [hrow.rr, Option.some.injEq] at hy0; subst hy0
                exact ⟨y, by simp, sameRR_refl' _⟩)
            h
          rw [erows, eoct] at this
          intro st0 hst0
          obtain ⟨hdn, Bs', ph, I', hB', hS', haa, hbl, h0, h1'⟩ := this st0 hst0
          exact ⟨hdn, Bs', ph, I', hB', hS', haa.trans e2, hbl.trans e3, h0,
            fun hne => (h1' hne).trans e1⟩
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
    (A = [] → r = .Ok .Done →
      (rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY ∨
        ¬ CnameAt (recordRows MI s) (octetsOf MI s) z m) ∧
      ∃ Bs ph, AInv MI config held ph Bs s' rp' ∧
        (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z rp.qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z rp.qtype m Bs ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (Bs = [] → rp'.rcode = responder.write.NOERROR) ∧ (Bs ≠ [] → rp'.rcode = rp.rcode)) := by
  have hg := hI.good
  have hfresh : A = [] → rp.answers = 0#usize := by
    intro hA
    obtain ⟨-, -, L, hb, -, -, ha⟩ := hI
    obtain ⟨-, -, -, -, -, hal, -⟩ := hb
    rw [ha, hA] at hal
    simp only [List.length_nil] at hal
    scalar_tac
  have hloop : A = [] → ∀ fresh, (fresh = decide (rp.answers = 0#usize)) →
      (responder.resolve.Server.node_loop0 MI s rp z at_ rp.qtype fresh 0#i32 0#usize = ok (r, s', rp') ∨
        responder.resolve.Server.node_loop1 MI s rp z at_ rp.qtype fresh 0#i32 0#usize = ok (r, s', rp')) →
      ∀ st, r = .Ok st → st = .Done ∧
      ∃ Bs ph, AInv MI config held ph Bs s' rp' ∧
        (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z rp.qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z rp.qtype m Bs ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (Bs = [] → rp'.rcode = responder.write.NOERROR) ∧ (Bs ≠ [] → rp'.rcode = rp.rcode) := by
    intro hA fresh hf hl st hst
    have hft : fresh = true := by rw [hf]; exact decide_eq_true (hfresh hA)
    subst hft
    subst hA
    have hI' : AInv MI config held .Answer ([] ++ []) s rp := hI
    have hS0 : SelIn ((recordRows MI s).take (0#usize).val) (octetsOf MI s) z rp.qtype m ([] ++ []) := by
      intro r0 hr0; simp at hr0
    rcases hl with hl | hl
    · obtain ⟨hdn, Bs, ph, I1, hB, hS, haa, hbl, h0, h1⟩ := node_loop0_fresh MI hlaw z at_ rp.qtype m hmv []
        _ s rp 0#i32 0#usize [] r s' rp' le_rfl hI' hz hm (by simp) ⟨fun _ => rfl, fun _ => rfl⟩
        (fun x hx => by simp at hx) hS0 hl st hst
      exact ⟨hdn, Bs, ph, by simpa using I1, hB, by simpa using hS, haa, hbl, h0, h1⟩
    · obtain ⟨hdn, Bs, ph, I1, hB, hS, haa, hbl, h0, h1⟩ := node_loop1_fresh MI hlaw z at_ rp.qtype m hmv []
        _ s rp 0#i32 0#usize [] r s' rp' le_rfl hI' hz hm (by simp) ⟨fun _ => rfl, fun _ => rfl⟩
        (fun x hx => by simp at hx) hS0 hl st hst
      exact ⟨hdn, Bs, ph, by simpa using I1, hB, by simpa using hS, haa, hbl, h0, h1⟩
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
      refine ⟨fun a l hal => ?_, fun hA hst' => ?_⟩
      · exact absurd hal (node_loop0_no_next MI hlaw z at_ rp.qtype _ _ s rp 0#i32 0#usize r s' rp' le_rfl h a l)
      · exact ⟨Or.inr (Or.inr hnoc), (hloop hA _ rfl (Or.inl h) _ hst').2⟩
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
        refine ⟨fun a l hal => ?_, fun hA hst' => ?_⟩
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
        exact ⟨fun a l hal => (by cases hal), fun _ hst' => (by cases hst')⟩
  · rename_i hq
    refine ⟨fun a l hal => ?_, fun hA hst' => ?_⟩
    · exact absurd hal (node_loop1_no_next MI hlaw z at_ rp.qtype _ _ s rp 0#i32 0#usize r s' rp' le_rfl h a l)
    · have hq' : rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, not_not] at hq
        by_cases h1 : rp.qtype = responder.store.CNAME
        · exact Or.inl h1
        · exact Or.inr (hq h1)
      exact ⟨by rcases hq' with h1 | h1 <;> simp [h1], (hloop hA _ rfl (Or.inr h) _ hst').2⟩

end DnsResponderLookupExact

#print axioms DnsResponderLookupExact.zoneWildcardRules_of_parts
#print axioms DnsResponderLookupExact.contains_row_unique
#print axioms DnsResponderLookupExact.mem_zones
#print axioms DnsResponderLookupExact.mem_zoneRRs
#print axioms DnsResponderLookupExact.name_exists_spec
#print axioms DnsResponderLookupExact.best_zone_full
#print axioms DnsResponderLookupExact.node_ainv
