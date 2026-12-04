import DnsEngine.Lemmas.Responder.Lookup.Negative.Walk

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
                  n2.dnameSubstitute d2.name t2 = .yxdomain) ∨
            (full.rcode = Dns.Rcode.servFail ∧ Dns.CnameLoopIn qn full.answer)) ∧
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
          (¬ ∃ c ∈ configured, c.rclass = cls ∧ Dns.Name.Equiv c.name src ∧
            c.type.val = Dns.RRType.cname) ∨
          Dns.BesideCnameAnswers cls configured qn.qtype.val src)) →
      full.rcode ≠ Dns.Rcode.nxDomain) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
      ∀ a ∈ configured, a.rclass = cls → Dns.Name.Equiv a.name src →
        (Dns.QuestionSelectsType qn.qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) →
        (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers cls configured qn.qtype.val src) →
        ∃ x ∈ full.answer, Dns.SameRR x { a with «name» := n }) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
      Dns.BesideCnameAnswers cls configured qn.qtype.val src →
      ∀ x ∈ full.answer, x.rclass = cls → Dns.Name.Equiv x.name n → x.type.val ≠ Dns.RRType.cname) ∧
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
        (¬ ∃ c ∈ configured, c.rclass = cls ∧ Dns.Name.Equiv c.name n ∧
          c.type.val = Dns.RRType.cname) ∨
        Dns.BesideCnameAnswers cls configured qn.qtype.val n) →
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
          rintro ⟨h, y', hy', ⟨-, hb'⟩⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hcv.mpr hb') (by simp)
        · left
          exact ⟨⟨hil, y, hy.rr, ⟨hz, hcv.mp rfl⟩⟩, rfl⟩
      · rw [ite_f hz]
        right
        refine ⟨?_, i1, hi1, hnext⟩
        rintro ⟨h, y', -, ⟨hz', -⟩⟩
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
    obtain ⟨h1, h2, h3, _hr9⟩ := hbest.1 b hb; obtain ⟨h4, h5⟩ := _hr9
    exact ⟨h1, h2, h3, ⟨h4, fun j hj _ => h5 j hj (by omega)⟩⟩
  | succ k ih =>
    intro best bl i r hk hbest h
    rw [responder.store.Server.best_zone_loop] at h
    by_cases hlt : i < s.zones_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      refine ⟨bl, fun b hb => ?_, fun hb j hj _ => hbest.2 hb j hj (by simp only [UScalar.lt_equiv] at hlt; omega)⟩
      obtain ⟨h1, h2, h3, _hr8⟩ := hbest.1 b hb; obtain ⟨h4, h5⟩ := _hr8
      exact ⟨h1, h2, h3, ⟨h4, fun j hj _ => h5 j hj (by simp only [UScalar.lt_equiv] at hlt; omega)⟩⟩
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
      · obtain ⟨h1, h2, h3, _hr7⟩ := hbest.1 b hb; obtain ⟨h4, h5⟩ := _hr7
        refine ⟨h1, h2, h3, ⟨h4, fun j hj hji hc hbl => ?_⟩⟩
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
          refine ⟨hil, hc', hbl1, ⟨hl3v, fun j hj hji hcj hblj => ?_⟩⟩
          by_cases hje : j = i.val
          · subst hje; omega
          · cases best with
            | none => exact absurd hblj (hbest.2 rfl j hj (by omega) hcj)
            | some b0 =>
              obtain ⟨_, _, _, _hr6⟩ := hbest.1 b0 rfl; obtain ⟨-, h5⟩ := _hr6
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
  obtain ⟨st, _, _, _hr5⟩ := hlaw.stage s.arenas.stage; obtain ⟨hst, -⟩ := _hr5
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
  obtain ⟨t, t2, rfl, _hr4⟩ := h; obtain ⟨-, -⟩ := _hr4; exact ⟨rfl, rfl, rfl, rfl⟩

/-- An RR of a row of zone `z` owned by `m` that QTYPE `qtype` selects. -/
structure SelRRAt (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (qtype : U16) (m : Dns.Name)
    (x : Dns.RR) (r : responder.RecordRow) : Prop where
  mem : r ∈ rows
  rr : rrOf o r = some x
  zone_eq : r.zone = z
  selects : Dns.QuestionSelectsType qtype.val r.kind.val
  name_equiv : Dns.Name.Equiv x.name m

def SelRR (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (qtype : U16) (m : Dns.Name)
    (x : Dns.RR) : Prop :=
  ∃ r, SelRRAt rows o z qtype m x r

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
  have _hs2 := hI; have hg := _hs2.good; have hd := _hs2.data; obtain ⟨L, hb, hf, _hr3⟩ := _hs2.rows
  obtain ⟨ho, ha⟩ := _hr3
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := add_moves MI hlaw s rp .Answer i .Own rp.staged.val le_rfl Ls hLs h
  obtain ⟨hg', hd'⟩ := keeps_good MI hmv.keeps hg
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg rp L .Answer i .Own [] hi hb ho
    (fun a l h => by cases h) h
  refine ⟨hmv, ⟨e1, e2, e3⟩, fun d hdd => ?_⟩
  obtain ⟨hil, y, hy, _hr1⟩ := hadd d hdd; obtain ⟨hb', hdl, hat⟩ := _hr1
  have hyh := held_of_row MI s i.val hil hy
  rw [hd] at hyh
  refine ⟨hil, y, hy, ⟨{
    good := hg',
    data := (by rw [hd', hd]),
    rows := ⟨_, hb', allFrom_add hf (Or.inl ⟨y, hyh, rfl⟩) (by simp [rank]), ⟨open_add _ ho, ?_⟩⟩ }, hdl, hat⟩⟩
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
      exact ⟨rfl, _, I1, ⟨haa, hbl, fun _ => hrc, fun h' => absurd h0 h'⟩⟩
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
      exact ⟨rfl, _, hn1 (branch_cont hcf), ⟨e2, e3, fun h' => absurd h' h0, fun _ => e1⟩⟩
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
      exact ⟨rfl, _, I1, ⟨haa, hbl, fun _ => hrc, fun h' => absurd h0 h'⟩⟩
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
      exact ⟨rfl, _, hn1 (branch_cont hcf), ⟨e2, e3, fun h' => absurd h' h0, fun _ => e1⟩⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      cases hst


theorem sameRR_refl' (a : Dns.RR) : Dns.SameRR a a := ⟨⟨rfl, rfl, rfl, ⟨rfl, fun _ => rfl⟩⟩, rfl⟩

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

/-- A row of zone `z` of TYPE `qtype` owned by `m`, `qtype` a TYPE that may be
beside a CNAME (RFC 2181 10.1, RFC 4035 2.5): `beside_answers`, the node's
data is not only a CNAME for QTYPE (RFC 1034 4.3.2 step 3a "Otherwise"). -/
def BesideAt (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (qtype : U16) (m : Dns.Name) : Prop :=
  Dns.BesideCnameType qtype.val ∧
    ∃ r ∈ rows, ∃ y, rrOf o r = some y ∧ r.zone = z ∧ r.kind = qtype ∧ Dns.Name.Equiv y.name m

/-- `BesideAt` is `Dns.BesideCnameAnswers` of the zone's RRs. -/
theorem besideAt_iff {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length) (qtype : U16)
    (m : Dns.Name) :
    BesideAt (recordRows MI s) (octetsOf MI s) z qtype m ↔
      Dns.BesideCnameAnswers (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 qtype.val m := by
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  constructor
  · rintro ⟨hb, r, hr, ⟨y, hy, hrz, ⟨hrk, he⟩⟩⟩
    have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 := by
      show y ∈ zoneRRs MI s z.val
      simp only [zoneRRs, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
      exact ⟨r, ⟨hr, by rw [hrz]⟩, hy⟩
    refine ⟨hb, y, hyM, ⟨(hf y hyM).1, he, ?_⟩⟩
    obtain ⟨hty, -, -⟩ := rrOf_fields hy
    rw [hty, fin16_val, hrk]
  · rintro ⟨hb, y, hyM, ⟨-, he, hyt⟩⟩
    have hyM' : y ∈ zoneRRs MI s z.val := hyM
    simp only [zoneRRs, List.mem_filterMap, List.mem_filter, decide_eq_true_eq] at hyM'
    obtain ⟨r, ⟨hr, hrz⟩, hy⟩ := hyM'
    refine ⟨hb, r, hr, ⟨y, hy, UScalar.eq_of_val_eq hrz, ⟨?_, he⟩⟩⟩
    obtain ⟨hty, -, -⟩ := rrOf_fields hy
    rw [kind_eq_iff, ← hyt, hty, fin16_val]


end DnsResponderLookupExact
