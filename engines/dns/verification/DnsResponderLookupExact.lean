import DnsResponderLookupDone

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
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame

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
  ⟨hd qn hqn hc n han hz, ha qn hqn hc n han hz, he qn hqn hc n han hz⟩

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

end DnsResponderLookupExact

#print axioms DnsResponderLookupExact.zoneWildcardRules_of_parts
#print axioms DnsResponderLookupExact.contains_row_unique
#print axioms DnsResponderLookupExact.mem_zones
#print axioms DnsResponderLookupExact.mem_zoneRRs
#print axioms DnsResponderLookupExact.name_exists_spec
#print axioms DnsResponderLookupExact.best_zone_full
