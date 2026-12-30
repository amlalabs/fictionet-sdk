import DnsEngine.Lemmas.Responder.Lookup.Negative.Walk
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Effect.Responder.Store.NameExists
import DnsEngine.Effect.Responder.Store.BestZone
import DnsEngine.Effect.Responder.Resolve.Node

/-! # Exact answers, CNAME chains and DNAME of a complete answer

The zone rules of `ResponderFullOk` (`Dns.ZoneAnswerComplete`,
`Dns.ZoneWildcardRules`) quantify over every zone the responder serves. This
file holds the parts of `DnsResponderLookupDone.ContentOk.zones` for an exact
answer, a CNAME chain and DNAME (RFC 1034 4.3.2 step 3a, RFC 6672 3.2), and
what they rest on.

* `DnamePart`, `AbsentPart`, `ExistsPart`: the three parts of
  `ZoneWildcardRules` at a reached name, the DNAME part's outcomes by name
  (`dnamePart_iff`).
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


variable {M Z R B O S X : Type}

/-! ## `ZoneWildcardRules` from its parts -/

/-- A CNAME of the answer `ans` for `n` that the DNAME `d` synthesizes, with
`d`'s TTL. -/
@[mk_iff synthIn_iff]
structure SynthIn (ans : List Dns.RR) (n : Dns.Name) (d c : Dns.RR) : Prop where
  mem : c ∈ ans
  owner : Dns.Name.Equiv c.name n
  synth : Dns.CnameSynthesizable d c
  ttl : c.ttlRaw = d.ttlRaw

/-- The reply when the DNAME `d` makes `n` too long: YXDOMAIN, AA, and `d`
in the answer (RFC 6672 2.2). -/
@[mk_iff dnameYx_iff]
structure DnameYx (full : Dns.Message) (d : Dns.RR) : Prop where
  rcode : full.rcode = Dns.Rcode.yxDomain
  aa : full.header.aa = true
  dname_in : ∃ x ∈ full.answer, Dns.SameRR x d

/-- The reply when the DNAME `d` redirects `n`: an RCODE the DNAME rules
allow, AA, `d` and the CNAME it makes for `n` in the answer (RFC 6672 3.2
step 3c). -/
@[mk_iff dnameRedirect_iff]
structure DnameRedirect (cls : Fin (2 ^ 16)) (full : Dns.Message) (qn : Dns.Question) (n : Dns.Name)
    (d : Dns.RR) : Prop where
  rcode : (full.rcode = Dns.Rcode.noError ∨ full.rcode = Dns.Rcode.nxDomain ∨
      (full.rcode = Dns.Rcode.yxDomain ∧ ∃ d2 ∈ full.answer, d2.type.val = 39 ∧ d2.rclass = cls ∧
        ∃ n2, Dns.AnswerName qn full.answer cls n2 ∧ Dns.Name.AtOrBelow n2 d2.name ∧
          ¬ Dns.Name.Equiv n2 d2.name ∧ ∃ t2, d2.rdata = .fields [] [t2] [] ∧
            n2.dnameSubstitute d2.name t2 = .yxdomain) ∨
      (full.rcode = Dns.Rcode.servFail ∧ Dns.CnameLoopIn qn full.answer))
  aa : full.header.aa = true
  dname_in : ∃ x ∈ full.answer, Dns.SameRR x d
  synth : ∃ c, SynthIn full.answer n d c

/-- The DNAME part of `Dns.ZoneWildcardRules` at the reached name `n` (RFC
6672 3.1, 3.2 step 3c), its two outcomes by name. -/
def DnamePart (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR) (full : Dns.Message)
    (qn : Dns.Question) (n : Dns.Name) : Prop :=
  ¬ z.NameExists cls configured n →
    ∀ d ∈ configured, d.rclass = cls → d.type.val = 39 →
      Dns.Name.AtOrBelow d.name z.origin → Dns.Name.AtOrBelow n d.name → ¬ Dns.Name.Equiv n d.name →
      ∀ target, d.rdata = .fields [] [target] [] →
        (n.dnameSubstitute d.name target = .yxdomain → DnameYx full d) ∧
        (∀ n', n.dnameSubstitute d.name target = .redirected n' → DnameRedirect cls full qn n d)

/-- `DnamePart` is the DNAME part of `Dns.ZoneWildcardRules` as the spec
states it. -/
theorem dnamePart_iff {z : Dns.Zone} {cls : Fin (2 ^ 16)} {configured : List Dns.RR} {full : Dns.Message}
    {qn : Dns.Question} {n : Dns.Name} :
    DnamePart z cls configured full qn n ↔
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
                c.ttlRaw = d.ttlRaw)) := by
  simp only [DnamePart, dnameYx_iff, dnameRedirect_iff, synthIn_iff]

/-- The absent-name part of `Dns.ZoneWildcardRules` at the reached name `n`
for the question `qn` (RFC 1034 4.3.2 step 3c, 4.3.3, RFC 4592, RFC 8482 4.1). -/
def AbsentPart (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR) (full : Dns.Message)
    (qn : Dns.Question) (n : Dns.Name) (minimalAny : Bool := false) : Prop :=
  ¬ z.NameExists cls configured n → ¬ z.DnameMatch cls configured n →
    ((∃ src, Dns.WildcardSource z cls configured n src ∧
        (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
          (¬ ∃ c ∈ configured, c.rclass = cls ∧ Dns.Name.Equiv c.name src ∧
            c.type.val = Dns.RRType.cname) ∨
          Dns.BesideCnameAnswers cls configured qn.qtype.val src)) →
      full.rcode ≠ Dns.Rcode.nxDomain ∧ full.rcode ≠ Dns.Rcode.yxDomain) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
      if minimalAny && qn.qtype.val == Dns.RRType.any then
        (∃ a ∈ configured, a.rclass = cls ∧ Dns.Name.Equiv a.name src ∧
          (Dns.QuestionSelectsType qn.qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) ∧
          (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers cls configured qn.qtype.val src)) →
        ∃ t, (∃ a ∈ configured, a.rclass = cls ∧ Dns.Name.Equiv a.name src ∧ a.type.val = t) ∧
          ∀ a ∈ configured, a.rclass = cls → Dns.Name.Equiv a.name src → a.type.val = t →
            ∃ x ∈ full.answer, Dns.SameRR x { a with «name» := n }
      else
        ∀ a ∈ configured, a.rclass = cls → Dns.Name.Equiv a.name src →
          (Dns.QuestionSelectsType qn.qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) →
          (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers cls configured qn.qtype.val src) →
          ∃ x ∈ full.answer, Dns.SameRR x { a with «name» := n }) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
      Dns.BesideCnameAnswers cls configured qn.qtype.val src →
      ∀ x ∈ full.answer, x.rclass = cls → Dns.Name.Equiv x.name n → x.type.val ≠ Dns.RRType.cname) ∧
    (∀ src, Dns.WildcardSource z cls configured n src →
      full.rcode = Dns.Rcode.nxDomain ∨ full.rcode = Dns.Rcode.yxDomain →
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
      full.rcode ≠ Dns.Rcode.nxDomain ∧ full.rcode ≠ Dns.Rcode.yxDomain) ∧
    ∀ x ∈ full.answer, Dns.Name.Equiv x.name n → x.rclass = cls →
      (∃ a ∈ configured, Dns.SameRR a x) ∨ (∃ d ∈ configured, Dns.CnameSynthesizable d x)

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
  -- what row `i` does: answers when of zone `z` and at or below the name, else goes on
  have hrow : ∀ i : Usize, i.val < s.records_len.val →
      (DnsEffect.Responder.Store.NameExists.Hit MI s z x a i ∧
        ∃ hj : i.val < (recordRows MI s).length, ∃ y,
          rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
          ((recordRows MI s)[i.val]'hj).zone = z ∧ Dns.Name.AtOrBelow y.name n) ∨
      (DnsEffect.Responder.Store.NameExists.Pass MI s z x a i ∧
        ¬ ∃ hj : i.val < (recordRows MI s).length, ∃ y,
          rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
          ((recordRows MI s)[i.val]'hj).zone = z ∧ Dns.Name.AtOrBelow y.name n) := by
    intro i hi
    obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
    have hP : (∃ hj : i.val < (recordRows MI s).length, ∃ y',
          rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y' ∧
          ((recordRows MI s)[i.val]'hj).zone = z ∧ Dns.Name.AtOrBelow y'.name n) ↔
        ((recordRows MI s)[i.val]'hil).zone = z ∧ Dns.Name.AtOrBelow y.name n := by
      constructor
      · rintro ⟨hj, y', hy', hzb⟩
        rw [hy.rr, Option.some.injEq] at hy'; subst hy'; exact hzb
      · intro hzb; exact ⟨hil, y, hy.rr, hzb⟩
    rw [hP]
    by_cases hz : ((recordRows MI s)[i.val]'hil).zone = z
    · obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_below_rfc oc x _ a y.name n _ _ hy.owner.1 hv
        (drop_of_nameAt oc hov hy.owner) hx
      cases c
      · exact Or.inr ⟨.miss hrec hz hoc hc, fun hb => absurd (hcv.mpr hb.2) (by simp)⟩
      · exact Or.inl ⟨.mk hrec hz hoc hc, hz, hcv.mp rfl⟩
    · exact Or.inr ⟨.other hrec hz, fun hb => hz hb.1⟩
  obtain ⟨b, hs, hiff⟩ := DnsEffect.Responder.Store.Scan.decide
    (go := DnsEffect.Responder.Store.NameExists.Pass MI s z x a)
    (hit := DnsEffect.Responder.Store.NameExists.Hit MI s z x a)
    (P := fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ Dns.Name.AtOrBelow y.name n) hrow (by scalar_tac)
    s.records_len.val 0#usize (by omega)
  refine ⟨b, (DnsEffect.Responder.Store.name_exists_effect MI s z x a b).mpr hs, ?_⟩
  rw [hiff]
  constructor
  · rintro ⟨j, -, -, h⟩; exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    exact ⟨j, Nat.zero_le _, lt_records MI hg h.fst, h⟩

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

/-- `BestSoFar` at an index past the last zone row is `BestSoFar` at the
zone rows' end. -/
theorem BestSoFar.past {s : responder.Server M Z R B O S X} {cls : U16} {n : Dns.Name} {best : Option Usize}
    {bl : Usize} {i : Nat} (h : BestSoFar MI s cls n best bl i) (hi : (zoneRows MI s).length ≤ i) :
    BestSoFar MI s cls n best bl (zoneRows MI s).length :=
  ⟨fun b hb => (h.1 b hb).imp fun _ hr => hr.imp_right fun hr => hr.imp_right fun hr =>
      hr.imp_right fun hm j hj _ => hm j hj (by omega),
    fun hb j hj _ => h.2 hb j hj (by omega)⟩

/-- The best so far has at least the labels of every zone row before `i` of
the class at or above the name. -/
theorem BestSoFar.most {s : responder.Server M Z R B O S X} {cls : U16} {n : Dns.Name}
    {best : Option Usize} {bl : Usize} {i : Nat} (h : BestSoFar MI s cls n best bl i) {b : Usize}
    (hb : best = some b) :
    ∀ j (hj : j < (zoneRows MI s).length), j < i → ((zoneRows MI s)[j]).class = cls →
      Dns.Name.AtOrBelow n (originOf MI s j hj) → (originOf MI s j hj).length ≤ bl.val := by
  obtain ⟨_, hr⟩ := h.1 b hb
  obtain ⟨-, -, -, hm⟩ := hr
  exact hm

/-- `BestSoFar` goes past zone row `i` that does not beat the best so far:
not of the class, not above the name, or with no more labels. -/
theorem BestSoFar.keep {s : responder.Server M Z R B O S X} {cls : U16} {n : Dns.Name} {best : Option Usize}
    {bl : Usize} {i : Nat} (hil : i < (zoneRows MI s).length) (h : BestSoFar MI s cls n best bl i)
    (hnot : ((zoneRows MI s)[i]).class = cls → Dns.Name.AtOrBelow n (originOf MI s i hil) →
      best ≠ none ∧ (originOf MI s i hil).length ≤ bl.val) :
    BestSoFar MI s cls n best bl (i + 1) := by
  constructor
  · intro b hb
    exact (h.1 b hb).imp fun _ hr => hr.imp_right fun hr => hr.imp_right fun hr =>
      hr.imp_right fun hm j hj hji hc hbl => by
        by_cases hje : j = i
        · subst hje; exact (hnot hc hbl).2
        · exact hm j hj (by omega) hc hbl
  · intro hb j hj hji hc hbl
    by_cases hje : j = i
    · subst hje; exact (hnot hc hbl).1 hb
    · exact h.2 hb j hj (by omega) hc hbl

/-- `best_zone`'s walk keeps `BestSoFar`: from zone row `i` with the best so
far `acc`, it answers a best zone of all the zone rows. -/
theorem best_zone_walk (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (a : Usize) (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    {i : Usize} {acc : DnsEffect.Responder.Store.BestZone.Acc} {r : Option Usize}
    (h : DnsEffect.Responder.Store.Fold s.zones_len.val (DnsEffect.Responder.Store.BestZone.Step MI s x a cls)
      DnsEffect.Responder.Store.BestZone.Acc.best i acc r) :
    BestSoFar MI s cls n acc.best acc.labels i.val →
      ∃ bl : Usize, BestSoFar MI s cls n r bl (zoneRows MI s).length := by
  have hzl := zoneRows_length MI hg
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  induction h with
  | @done i acc ge => exact fun hbest => ⟨acc.labels, hbest.past MI (by omega)⟩
  | @next i i1 acc acc' r lt move succ rest ih =>
    intro hbest
    apply ih
    obtain ⟨hil, hzr⟩ := zone_view MI hlaw hg i lt
    have hor := origin_at MI hg i.val hil
    obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n (originOf MI s i.val hil) _ _ hv
      hor.1 hx (drop_of_nameAt oc hov hor)
    obtain ⟨l3, hl3, hl3v⟩ := DnsEngineNames.zones_labels_rfc oc _ (originOf MI s i.val hil) _ hor.1
      (drop_of_nameAt oc hov hor)
    rw [succ]
    cases move with
    | otherClass read cls' =>
      have e := DnsEffect.Lib.ok_inj (read.symm.trans hzr); subst e
      exact hbest.keep MI hil fun hc _ => absurd hc cls'
    | notBelow read cls' octets below =>
      have e := DnsEffect.Lib.ok_inj (read.symm.trans hzr); subst e
      have eo := DnsEffect.Lib.ok_inj (octets.symm.trans hoc); subst eo
      rw [hcb, ok.injEq] at below; subst below
      exact hbest.keep MI hil fun _ hbl => absurd (hcv.mpr hbl) (by simp)
    | worse read cls' octets below labels notBetter =>
      have e := DnsEffect.Lib.ok_inj (read.symm.trans hzr); subst e
      have eo := DnsEffect.Lib.ok_inj (octets.symm.trans hoc); subst eo
      rw [hl3, ok.injEq] at labels; subst labels
      obtain ⟨best, bl⟩ := acc
      cases best with
      | none => simp [DnsEffect.Responder.Store.BestZone.better] at notBetter
      | some b0 =>
        simp only [DnsEffect.Responder.Store.BestZone.better, decide_eq_false_iff_not, gt_iff_lt,
          not_lt] at notBetter
        exact hbest.keep MI hil fun _ _ => ⟨by simp, by scalar_tac⟩
    | better read cls' octets below labels isBetter =>
      have e := DnsEffect.Lib.ok_inj (read.symm.trans hzr); subst e
      have eo := DnsEffect.Lib.ok_inj (octets.symm.trans hoc); subst eo
      rw [hl3, ok.injEq] at labels; subst labels
      rw [hcb, ok.injEq] at below
      refine ⟨fun b hb => ?_, fun hb => by cases hb⟩
      cases hb
      refine ⟨hil, cls', hcv.mp below, hl3v, fun j hj hji hcj hblj => ?_⟩
      by_cases hje : j = i.val
      · subst hje; exact hl3v.symm.le
      · obtain ⟨best, bl⟩ := acc
        cases best with
        | none => exact absurd hblj (hbest.2 rfl j hj (by omega) hcj)
        | some b0 =>
          have hle : (originOf MI s j hj).length ≤ bl.val := hbest.most MI rfl j hj (by omega) hcj hblj
          simp only [DnsEffect.Responder.Store.BestZone.better, decide_eq_true_eq, gt_iff_lt] at isBetter
          have : bl.val < l3.val := by scalar_tac
          show (originOf MI s j hj).length ≤ l3.val
          omega

/-- `best_zone`: the zone row of the class at or above the name with the
most labels, or none when no zone row of the class is at or above it. -/
theorem best_zone_full (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (a : Usize) (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {r : Option Usize}
    (h : responder.store.Server.best_zone MI s x a cls = ok r) :
    ∃ bl : Usize, BestSoFar MI s cls n r bl (zoneRows MI s).length :=
  best_zone_walk MI hlaw hg x a cls n rest hv hx
    ((DnsEffect.Responder.Store.best_zone_effect MI s x a cls r).mp h)
    ⟨fun _ h => (by cases h), fun _ j _ hj => absurd hj (by simp)⟩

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
  obtain ⟨st, hst⟩ := ref_ok hlaw.stage s.arenas.stage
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
  obtain ⟨t, t2, rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩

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
  have hg := hI.good; have hd := hI.data
  obtain ⟨L, hR⟩ := hI.rows
  have hb := hR.built; have hf := hR.allFrom; have ho := hR.isOpen; have ha := hR.an
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := add_moves MI hlaw s rp .Answer i .Own rp.staged.val le_rfl Ls hLs h
  obtain ⟨hg', hd'⟩ := keeps_good MI hmv.keeps hg
  have hAB15 := add_built MI hlaw hg rp L .Answer i .Own [] hi hb ho
    (fun a l h => by cases h) h
  have e1 := hAB15.rcode; have e2 := hAB15.aa; have e3 := hAB15.blocked; have hadd := hAB15.on_ok
  refine ⟨hmv, ⟨e1, e2, e3⟩, fun d hdd => ?_⟩
  obtain ⟨hil, y, hAA16⟩ := hadd d hdd; have hy := hAA16.rr
  have hb' := hAA16.built; have hdl := hAA16.staged; have hat := hAA16.data
  have hyh := held_of_row MI s i.val hil hy
  rw [hd] at hyh
  have han : (L.add .Answer y).an = A ++ [y] := by
    show L.an ++ [{ y with «name» := y.name }] = A ++ [y]
    rw [ha]
  have hall : AllFrom held (L.add .Answer y) := allFrom_add hf (Or.inl ⟨y, hyh, rfl⟩) (by simp [rank])
  refine ⟨hil, y, hy, AInv.ofRows hg' (by rw [hd', hd])
    { built := hb', allFrom := hall, isOpen := open_add _ ho, an := han }, hdl, hat⟩

/-- What the end of `node`'s walk leaves: the answer section as it was, AA
and the Blocked flag kept; NODATA (NOERROR) with the zone's SOA when nothing
was added, the RCODE kept otherwise. -/
structure WalkEnd (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (A : List Dns.RR) (rp : responder.write.Reply) (added : I32) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop where
  ainv : ∃ ph, AInv MI config held ph A s' rp'
  aa : rp'.aa = rp.aa
  blocked : rp'.blocked = rp.blocked
  nodata : added = 0#i32 → rp'.rcode = responder.write.NOERROR
  answered : added ≠ 0#i32 → rp'.rcode = rp.rcode

/-- The end of `node`'s walk, past the last row: `Done`, with `WalkEnd`. -/
theorem walk_end (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {held : List Dns.RR}
    {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) {z at_ : Usize} {qtype : U16} {fresh : Bool}
    (hz : z.val < s.zones_len.val) {added : I32} {i : Usize} (hi : s.records_len.val ≤ i.val)
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i r s' rp') :
    ∀ st, r = .Ok st → st = .Done ∧ WalkEnd MI config held A rp added s' rp' := by
  intro st hst
  cases w with
  | pass cell step rest => exact absurd cell.lt (by omega)
  | put cell put count step rest => exact absurd cell.lt (by omega)
  | full cell put => exact absurd cell.lt (by omega)
  | @nodata _ s1 _ rp1 _ r1 past neg =>
    cases r1 with
    | Err e => cases hst
    | Ok u =>
      cases hst
      cases u
      obtain ⟨-, hn⟩ := negative_ainv MI hlaw hI (by simp [rank]) z hz _ neg
      obtain ⟨I1, hrc, haa, hbl⟩ := hn rfl
      refine ⟨rfl, ?_⟩
      exact {
        ainv := ⟨_, I1⟩
        aa := haa
        blocked := hbl
        nodata := fun _ => hrc
        answered := fun h' => absurd rfl h' }
  | @answered _ s1 _ rp1 _ _ r1 past some addl =>
    cases r1 with
    | Err e => cases hst
    | Ok u =>
      cases hst
      cases u
      obtain ⟨⟨e1, e2, e3⟩, hn⟩ := additional_ainv MI hlaw hI addl
      refine ⟨rfl, ?_⟩
      exact {
        ainv := ⟨_, hn rfl⟩
        aa := e2
        blocked := e3
        nodata := fun h' => absurd h' some
        answered := fun _ => e1 }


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
