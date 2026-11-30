import Dns.Spec.ProtoSpec

section

namespace Dns
theorem Name.dnameSubstitute_owner (owner target : Name) :
    owner.dnameSubstitute owner target = .unmatched := by
  simp [dnameSubstitute, dnameReplacement]

theorem Name.dnameSubstitute_valid {query owner target name : Name}
    (hq : query.Valid) (ht : target.Valid)
    (hs : query.dnameSubstitute owner target = .redirected name) : name.Valid := by
  cases hr : query.dnameReplacement owner target with
  | none => simp [dnameSubstitute, hr] at hs
  | some result =>
    by_cases hlen : result.wireLength ≤ 255
    · simp only [dnameSubstitute, hr, hlen, ↓reduceIte, DnameResult.redirected.injEq] at hs
      subst name
      unfold dnameReplacement at hr
      dsimp only at hr
      split at hr
      · cases hr
        refine ⟨?_, hlen⟩
        intro label hl
        rcases List.mem_append.mp hl with h | h
        · exact hq.1 label (List.mem_of_mem_take h)
        · exact ht.1 label h
      · cases hr
    · simp [dnameSubstitute, hr, hlen] at hs

theorem Name.dnameSubstitute_overflow {query owner target : Name} :
    query.dnameSubstitute owner target = .yxdomain ↔
      ∃ name, query.dnameReplacement owner target = some name ∧ 255 < name.wireLength := by
  unfold dnameSubstitute
  cases h : query.dnameReplacement owner target with
  | none => simp
  | some name => by_cases hn : name.wireLength ≤ 255 <;> simp [hn] <;> omega

/-- The Z bit is clear exactly when the three-bit field is below 4. -/
theorem Header.zBit_eq_false_iff (h : Header) : h.zBit = false ↔ h.z.val < 4 := by
  have := h.z.isLt
  unfold Header.zBit
  constructor
  · intro hz
    have : h.z.val / 4 % 2 ≠ 1 := by simpa using hz
    omega
  · intro hz
    have : h.z.val / 4 = 0 := by omega
    simp [this]

namespace Opcode
end Opcode
namespace Rcode
end Rcode
namespace RRType
end RRType
namespace RRClass
end RRClass
/-- A response with AD clear meets `AdResponseRule` whatever the server
considers authentic: a server that validates nothing sends AD clear. -/
theorem adResponseRule_of_ad_false (authentic : RR → Prop) {r : Message}
    (h : r.header.ad = false) : AdResponseRule authentic r := by
  intro _ had
  rw [h] at had
  cases had

/-- A name server that validates nothing (RFC 4035 5 is not run) and has no
explicitly configured local policy for zone data considers nothing
authentic: `AuthenticByPolicy` then leaves no RR authentic, whatever its zone
data is and however it was obtained. -/
theorem authentic_none_of_policy {zoneData authentic : RR → Prop} {securelyObtained : Prop}
    (h : AuthenticByPolicy (fun _ => False) zoneData securelyObtained False authentic) :
    ∀ x, ¬ authentic x := by
  intro x hx
  rcases h x hx with hv | ⟨_, _, hc⟩
  · exact hv
  · exact hc

/-- A four-octet IPv4 value cannot be provisioned as an IN/AAAA record
(RFC 3596 sections 2.1 and 2.2). This holds for every encoding context. -/
theorem RR.aaaa_not_a (name : Name) (ttl : Fin (2 ^ 32)) (addr : Fin (2 ^ 32)) :
    ¬ RR.WireValid ⟨name, 28, 1, ttl, .a addr⟩ := by
  rintro ⟨⟨b, tbl, s, e, h⟩, _⟩
  change (match decodeRData b false tbl .aaaa s e with
    | .ok (d, _) => d == .a addr
    | .error _ => false) = true at h
  cases he : expectEnd (s + 16) e <;>
    simp [decodeRData, he, bind, Except.bind, pure, Except.pure] at h

private theorem recased_member {as bs : List RR} (h : Recasing as bs) :
    ∀ a ∈ as, ∃ b ∈ bs, RR.Recased a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- Changing the ASCII case of answer owners, at an intermediate CNAME or at
the final owner, reaches the same names (RFC 4343 section 3). -/
theorem answerName_recase {q : Question} {as bs : List RR} {cls : Fin (2 ^ 16)} {n : Name}
    (h : Recasing as bs) (hn : AnswerName q as cls n) :
    AnswerName q bs cls n := by
  induction hn with
  | question n he => exact .question n he
  | cname r n hr hc ht hd _ hq1 hq2 ih =>
    obtain ⟨b, hb, he, heq⟩ := recased_member h r hr
    have hc' : b.rclass = cls := by rw [← heq]; exact hc
    have ht' : b.type.val = RRType.cname := by rw [← heq]; exact ht
    have hd' : b.rdata = .cname n := by rw [← heq]; exact hd
    exact .cname b n hb hc' ht' hd' (.equiv _ _ ih he) hq1 hq2
  | equiv m n _ he ih => exact .equiv m n ih he

/-- Terminal classification does not depend on the ASCII case of any
answer owner (RFC 1034 section 4.3.2, RFC 4343 section 3). -/
theorem terminalAnswer_recase {q full full' : Message} (cls : Fin (2 ^ 16))
    (h : Recasing full.answer full'.answer) :
    TerminalAnswer q full cls ↔ TerminalAnswer q full' cls := by
  have forward : ∀ {f g : Message}, Recasing f.answer g.answer →
      TerminalAnswer q f cls → TerminalAnswer q g cls := by
    intro f g hfg ht qn hq hcls
    obtain ⟨r, hr, hc, hn, hs, hx⟩ := ht qn hq hcls
    obtain ⟨b, hb, he, heq⟩ := recased_member hfg r hr
    refine ⟨b, hb, ?_, .equiv _ _ (answerName_recase hfg hn) he, ?_, ?_⟩
    · rw [← heq]; exact hc
    · rw [← heq]; exact hs
    · rcases hx with hx | hx
      · left; rw [← heq]; exact hx
      · right
        rintro ⟨c, hcm, hcc, hct, hcn⟩
        obtain ⟨c', hc', hce, hceq⟩ := recased_member hfg.symm c hcm
        apply hx
        refine ⟨c', hc', ?_, ?_, ?_⟩
        · rw [← hceq]; exact hcc
        · rw [← hceq]; exact hct
        · exact Eq.trans (Eq.symm hce) (Eq.trans hcn (Eq.symm he))
  exact ⟨forward h, forward h.symm⟩

/-- Required authority is uniform across an RRSet by construction, rather
than a condition that a caller must supply (RFC 2181 sections 5.1 and 9). -/
theorem authorityRequired_sameSet (q full : Message) (a b : RR) (h : SameRRSet a b) :
    AuthorityRequired q full a ↔ AuthorityRequired q full b := by
  unfold AuthorityRequired
  rw [h.2.1, h.2.2.1]

/-- In-domain glue is a property of the whole RRSet (RFC 2181 sections 5.1
and 9): it depends on the owner only up to case, the class and the type. -/
theorem inDomainGlue_sameSet (q full : Message) (a b : RR) (h : SameRRSet a b) :
    InDomainGlue q full a ↔ InDomainGlue q full b := by
  obtain ⟨hn, hc, ht, _, _⟩ := h
  unfold InDomainGlue
  rw [← ht, ← hc]
  constructor
  · rintro ⟨hty, ns, hns, hreq, hnt, hcls, t, hd, he, hb⟩
    exact ⟨hty, ns, hns, hreq, hnt, hcls, t, hd, hn.symm.trans he, hb⟩
  · rintro ⟨hty, ns, hns, hreq, hnt, hcls, t, hd, he, hb⟩
    exact ⟨hty, ns, hns, hreq, hnt, hcls, t, hd, hn.trans he, hb⟩

private theorem decodeRecords_count {msg : Bytes} {opq : Bool} :
    ∀ n {tbl : Table} {pos : Nat} {rs : List AdditionalRecord} {p : Nat} {t : Table},
    decodeRecords msg opq n tbl pos = .ok (rs, p, t) → rs.length = n
  | 0, _, _, _, _, _, h => by cases h; rfl
  | n + 1, tbl, pos, rs, p, t, h => by
    simp only [decodeRecords, bind, Except.bind] at h
    split at h
    · cases h
    rename_i v hd
    obtain ⟨r, p1, t1⟩ := v
    split at h
    · cases h
    rename_i v hr
    obtain ⟨rest, p2, t2⟩ := v
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    exact congrArg Nat.succ (decodeRecords_count n hr)

private theorem plainRRs_count : ∀ {rs : List AdditionalRecord} {rrs : List RR},
    plainRRs rs = .ok rrs → rrs.length = rs.length
  | [], _, h => by cases h; rfl
  | .opt _ :: _, _, h => by cases h
  | .rr r :: rs, _, h => by
    simp only [plainRRs, bind, Except.bind] at h
    split at h
    · cases h
    rename_i rest hr
    cases h
    exact congrArg Nat.succ (plainRRs_count hr)

private theorem be16_bound (msg : Bytes) (i : Nat) : be16 msg i < 2 ^ 16 := by
  have hl : (slice msg i 2).length ≤ 2 := List.length_take_le _ _
  unfold be16
  generalize slice msg i 2 = bs at *
  rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · decide
  · simp only [beNat, List.foldl_cons, List.foldl_nil]
    have ha : a.toNat < 256 := a.toNat_lt_size
    omega
  · simp only [beNat, List.foldl_cons, List.foldl_nil]
    have ha : a.toNat < 256 := a.toNat_lt_size
    have hb : b.toNat < 256 := b.toNat_lt_size
    omega
  · simp at hl

/-- Every actual answer count fits ANCOUNT, independently of compression.
A logical answer list of 65,536 records therefore has no full encoding
(RFC 1035 section 4.1.1). -/
theorem encodes_answer_count {m : Message} {b : Bytes} (h : Encodes m b) :
    m.answer.length < 2 ^ 16 := by
  obtain ⟨⟨actual, hd, hc⟩, _, _⟩ := h
  have heq : actual.answer.length = m.answer.length := by
    have := congrArg (fun m : Message => m.answer.length) hc
    simpa [Message.canon] using this
  suffices actual.answer.length = be16 b 6 by rw [← heq, this]; exact be16_bound b 6
  simp only [decode, decodeWith, bind, Except.bind, pure, Except.pure] at hd
  split at hd
  · cases hd
  split at hd
  · cases hd
  rename_i v hq
  obtain ⟨qs, p1, t1⟩ := v
  split at hd
  · cases hd
  rename_i v ha
  obtain ⟨an, p2, t2⟩ := v
  split at hd
  · cases hd
  rename_i rrs hp
  have hn := (plainRRs_count hp).trans (decodeRecords_count _ ha)
  repeat' split at hd
  all_goals first | (cases hd; exact hn) | (cases hd)

/-- RFC 2181 section 9: omission of derived required data forces TC.
In particular a caller cannot elect to drop a referral NS or negative SOA
with TC clear by supplying a different requirement predicate. -/
theorem truncation_required_tc {limit : Nat} {q full sent : Message} {fb : Option Bytes} {rb : Bytes}
    (h : Truncation limit q full fb sent rb) (r : RR)
    (hr : r ∈ full.records) (needed : NeededInResponse q full r) (missing : r ∉ sent.records) :
    sent.header.tc = true := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, tc, _⟩
  exact tc.mpr ⟨r, hr, needed, missing⟩

/-! ### No valid message places a binary label

Decoding (either profile) and `placesBinaryLabel` read the same name fields:
every name field `decodeWith` decodes, `scanName` steps over to the same
end. A pointer that decodes targets a table entry, and every table entry is
a position some earlier name field read without an extended label, so
following the pointer through the message (`pointsToBinaryLabel`) finds no
binary label either. -/

/- RFC text (verbatim):
RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- No name read from a table entry's offset reaches a binary label. -/
private def TableClean (msg : Bytes) (tbl : Table) : Prop :=
  ∀ p n, (p, n) ∈ tbl → ∀ fuel, pointsToBinaryLabel msg fuel p = false

private theorem mem_of_lookup {a : Nat} {t : Name} : ∀ {tbl : Table},
    tbl.lookup a = some t → (a, t) ∈ tbl
  | [], h => by simp [List.lookup] at h
  | (k, v) :: rest, h => by
    by_cases hk : a = k
    · subst hk
      simp [List.lookup] at h
      subst h
      exact List.mem_cons_self
    · have hk' : (a == k) = false := by simp [hk]
      have : List.lookup a rest = some t := by
        simpa [List.lookup, hk'] using h
      exact List.mem_cons_of_mem _ (mem_of_lookup this)

/-- A name field that `readLabels` reads ends where `scanName` ends it, and no
name read from its start, its labels or its terminator reaches a binary
label. -/
private theorem readLabels_clean (msg : Bytes) (tbl : Table) (htbl : TableClean msg tbl)
    (limit : Nat) (hlim : limit ≤ msg.length) (pos : Nat) :
    ∀ ls tpos tail e, readLabels msg tbl limit pos = .ok (ls, tpos, tail, e) →
      scanName msg limit pos = .ok e ∧
      (∀ fuel, pointsToBinaryLabel msg fuel pos = false) ∧
      (∀ p l, (p, l) ∈ ls → ∀ fuel, pointsToBinaryLabel msg fuel p = false) ∧
      (∀ fuel, pointsToBinaryLabel msg fuel tpos = false) := by
  intro ls tpos tail e h
  rw [readLabels] at h
  split at h
  case isFalse => cases h
  case isTrue hp =>
  have hpl : pos < msg.length := by omega
  dsimp only at h
  split at h
  case isTrue h0 =>
    cases h
    have hc : ∀ fuel, pointsToBinaryLabel msg fuel pos = false := by
      intro fuel
      cases fuel with
      | zero => rfl
      | succ k => rw [pointsToBinaryLabel]; simp [hpl, h0]
    exact ⟨by rw [scanName]; simp [hp, h0], hc, by simp, hc⟩
  case isFalse h0 =>
  split at h
  case isTrue h64 =>
    split at h
    case isFalse => cases h
    case isTrue hfit =>
    split at h
    case h_2 => cases h
    case h_1 ls' tpos' tail' e' hrec =>
    cases h
    obtain ⟨hs, hnext, hls, ht⟩ :=
      readLabels_clean msg tbl htbl limit hlim (pos + 1 + octet msg pos) ls' tpos tail e hrec
    have hc : ∀ fuel, pointsToBinaryLabel msg fuel pos = false := by
      intro fuel
      cases fuel with
      | zero => rfl
      | succ k =>
        rw [pointsToBinaryLabel]
        have hfl : pos + 1 + octet msg pos ≤ msg.length := by omega
        simp [hpl, h0, h64, hfl, hnext]
    refine ⟨?_, hc, ?_, ht⟩
    · rw [scanName]; simp [hp, h0, h64, hfit, hs]
    · intro p l hmem fuel
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩ | hmem
      · exact hc fuel
      · exact hls p l hmem fuel
  case isFalse h64 =>
  split at h
  case isTrue h192 =>
    split at h
    case isFalse => cases h
    case isTrue hfit =>
    split at h
    case h_2 => cases h
    case h_1 tl hlook =>
    cases h
    have hclean := htbl _ _ (mem_of_lookup hlook)
    have hc : ∀ fuel, pointsToBinaryLabel msg fuel pos = false := by
      intro fuel
      cases fuel with
      | zero => rfl
      | succ k =>
        rw [pointsToBinaryLabel]
        have hfl : pos + 2 ≤ msg.length := by omega
        simp [hpl, h0, h64, h192, hfl, hclean]
    exact ⟨by rw [scanName]; simp [hp, h0, h64, h192, hfit, hclean], hc, by simp, hc⟩
  case isFalse h192 =>
  split at h <;> cases h
termination_by limit - pos
decreasing_by omega


private theorem tableClean_append {msg : Bytes} {a b : Table} (ha : TableClean msg a)
    (hb : TableClean msg b) : TableClean msg (a ++ b) := by
  intro p n hmem
  rcases List.mem_append.mp hmem with h | h
  · exact ha p n h
  · exact hb p n h

private theorem mem_suffixEntries {p : Nat} {n : Name} : ∀ {ls : List (Nat × Label)} {tail : Name},
    (p, n) ∈ suffixEntries ls tail → ∃ l, (p, l) ∈ ls
  | [], _, h => by simp [suffixEntries] at h
  | (q, l) :: rest, tail, h => by
    simp only [suffixEntries, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h
    · exact ⟨l, List.mem_cons_self⟩
    · obtain ⟨l', hl'⟩ := mem_suffixEntries h
      exact ⟨l', List.mem_cons_of_mem _ hl'⟩

private theorem decodeName_clean {msg : Bytes} {tbl : Table} (htbl : TableClean msg tbl)
    {limit : Nat} (hlim : limit ≤ msg.length) {pos : Nat} {n : Name} {e : Nat} {tbl' : Table}
    (h : decodeName msg tbl limit pos = .ok (n, e, tbl')) :
    scanName msg limit pos = .ok e ∧ TableClean msg tbl' := by
  unfold decodeName at h
  cases hr : readLabels msg tbl limit pos with
  | error err => simp [hr, bind, Except.bind] at h
  | ok v =>
    obtain ⟨ls, tpos, tail, e'⟩ := v
    simp only [hr, bind, Except.bind] at h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h
      obtain ⟨hs, _, hls, ht⟩ := readLabels_clean msg tbl htbl limit hlim pos ls tpos tail e' hr
      refine ⟨hs, ?_⟩
      intro p m hmem
      rcases List.mem_append.mp hmem with hm | hm
      · obtain ⟨l, hl⟩ := mem_suffixEntries hm
        exact hls p l hl
      · simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | hm
        · exact ht
        · exact htbl p m hm

private theorem decodeRDataNames_clean {msg : Bytes} {compressed : Bool} {e : Nat}
    (hlim : e ≤ msg.length) : ∀ (k p : Nat) (tbl : Table) {ns : List Name} {p' : Nat}
    {tbl' : Table}, TableClean msg tbl →
    decodeRDataNames msg compressed e k p tbl = .ok (ns, p', tbl') →
    scanNames msg e k p = .ok p' ∧ TableClean msg tbl'
  | 0, p, tbl, ns, p', tbl', htbl, h => by
    simp only [decodeRDataNames, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨rfl, htbl⟩
  | k + 1, p, tbl, ns, p', tbl', htbl, h => by
    simp only [decodeRDataNames, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hn
      obtain ⟨n, q, entries⟩ := v
      have hlook : TableClean msg (if compressed then tbl else []) := by
        split
        · exact htbl
        · intro _ _ hm; cases hm
      obtain ⟨hs, hent⟩ := decodeName_clean hlook hlim hn
      have hnext : TableClean msg (if compressed then entries else entries ++ tbl) := by
        split
        · exact hent
        · exact tableClean_append hent htbl
      split at h
      · cases h
      · rename_i w hrest
        obtain ⟨ns', q', tbl''⟩ := w
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        obtain ⟨hs', hc⟩ := decodeRDataNames_clean hlim k q _ hnext hrest
        refine ⟨?_, hc⟩
        simp only [scanNames, bind, Except.bind, hs, hs']


private theorem decodeExtension_clean {msg : Bytes} {legacy : Bool} {tbl : Table}
    (htbl : TableClean msg tbl) {fmt : RDataFormat} {s e : Nat} (hlim : e ≤ msg.length)
    {rd : RData} {tbl' : Table} (h : decodeExtension msg legacy tbl fmt s e = .ok (rd, tbl')) :
    ∃ prefixLen count p, extensionLayout msg fmt s e = .ok (prefixLen, count) ∧
      s + prefixLen ≤ e ∧ scanNames msg e count (s + prefixLen) = .ok p ∧
      TableClean msg tbl' := by
  unfold decodeExtension at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hl
    obtain ⟨prefixLen, count⟩ := v
    split at h
    · cases h
    · rename_i hfit
      split at h
      · cases h
      · rename_i w hn
        obtain ⟨names, p, tbl''⟩ := w
        obtain ⟨hs, hc⟩ := decodeRDataNames_clean hlim count _ tbl htbl hn
        have htail : tbl' = tbl'' := by
          revert h
          split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
            expectEnd] <;> (repeat' split) <;> simp_all
        subst htail
        exact ⟨prefixLen, count, p, hl, by omega, hs, hc⟩


private theorem scanNames_one {msg : Bytes} {e s q : Nat} (h : scanName msg e s = .ok q) :
    scanNames msg e 1 s = .ok q := by
  simp only [scanNames, bind, Except.bind, h]

private theorem decodeRData_clean {msg : Bytes} {opq : Bool} {tbl : Table}
    (htbl : TableClean msg tbl) {fmt : RDataFormat} {s e : Nat} (hlim : e ≤ msg.length)
    {rd : RData} {tbl' : Table} (h : decodeRData msg opq tbl fmt s e = .ok (rd, tbl')) :
    scanRData msg fmt s e = .ok () ∧ TableClean msg tbl' := by
  suffices key : ∃ pl c p, rdataNameLayout msg fmt s e = .ok (pl, c) ∧
      (s + pl ≤ e → scanNames msg e c (s + pl) = .ok p) ∧ TableClean msg tbl' by
    obtain ⟨pl, c, p, hl, hs, hc⟩ := key
    refine ⟨?_, hc⟩
    unfold scanRData
    rw [hl]
    by_cases hf : s + pl ≤ e
    · simp [hf, hs hf]
    · simp [hf]
  -- One name field filling the RDATA.
  have one : ∀ {mk : Name → RData},
      (do
        let (n, p, tbl) ← decodeName msg tbl e s
        expectEnd p e
        pure (mk n, tbl) : Except DecodeError (RData × Table)) = .ok (rd, tbl') →
      ∃ p, scanNames msg e 1 (s + 0) = .ok p ∧ TableClean msg tbl' := by
    intro mk hd
    cases hn : decodeName msg tbl e s with
    | error err => simp [hn, bind, Except.bind] at hd
    | ok v =>
      obtain ⟨n, p, t⟩ := v
      obtain ⟨hs, hc⟩ := decodeName_clean htbl hlim hn
      cases hx : expectEnd p e with
      | error err => simp [hn, hx, bind, Except.bind] at hd
      | ok u =>
        simp only [hn, hx, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hd
        obtain ⟨_, rfl⟩ := hd
        exact ⟨p, scanNames_one hs, hc⟩
  -- No name field: the table is unchanged.
  have none : tbl' = tbl → ∃ p, (s + 0 ≤ e → scanNames msg e 0 (s + 0) = .ok p) ∧
      TableClean msg tbl' := by
    intro ht
    subst ht
    exact ⟨s + 0, fun _ => rfl, htbl⟩
  cases fmt
  all_goals simp only [decodeRData] at h
  case ns | md | mf | cname | mb | mg | mr | ptr =>
    obtain ⟨p, hs, hc⟩ := one h
    exact ⟨0, 1, p, rfl, fun _ => hs, hc⟩
  case soa | minfo =>
    cases hn : decodeName msg tbl e s with
    | error err => simp [hn, bind, Except.bind] at h
    | ok v =>
      obtain ⟨n1, p1, t1⟩ := v
      obtain ⟨hs1, hc1⟩ := decodeName_clean htbl hlim hn
      cases hn2 : decodeName msg t1 e p1 with
      | error err => simp [hn, hn2, bind, Except.bind] at h
      | ok w =>
        obtain ⟨n2, p2, t2⟩ := w
        obtain ⟨hs2, hc2⟩ := decodeName_clean hc1 hlim hn2
        have ht : t2 = tbl' := by
          revert h
          simp only [hn, hn2, bind, Except.bind]
          split <;> simp_all [pure, Except.pure]
        subst ht
        exact ⟨0, 2, p2, rfl, fun _ => by simp [scanNames, bind, Except.bind, hs1, hs2], hc2⟩
  case mx =>
    by_cases hg : s + 2 > e
    · simp [hg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · cases hn : decodeName msg tbl e (s + 2) with
      | error err => simp [hg, hn, bind, Except.bind] at h
      | ok v =>
        obtain ⟨n, p, t⟩ := v
        obtain ⟨hs, hc⟩ := decodeName_clean htbl hlim hn
        have ht : t = tbl' := by
          revert h
          simp only [hg, hn, bind, Except.bind, ↓reduceIte]
          split <;> simp_all [pure, Except.pure]
        subst ht
        exact ⟨2, 1, p, rfl, fun _ => scanNames_one hs, hc⟩
  case a | hinfo | txt | wks | aaaa | null | unknown =>
    obtain ⟨p, hs, hc⟩ := none (by
      revert h
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
        expectEnd]
      repeat' split
      all_goals simp_all)
    exact ⟨0, 0, p, rfl, hs, hc⟩
  all_goals
    obtain ⟨pl, c, p, hl, _, hs, hc⟩ := decodeExtension_clean htbl hlim h
    exact ⟨pl, c, p, hl, fun _ => hs, hc⟩


private theorem decodeQuestion_clean {msg : Bytes} {tbl : Table} (htbl : TableClean msg tbl)
    {pos : Nat} {q : Question} {p : Nat} {tbl' : Table}
    (h : decodeQuestion msg tbl pos = .ok (q, p, tbl')) :
    scanQuestion msg pos = .ok p ∧ TableClean msg tbl' := by
  cases hn : decodeName msg tbl msg.length pos with
  | error err => simp [decodeQuestion, hn, bind, Except.bind] at h
  | ok v =>
    obtain ⟨n, e, t⟩ := v
    obtain ⟨hs, hc⟩ := decodeName_clean htbl (Nat.le_refl _) hn
    by_cases hq : e + 4 > msg.length
    · simp [decodeQuestion, hn, hq, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at h
    · simp only [decodeQuestion, hn, hq, bind, Except.bind, pure, Except.pure] at h
      simp at h
      obtain ⟨_, rfl, rfl⟩ := h
      refine ⟨?_, hc⟩
      simp [scanQuestion, hs, hq, bind, Except.bind, pure, Except.pure]

private theorem decodeQuestions_clean {msg : Bytes} : ∀ (k : Nat) {tbl : Table} {pos : Nat}
    {qs : List Question} {p : Nat} {tbl' : Table}, TableClean msg tbl →
    decodeQuestions msg k tbl pos = .ok (qs, p, tbl') →
    scanEntries (scanQuestion msg) k pos = .ok p ∧ TableClean msg tbl'
  | 0, tbl, pos, qs, p, tbl', htbl, h => by
    simp only [decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨rfl, htbl⟩
  | k + 1, tbl, pos, qs, p, tbl', htbl, h => by
    cases hq : decodeQuestion msg tbl pos with
    | error err => simp [decodeQuestions, hq, bind, Except.bind] at h
    | ok v =>
      obtain ⟨q, p1, t1⟩ := v
      obtain ⟨hs1, hc1⟩ := decodeQuestion_clean htbl hq
      cases hr : decodeQuestions msg k t1 p1 with
      | error err => simp [decodeQuestions, hq, hr, bind, Except.bind] at h
      | ok w =>
        obtain ⟨qs', p2, t2⟩ := w
        obtain ⟨hs2, hc2⟩ := decodeQuestions_clean k hc1 hr
        simp only [decodeQuestions, hq, hr, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        exact ⟨by simp [scanEntries, bind, Except.bind, hs1, hs2], hc2⟩

private theorem decodeRecord_clean {msg : Bytes} {opq : Bool} {tbl : Table}
    (htbl : TableClean msg tbl) {pos : Nat} {r : AdditionalRecord} {p : Nat} {tbl' : Table}
    (h : decodeRecord msg opq tbl pos = .ok (r, p, tbl')) :
    scanRecord msg pos = .ok p ∧ TableClean msg tbl' := by
  cases hn : decodeName msg tbl msg.length pos with
  | error err => simp [decodeRecord, hn, bind, Except.bind] at h
  | ok v =>
    obtain ⟨n, e, t⟩ := v
    obtain ⟨hs, hc⟩ := decodeName_clean htbl (Nat.le_refl _) hn
    by_cases hf : e + 10 > msg.length
    · simp [decodeRecord, hn, hf, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at h
    by_cases he : e + 10 + be16 msg (e + 8) > msg.length
    · simp [decodeRecord, hn, hf, he, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at h
    by_cases ho : be16 msg e = RRType.opt
    · have ht : t = tbl' ∧ p = e + 10 + be16 msg (e + 8) := by
        revert h
        simp only [decodeRecord, hn, hf, he, ho, bind, Except.bind, ↓reduceIte]
        repeat' split
        all_goals simp_all [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
      obtain ⟨rfl, rfl⟩ := ht
      refine ⟨?_, hc⟩
      simp [scanRecord, hs, hf, he, ho, bind, Except.bind, pure, Except.pure]
    · cases hd : decodeRData msg opq t (rdataFormat (be16 msg e) (be16 msg (e + 2)))
          (e + 10) (e + 10 + be16 msg (e + 8)) with
      | error err =>
        simp [decodeRecord, hn, hf, he, ho, hd, bind, Except.bind] at h
      | ok w =>
        obtain ⟨rd, t2⟩ := w
        obtain ⟨hsr, hc2⟩ := decodeRData_clean hc (by omega) hd
        simp only [decodeRecord, hn, hf, he, ho, hd, bind, Except.bind, pure, Except.pure,
          ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        refine ⟨?_, hc2⟩
        simp [scanRecord, hs, hf, he, ho, hsr, bind, Except.bind, pure, Except.pure]

private theorem decodeRecords_clean {msg : Bytes} {opq : Bool} : ∀ (k : Nat) {tbl : Table}
    {pos : Nat} {rs : List AdditionalRecord} {p : Nat} {tbl' : Table}, TableClean msg tbl →
    decodeRecords msg opq k tbl pos = .ok (rs, p, tbl') →
    scanEntries (scanRecord msg) k pos = .ok p ∧ TableClean msg tbl'
  | 0, tbl, pos, rs, p, tbl', htbl, h => by
    simp only [decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨rfl, htbl⟩
  | k + 1, tbl, pos, rs, p, tbl', htbl, h => by
    cases hq : decodeRecord msg opq tbl pos with
    | error err => simp [decodeRecords, hq, bind, Except.bind] at h
    | ok v =>
      obtain ⟨r, p1, t1⟩ := v
      obtain ⟨hs1, hc1⟩ := decodeRecord_clean htbl hq
      cases hr : decodeRecords msg opq k t1 p1 with
      | error err => simp [decodeRecords, hq, hr, bind, Except.bind] at h
      | ok w =>
        obtain ⟨rs', p2, t2⟩ := w
        obtain ⟨hs2, hc2⟩ := decodeRecords_clean k hc1 hr
        simp only [decodeRecords, hq, hr, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        exact ⟨by simp [scanEntries, bind, Except.bind, hs1, hs2], hc2⟩

private theorem scanEntries_add (step : Nat → Except Bool Nat) (b : Nat) :
    ∀ (a pos : Nat), scanEntries step (a + b) pos =
      (scanEntries step a pos >>= scanEntries step b)
  | 0, pos => by simp [scanEntries, bind, Except.bind]
  | a + 1, pos => by
    rw [Nat.add_right_comm, scanEntries, scanEntries]
    cases step pos with
    | error err => rfl
    | ok q => exact scanEntries_add step b a q

/-- A message that decodes in either profile places no binary label. -/
theorem placesBinaryLabel_eq_false_of_decodeWith {opq : Bool} {msg : Bytes} {m : Message}
    (h : decodeWith opq msg = .ok m) : placesBinaryLabel msg = false := by
  have h0 : TableClean msg [] := fun _ _ hm => by cases hm
  unfold decodeWith at h
  by_cases hl : msg.length < 12
  · simp [hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [hl, ↓reduceIte, bind, Except.bind] at h
  split at h
  · cases h
  rename_i v1 hq
  obtain ⟨qs, p1, t1⟩ := v1
  obtain ⟨hs1, hc1⟩ := decodeQuestions_clean _ h0 hq
  split at h
  · cases h
  rename_i v2 ha
  obtain ⟨an, p2, t2⟩ := v2
  obtain ⟨hs2, hc2⟩ := decodeRecords_clean _ hc1 ha
  split at h
  · cases h
  split at h
  · cases h
  rename_i v3 hn
  obtain ⟨ns, p3, t3⟩ := v3
  obtain ⟨hs3, hc3⟩ := decodeRecords_clean _ hc2 hn
  split at h
  · cases h
  split at h
  · cases h
  rename_i v4 hr
  obtain ⟨ar, p4, t4⟩ := v4
  obtain ⟨hs4, _⟩ := decodeRecords_clean _ hc3 hr
  unfold placesBinaryLabel
  simp only [hl, ↓reduceIte, bind, Except.bind, hs1, scanEntries_add, hs2,
    hs3, hs4]

/-- RFC 6891 section 5 and 6.2.6 together: no valid message places a binary
label, so a forwarder may pass every valid message, as `MiddleboxUdpLimit`
requires, and still meet `ForwarderNoBinaryLabels`. -/
theorem placesBinaryLabel_eq_false_of_valid {msg : Bytes} (h : Valid msg) :
    placesBinaryLabel msg = false := by
  obtain ⟨m, hm⟩ := h
  exact placesBinaryLabel_eq_false_of_decodeWith hm

section
set_option maxRecDepth 8192

def sampleHeader : Header := ⟨0, false, 0, false, false, false, false, 0, 0⟩
/-! RFC 9471 sections 3.1 and 3.2: one referral for `w.t` with the same
delegation of `t` in each case: `t NS n.t` (in-domain) and `t NS s`
(outside `t`, the sibling case). -/

def glueQuery : Message := ⟨sampleHeader, [⟨[[119], [116]], 1, 1⟩], [], [], []⟩
def inDomainNs : RR := ⟨[[116]], 2, 1, 60, .ns [[110], [116]]⟩
def siblingNs : RR := ⟨[[116]], 2, 1, 60, .ns [[115]]⟩
def glueReferral (glue : List RR) (tc : Bool) : Message :=
  ⟨{ sampleHeader with qr := true, tc := tc }, glueQuery.question, [],
    [inDomainNs, siblingNs], glue.map .rr⟩

private theorem findSome_none {α β : Type} (l : List α) :
    l.findSome? (fun _ => (none : Option β)) = none :=
  List.findSome?_eq_none_iff.mpr fun _ _ => rfl

theorem glue_ns_required (glue : List RR) (tc : Bool) :
    AuthorityRequired glueQuery (glueReferral glue tc) inDomainNs := by
  simp +decide [AuthorityRequired, TerminalAnswer, QuestionSelectsType, glueQuery,
    glueReferral, inDomainNs, siblingNs, RRType.any, RRType.mailb, RRType.maila,
    RRType.mb, RRType.mg, RRType.mr, RRType.md, RRType.mf, Message.rcode, Message.opt?,
    List.findSome?_map, Function.comp_def, findSome_none]

end
section RfcExamples
set_option maxRecDepth 8192
end RfcExamples
/-- A single-frame read is the first step of the protocol deframer
(RFC 1035 section 4.2.2, RFC 7766 section 8). -/
theorem readFrame_deframe (s : Bytes) :
    deframe s = match readFrame s with
      | none => ([], s)
      | some (b, rest) => (b :: (deframe rest).1, (deframe rest).2) := by
  rw [deframe, readFrame]
  split <;> rfl

/-- `beBytes 2` is read back by `be16` (RFC 1035 2.3.2), whatever follows. -/
theorem be16_beBytes_two {n : Nat} (h : n < 2 ^ 16) (rest : Bytes) :
    be16 (beBytes 2 n ++ rest) 0 = n := by
  simp only [be16, slice, beBytes, beNat, List.drop_zero, List.nil_append,
    List.cons_append, List.take_succ_cons, List.take_zero, List.foldl_cons,
    List.foldl_nil, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

/-- A framed message is read back whole by `deframe`, and the rest of the
stream is split as before (RFC 1035 4.2.2, RFC 7766 6.2.1.1 and 8). -/
theorem deframe_tcpFrame {b : Bytes} (h : b.length < 2 ^ 16) (rest : Bytes) :
    deframe (tcpFrame b ++ rest) = (b :: (deframe rest).1, (deframe rest).2) := by
  have hlen : (beBytes 2 b.length).length = 2 := by simp [beBytes]
  have hbe : be16 (tcpFrame b ++ rest) 0 = b.length := by
    simpa [tcpFrame, List.append_assoc] using be16_beBytes_two h (b ++ rest)
  rw [deframe]
  have hcond : 2 ≤ (tcpFrame b ++ rest).length ∧
      2 + be16 (tcpFrame b ++ rest) 0 ≤ (tcpFrame b ++ rest).length := by
    rw [hbe]; simp [tcpFrame, hlen]
  simp only [hcond, and_self, ↓reduceDIte]
  rw [hbe]
  have hdrop : (tcpFrame b ++ rest).drop (2 + b.length) = rest := by
    simp [tcpFrame, List.append_assoc, List.drop_append, hlen]
  have hslice : slice (tcpFrame b ++ rest) 2 b.length = b := by
    simp [slice, tcpFrame, List.append_assoc, hlen]
  rw [hdrop, hslice]

/-- A stream of framed messages deframes to exactly those messages. -/
theorem deframe_frames : ∀ (bs : List Bytes), (∀ b ∈ bs, b.length < 2 ^ 16) →
    deframe (bs.flatMap tcpFrame) = (bs, [])
  | [], _ => by rw [deframe]; simp
  | b :: bs, h => by
    have hb := h b (by simp)
    have rest := deframe_frames bs (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons]
    rw [deframe_tcpFrame hb, rest]

/-- An encoding is a message the receiver decodes (RFC 1035 4, RFC 6891 5:
an encoded message must decode). -/
theorem encodes_valid {m : Message} {b : Bytes} (h : Encodes m b) : Valid b := by
  obtain ⟨⟨actual, dec, _⟩, _, _⟩ := h
  exact ⟨actual, dec⟩

/-- A UDP response written under `Truncation` at a limit no larger than the
query's fits the query's UDP limit (RFC 1035 4.2.1, RFC 6891 6.2.3-6.2.5). -/
theorem truncation_udpFits {limit : Nat} {q full sent : Message} {fb : Option Bytes} {rb : Bytes}
    (h : Truncation limit q full fb sent rb) (hl : limit ≤ udpResponseLimit q) :
    UdpResponseFits q rb := by
  obtain ⟨_, _, _, _, _, fits, _⟩ := h
  exact Nat.le_trans fits hl

/-- A TCP response written under `Truncation` at the TCP limit and framed
is a `TcpTruncation` (RFC 1035 4.2.2, RFC 7766 8). -/
theorem truncation_tcp {q full sent : Message} {fb : Option Bytes} {rb : Bytes}
    (h : Truncation tcpMessageLimit q full fb sent rb) :
    TcpTruncation q full fb sent (tcpFrame rb) :=
  ⟨rb, h, rfl⟩

end Dns

end
