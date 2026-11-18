import DnsEngineRust.NameMatch
import DnsSpecTrace

/-! # What the engine needs of a received message (step 4)

The `InputFits` clause for `message` (owner decision 1), on the spike's
message type (`src/message.rs`). `MessageFits inst m dm size`: the handle
hands over its octets, `size` of them, at most 65,535 (RFC 1035 section
4.2.2); they decode with the receiver profile to `dm`, the message the spec
input carries; the question section runs from offset 12 to
`question_end`; the section counts are the decoded ones; and the first rows of the record table are the decoded
records' rows, in order (`RowsAt`): where each owner name starts, where its
RDATA starts and ends, and its TYPE, CLASS and TTL as the octets hold them.
Every position is pinned by the octets (`DnsNameReads`), so the clause
admits exactly one row table for a message.

The clause excludes no message the spec admits, for the engine's table
size: a message under `MessageBelow` carries at most `maxRecords` = 5,956
records (`records_le_of_below`: 12 header octets, then at least 11 per
record, in at most 65,535), the Rust `message::RECORDS` is that number
(`records_room`), and for every such message and every table of at least
that size the codec adapter can build a Rust message that fits, holding
the octets themselves (`messageFits_of_below`,
`messageFits_of_below_records`). Every fitting message is under
`MessageBelow` (`messageFits_below`).

The reads the reply side makes of a fitting message are the decoded
message's (`answer_row`, `authority_row`, `additional_row`): a row's TYPE,
CLASS and TTL are the record's, its owner name compares as the record's
name through `name_is`, and its RDATA bounds are where the names in the
RDATA read (`RDataReads`), so a CNAME target compares through `name_is` at
the row's `data_start`. An additional row has TYPE 41 exactly when it is
the OPT pseudo-record (RFC 6891 section 6.1.1), and then the high octet of
its TTL is the extended RCODE (6.1.3). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.NameReads

namespace DnsEngineRust

/-! ## Bounds of the octets' numbers -/

theorem beNat_foldl_lt (bs : Dns.Bytes) :
    ∀ acc, bs.foldl (fun a b => a * 256 + b.toNat) acc < (acc + 1) * 256 ^ bs.length := by
  induction bs with
  | nil => intro acc; simp
  | cons b rest ih =>
    intro acc
    have hb := UInt8.toNat_lt b
    have h := ih (acc * 256 + b.toNat)
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have : (acc * 256 + b.toNat + 1) * 256 ^ rest.length ≤ (acc + 1) * (256 ^ rest.length * 256) := by
      rw [show (acc + 1) * (256 ^ rest.length * 256) = ((acc + 1) * 256) * 256 ^ rest.length by
        rw [Nat.mul_comm (256 ^ rest.length) 256, Nat.mul_assoc]]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem beNat_lt (bs : Dns.Bytes) : Dns.beNat bs < 256 ^ bs.length := by
  have := beNat_foldl_lt bs 0
  simpa [Dns.beNat] using this

theorem slice_length_le (msg : Dns.Bytes) (i n : Nat) : (Dns.slice msg i n).length ≤ n := by
  simp only [Dns.slice, List.length_take]
  omega

theorem be16_lt (msg : Dns.Bytes) (i : Nat) : Dns.be16 msg i < 2 ^ 16 := by
  have h := beNat_lt (Dns.slice msg i 2)
  have hl := slice_length_le msg i 2
  have : 256 ^ (Dns.slice msg i 2).length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by decide) hl
  unfold Dns.be16
  omega

theorem be32_lt (msg : Dns.Bytes) (i : Nat) : Dns.be32 msg i < 2 ^ 32 := by
  have h := beNat_lt (Dns.slice msg i 4)
  have hl := slice_length_le msg i 4
  have : 256 ^ (Dns.slice msg i 4).length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) hl
  unfold Dns.be32
  omega

theorem bits_val_of_lt {k x : Nat} (h : x < 2 ^ k) : (Dns.bits k x).val = x := by
  simp only [Dns.bits, Nat.mod_eq_of_lt h]

/-! ## Positions of the decoded rows -/

/-- A record takes at least 11 octets: at least one for its owner name
field, then ten for TYPE, CLASS, TTL and RDLENGTH (RFC 1035 section
4.1.3). -/
theorem recordAt_bounds {msg : Dns.Bytes} {p s e : Nat} {r : Dns.AdditionalRecord}
    (h : RecordAt msg p s e r) : p + 11 ≤ s ∧ 10 ≤ s ∧ s ≤ e ∧ e ≤ msg.length := by
  cases r with
  | rr r =>
    obtain ⟨f, ⟨-, hend⟩, rfl, rfl, hle, -⟩ := h
    have := hend.bounds
    omega
  | opt o =>
    obtain ⟨-, f, hend, rfl, rfl, hle, -⟩ := h
    have := hend.bounds
    omega

theorem rowsAt_bounds {msg : Dns.Bytes} : ∀ {p e : Nat} {rows : List Row}
    {rs : List Dns.AdditionalRecord}, RowsAt msg p rows rs e →
    rows.length = rs.length ∧ p + 11 * rows.length ≤ e ∧
      ∀ row ∈ rows, row.1 + 11 ≤ row.2.1 ∧ 10 ≤ row.2.1 ∧ row.2.1 ≤ row.2.2 ∧
        row.2.2 ≤ msg.length
  | _, _, [], [], h => ⟨rfl, by simp only [RowsAt] at h; simp [h], by simp⟩
  | _, _, [], _ :: _, h => h.elim
  | _, _, _ :: _, [], h => h.elim
  | _, _, row :: rows, r :: rs, h => by
    obtain ⟨rfl, hat, hrest⟩ := h
    obtain ⟨hlen, hpe, hall⟩ := rowsAt_bounds hrest
    have hb := recordAt_bounds hat
    refine ⟨by simp [hlen], by simp only [List.length_cons]; omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact hall x hx

theorem questionsAt_le {msg : Dns.Bytes} : ∀ {p e : Nat} {qs : List Dns.Question},
    QuestionsAt msg p qs e → p ≤ e
  | _, _, [], h => by simp only [QuestionsAt] at h; omega
  | _, _, _ :: _, h => by
    obtain ⟨f, ⟨-, hend⟩, -, -, -, hrest⟩ := h
    have := hend.bounds
    have := questionsAt_le hrest
    omega

/-- The number of records a decoded message of at most 65,535 octets
(RFC 1035 section 4.2.2) can carry: after the 12-octet header (4.1.1),
each record takes at least 11 octets, so there are at most
(65,535 - 12) / 11 = 5,956. -/
def maxRecords : Nat := 5956

/-- Every message the spec admits has at most `maxRecords` records in its
three sections. -/
theorem records_le_of_below {dm : Dns.Message} {size : Nat}
    (h : DnsEngine.Interface.MessageBelow dm size) :
    dm.answer.length + dm.authority.length + dm.additional.length ≤ maxRecords := by
  obtain ⟨b, hlen, hmax, hd⟩ := h
  obtain ⟨p1, p2, p3, hqs, ⟨an, han⟩, ⟨ns, hns⟩, ⟨ar, har⟩⟩ := decodeWith_reads hd
  have hq := questionsAt_le hqs
  obtain ⟨hanl, hanp, -⟩ := rowsAt_bounds han
  obtain ⟨hnsl, hnsp, -⟩ := rowsAt_bounds hns
  obtain ⟨harl, harp, -⟩ := rowsAt_bounds har
  simp only [List.length_map] at hanl hnsl
  simp only [maxRecords]
  omega

/-- The Rust table size `message::RECORDS` is `maxRecords`: a table of
that size has room for every admitted message. -/
theorem records_room : message.RECORDS.val = maxRecords := by
  simp [message.RECORDS, maxRecords]

/-! ## The clause -/

/-- Rust row `r` is the decoded row `row`: where the owner name starts,
where the RDATA starts and ends, and TYPE, CLASS and TTL as the octets hold
them in the ten octets before the RDATA (RFC 1035 section 4.1.3). -/
def RecordFits (msg : Dns.Bytes) (r : message.Record) (row : Row) : Prop :=
  r.name_at.val = row.1 ∧ r.data_start.val = row.2.1 ∧ r.data_end.val = row.2.2 ∧
    r.kind.val = Dns.be16 msg (row.2.1 - 10) ∧ r.class.val = Dns.be16 msg (row.2.1 - 8) ∧
    r.ttl.val = Dns.be32 msg (row.2.1 - 6)

/-- The first rows of the Rust table are the decoded rows, in order. The
table has room for all of them. -/
def RowsFit (msg : Dns.Bytes) : List message.Record → List Row → Prop
  | _, [] => True
  | r :: rs, row :: rows => RecordFits msg r row ∧ RowsFit msg rs rows
  | [], _ :: _ => False

/-- A received message as the engine holds it is the decoded message `dm`
of `size` octets (see the module comment). -/
def MessageFits {B : Type} {R : Usize} (inst : message.Octets B) (m : message.Message B R)
    (dm : Dns.Message) (size : Nat) : Prop :=
  ∃ bytes : Slice U8, inst.octets m.octets = ok bytes ∧ bytes.length = size ∧ size ≤ 65535 ∧
    Dns.decodeWith DnsEngine.Interface.receiverProfile (octetsView bytes) = .ok dm ∧
    m.question_at.val = 12 ∧ m.answers.val = dm.answer.length ∧
    m.authorities.val = dm.authority.length ∧ m.additionals.val = dm.additional.length ∧
    ∃ (p1 p2 p3 : Nat) (an ns ar : List Row),
      QuestionsAt (octetsView bytes) 12 dm.question p1 ∧ m.question_end.val = p1 ∧
      RowsAt (octetsView bytes) p1 an (dm.answer.map .rr) p2 ∧
      RowsAt (octetsView bytes) p2 ns (dm.authority.map .rr) p3 ∧
      RowsAt (octetsView bytes) p3 ar dm.additional bytes.length ∧
      RowsFit (octetsView bytes) m.records.val (an ++ ns ++ ar)

theorem octetsView_length' (s : Slice U8) : (octetsView s).length = s.length := by
  simp [octetsView]

/-- A fitting message is one the spec admits. -/
theorem messageFits_below {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat}
    (h : MessageFits inst m dm size) : DnsEngine.Interface.MessageBelow dm size := by
  obtain ⟨bytes, -, hlen, hmax, hd, -⟩ := h
  exact ⟨octetsView bytes, by rw [octetsView_length', hlen], hmax, hd⟩

/-! ## Every admitted message fits -/

/-- The handle the codec adapter can always use: the octets themselves. -/
def sliceOctets : message.Octets (Slice U8) := ⟨fun s => ok s⟩

def natU32 (x : Nat) : U32 := U32.ofNatCore (x % 2^32) (Nat.mod_lt _ (by decide))

theorem natU32_val (x : Nat) : (natU32 x).val = x % 2^32 := U32.ofNatCore_val_eq _

theorem natU16_val_of_lt {x : Nat} (h : x < 2^16) : (natU16 x).val = x := by
  rw [natU16_val, Nat.mod_eq_of_lt h]

theorem natU32_val_of_lt {x : Nat} (h : x < 2^32) : (natU32 x).val = x := by
  rw [natU32_val, Nat.mod_eq_of_lt h]

/-- The octets as a slice. -/
def sliceOf (b : Dns.Bytes) (h : b.length ≤ 65535) : Slice U8 :=
  Slice.from (b.map toU8) (by
    have : (65535 : Nat) ≤ Usize.max := by scalar_tac
    simp only [List.length_map]
    omega)

theorem octetsView_sliceOf (b : Dns.Bytes) (h : b.length ≤ 65535) :
    octetsView (sliceOf b h) = b := by
  simp only [octetsView, sliceOf, Slice.from_val, List.map_map]
  conv => rhs; rw [← List.map_id b]
  apply List.map_congr_left
  intro x _
  have := octet_toU8 x
  simp only [octet] at this
  simp only [Function.comp, id]
  apply UInt8.toNat_inj.mp
  have h2 := congrArg UInt8.toNat this
  simp only [UInt8.toNat_ofNatLT] at h2
  simp only [h2]
  exact Nat.mod_eq_of_lt x.toNat_lt

/-- The Rust row of a decoded row. -/
def rowRecord (msg : Dns.Bytes) (row : Row) : message.Record :=
  { name_at := natU16 row.1
    kind := natU16 (Dns.be16 msg (row.2.1 - 10))
    «class» := natU16 (Dns.be16 msg (row.2.1 - 8))
    ttl := natU32 (Dns.be32 msg (row.2.1 - 6))
    data_start := natU16 row.2.1
    data_end := natU16 row.2.2 }

theorem rowsFit_rowRecord (msg : Dns.Bytes) (hmsg : msg.length ≤ 65535) :
    ∀ (rows : List Row) (pad : List message.Record),
      (∀ row ∈ rows, row.2.1 ≤ row.2.2 ∧ row.2.2 ≤ msg.length ∧ row.1 ≤ row.2.1) →
      RowsFit msg (rows.map (rowRecord msg) ++ pad) rows
  | [], pad, _ => by cases pad <;> simp [RowsFit]
  | row :: rows, pad, h => by
    have hr := h row List.mem_cons_self
    refine ⟨?_, rowsFit_rowRecord msg hmsg rows pad fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    refine ⟨natU16_val_of_lt (by omega), natU16_val_of_lt (by omega),
      natU16_val_of_lt (by omega), natU16_val_of_lt (be16_lt _ _),
      natU16_val_of_lt (be16_lt _ _), natU32_val_of_lt (be32_lt _ _)⟩

/-- Every message the spec admits fits a Rust message holding its octets,
in any table with a row for each of its records. -/
theorem messageFits_of_count {dm : Dns.Message} {size : Nat} (R : Usize)
    (h : DnsEngine.Interface.MessageBelow dm size)
    (hR : dm.answer.length + dm.authority.length + dm.additional.length ≤ R.val) :
    ∃ m : message.Message (Slice U8) R, MessageFits sliceOctets m dm size := by
  obtain ⟨b, hlen, hmax, hd⟩ := h
  obtain ⟨p1, p2, p3, hqs, ⟨an, han⟩, ⟨ns, hns⟩, ⟨ar, har⟩⟩ := decodeWith_reads hd
  obtain ⟨hanl, hanp, hanb⟩ := rowsAt_bounds han
  obtain ⟨hnsl, hnsp, hnsb⟩ := rowsAt_bounds hns
  obtain ⟨harl, harp, harb⟩ := rowsAt_bounds har
  simp only [List.length_map] at hanl hnsl
  have hb : b.length ≤ 65535 := by omega
  have hrows : (an ++ ns ++ ar).length ≤ R.val := by
    simp only [List.length_append]
    omega
  let recs := (an ++ ns ++ ar).map (rowRecord b) ++
    List.replicate (R.val - (an ++ ns ++ ar).length) message.Record.ZERO
  have hrecs : recs.length = R.val := by
    simp only [recs, List.length_append, List.length_map, List.length_replicate]
    omega
  refine ⟨{ octets := sliceOf b hb
            question_at := natU16 12
            question_end := natU16 p1
            records := Array.from recs hrecs
            answers := natU16 dm.answer.length
            authorities := natU16 dm.authority.length
            additionals := natU16 dm.additional.length }, sliceOf b hb, rfl, ?_, hmax, ?_, ?_,
    ?_, ?_, ?_, p1, p2, p3, an, ns, ar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try first
    | (simp only [Slice.length, sliceOf, Slice.from_val, List.length_map]; omega)
    | (rw [octetsView_sliceOf]; assumption)
  · exact natU16_val_of_lt (by decide)
  · exact natU16_val_of_lt (by omega)
  · exact natU16_val_of_lt (by omega)
  · exact natU16_val_of_lt (by omega)
  · exact natU16_val_of_lt (by omega)
  · rw [octetsView_sliceOf]
    have hl : (sliceOf b hb).length = b.length := by
      simp only [Slice.length, sliceOf, Slice.from_val, List.length_map]
    rw [hl]
    exact har
  · rw [octetsView_sliceOf]
    simp only [Array.from_val, recs]
    apply rowsFit_rowRecord b hb
    intro row hrow
    simp only [List.mem_append] at hrow
    rcases hrow with (hrow | hrow) | hrow
    · have := hanb row hrow; omega
    · have := hnsb row hrow; omega
    · have := harb row hrow; omega

/-- Every message the spec admits fits a Rust message holding its octets,
in any table of at least `maxRecords` rows (`records_le_of_below`), the
engine's `message::RECORDS` among them (`messageFits_of_below_records`). -/
theorem messageFits_of_below {dm : Dns.Message} {size : Nat} (R : Usize)
    (h : DnsEngine.Interface.MessageBelow dm size) (hR : maxRecords ≤ R.val) :
    ∃ m : message.Message (Slice U8) R, MessageFits sliceOctets m dm size :=
  messageFits_of_count R h (Nat.le_trans (records_le_of_below h) hR)

/-- The engine's table size: every admitted message fits. -/
theorem messageFits_of_below_records {dm : Dns.Message} {size : Nat}
    (h : DnsEngine.Interface.MessageBelow dm size) :
    ∃ m : message.Message (Slice U8) message.RECORDS, MessageFits sliceOctets m dm size :=
  messageFits_of_below message.RECORDS h (by rw [records_room])

/-! ## The reads, on a fitting message -/

theorem rowsFit_get {msg : Dns.Bytes} : ∀ {recs : List message.Record} {rows : List Row}
    (_ : RowsFit msg recs rows) (i : Nat) (hi : i < rows.length),
    ∃ r, recs[i]? = some r ∧ RecordFits msg r rows[i]
  | _, [], _, _, hi => absurd hi (by simp)
  | [], _ :: _, h, _, _ => h.elim
  | r :: recs, row :: rows, h, 0, _ => ⟨r, rfl, h.1⟩
  | _ :: recs, _ :: rows, h, i + 1, hi => by
    obtain ⟨r, hr, hf⟩ := rowsFit_get h.2 i (by simpa using hi)
    exact ⟨r, by simpa using hr, by simpa using hf⟩

theorem rowsAt_get {msg : Dns.Bytes} : ∀ {p e : Nat} {rows : List Row}
    {rs : List Dns.AdditionalRecord} (_ : RowsAt msg p rows rs e) (i : Nat)
    (hi : i < rows.length) (hj : i < rs.length),
    RecordAt msg rows[i].1 rows[i].2.1 rows[i].2.2 rs[i]
  | _, _, [], _, _, _, hi, _ => absurd hi (by simp)
  | _, _, _ :: _, [], _, _, _, hj => absurd hj (by simp)
  | _, _, _ :: _, _ :: _, h, 0, _, _ => h.2.1
  | _, _, _ :: _, _ :: _, h, i + 1, hi, hj =>
    rowsAt_get h.2.2 i (by simpa using hi) (by simpa using hj)

/-- What the engine reads of an ordinary record's row: the owner name
compares as the record's name, TYPE, CLASS and TTL are the record's, and
the names in the RDATA read between the row's RDATA bounds. -/
def RowReads {B : Type} {R : Usize} (inst : message.Octets B) (m : message.Message B R)
    (msg : Dns.Bytes) (r : message.Record) (rr : Dns.RR) : Prop :=
  (∀ (nm : names.Name) (mine : Dns.Name), SuffixAt nm.wire.val nm.len.val 0 mine →
    message.Message.name_is inst m (natUsize r.name_at.val) nm =
      ok (decide (Dns.Name.canon rr.name = Dns.Name.canon mine))) ∧
  r.kind.val = rr.type.val ∧ r.class.val = rr.rclass.val ∧ r.ttl.val = rr.ttlRaw.val ∧
  RDataReads msg r.data_start.val r.data_end.val rr.rdata

theorem natUsize_u16 (x : U16) : (natUsize x.val).val = x.val := by
  rw [natUsize_val, Nat.mod_eq_of_lt]
  have : x.val < 2 ^ 16 := by scalar_tac
  have : 2 ^ 16 ≤ 2 ^ UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by decide) (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])
  omega

theorem rowReads_of {B : Type} {R : Usize} {inst : message.Octets B} {m : message.Message B R}
    {bytes : Slice U8} (hb : inst.octets m.octets = ok bytes) (hlen : bytes.length ≤ 65535)
    {r : message.Record} {row : Row} {rr : Dns.RR} (hf : RecordFits (octetsView bytes) r row)
    (hat : RecordAt (octetsView bytes) row.1 row.2.1 row.2.2 (.rr rr)) :
    RowReads inst m (octetsView bytes) r rr := by
  obtain ⟨hname, hstart, hend, hkind, hclass, httl⟩ := hf
  obtain ⟨f, hn, hs, -, -, -, hty, hcl, httl', hrd⟩ := hat
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro nm mine hsuf
    have hn' : NameAt (octetsView bytes) (natUsize r.name_at.val).val rr.name f := by
      rw [natUsize_u16, hname]
      exact hn
    exact name_is_at inst m hb (by omega) _ hn' nm hsuf
  · rw [hkind, hty, bits_val_of_lt (be16_lt _ _), hs]
    simp
  · rw [hclass, hcl, bits_val_of_lt (be16_lt _ _), hs]
    simp
  · rw [httl, httl', bits_val_of_lt (be32_lt _ _), hs]
    simp
  · rw [hstart, hend]
    exact hrd

/-- A CNAME row's target (RFC 1035 section 3.3.1) compares through
`name_is` at the row's RDATA start, as `classify`'s `chase` needs. -/
theorem name_is_cname {B : Type} {R : Usize} {inst : message.Octets B} {m : message.Message B R}
    {bytes : Slice U8} (hb : inst.octets m.octets = ok bytes) (hlen : bytes.length ≤ 65535)
    {r : message.Record} {rr : Dns.RR} (h : RowReads inst m (octetsView bytes) r rr)
    {n : Dns.Name} (hc : rr.rdata = .cname n) (nm : names.Name) {mine : Dns.Name}
    (hs : SuffixAt nm.wire.val nm.len.val 0 mine) :
    message.Message.name_is inst m (natUsize r.data_start.val) nm =
      ok (decide (Dns.Name.canon n = Dns.Name.canon mine)) := by
  obtain ⟨-, -, -, -, hrd⟩ := h
  rw [hc] at hrd
  have hn : NameAt (octetsView bytes) (natUsize r.data_start.val).val n r.data_end.val := by
    rw [natUsize_u16]
    exact hrd
  exact name_is_at inst m hb (by omega) _ hn nm hs

theorem fits_parts {B : Type} {R : Usize} {inst : message.Octets B} {m : message.Message B R}
    {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    ∃ bytes : Slice U8, inst.octets m.octets = ok bytes ∧ bytes.length ≤ 65535 ∧
      ∃ (p1 p2 p3 : Nat) (an ns ar : List Row),
        RowsAt (octetsView bytes) p1 an (dm.answer.map .rr) p2 ∧
        RowsAt (octetsView bytes) p2 ns (dm.authority.map .rr) p3 ∧
        RowsAt (octetsView bytes) p3 ar dm.additional bytes.length ∧
        RowsFit (octetsView bytes) m.records.val (an ++ ns ++ ar) := by
  obtain ⟨bytes, hb, hlen, hmax, -, -, -, -, -, p1, p2, p3, an, ns, ar, -, -, han, hns, har, hfit⟩ := h
  exact ⟨bytes, hb, by omega, p1, p2, p3, an, ns, ar, han, hns, har, hfit⟩

/-- Answer `i` of a fitting message is Rust row `i`. -/
theorem answer_row {B : Type} {R : Usize} {inst : message.Octets B} {m : message.Message B R}
    {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) (i : Nat)
    (hi : i < dm.answer.length) :
    ∃ bytes r, inst.octets m.octets = ok bytes ∧ m.records.val[i]? = some r ∧
      RowReads inst m (octetsView bytes) r dm.answer[i] := by
  obtain ⟨bytes, hb, hlen, p1, p2, p3, an, ns, ar, han, -, -, hfit⟩ := fits_parts h
  obtain ⟨hanl, -, -⟩ := rowsAt_bounds han
  simp only [List.length_map] at hanl
  have hia : i < an.length := by omega
  obtain ⟨r, hr, hf⟩ := rowsFit_get hfit i (by simp only [List.length_append]; omega)
  have hat := rowsAt_get han i hia (by simpa using hi)
  simp only [List.getElem_map] at hat
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_left hia] at hf
  exact ⟨bytes, r, hb, hr, rowReads_of hb hlen hf hat⟩

/-- Authority record `i` of a fitting message is Rust row `answers + i`. -/
theorem authority_row {B : Type} {R : Usize} {inst : message.Octets B} {m : message.Message B R}
    {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) (i : Nat)
    (hi : i < dm.authority.length) :
    ∃ bytes r, inst.octets m.octets = ok bytes ∧
      m.records.val[dm.answer.length + i]? = some r ∧
      RowReads inst m (octetsView bytes) r dm.authority[i] := by
  obtain ⟨bytes, hb, hlen, p1, p2, p3, an, ns, ar, han, hns, -, hfit⟩ := fits_parts h
  obtain ⟨hanl, -, -⟩ := rowsAt_bounds han
  obtain ⟨hnsl, -, -⟩ := rowsAt_bounds hns
  simp only [List.length_map] at hanl hnsl
  have hin : i < ns.length := by omega
  obtain ⟨r, hr, hf⟩ := rowsFit_get hfit (dm.answer.length + i)
    (by simp only [List.length_append]; omega)
  have hat := rowsAt_get hns i hin (by simpa using hi)
  simp only [List.getElem_map] at hat
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)] at hf
  simp only [hanl, Nat.add_sub_cancel_left] at hf
  exact ⟨bytes, r, hb, hr, rowReads_of hb hlen hf hat⟩

/-- Additional record `i` of a fitting message is Rust row
`answers + authorities + i`: its TYPE is 41 exactly when it is OPT
(RFC 6891 section 6.1.1), OPT's extended RCODE is the high octet of the
row's TTL (6.1.3), and an ordinary one reads as `RowReads`. -/
theorem additional_row {B : Type} {R : Usize} {inst : message.Octets B} {m : message.Message B R}
    {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) (i : Nat)
    (hi : i < dm.additional.length) :
    ∃ bytes r, inst.octets m.octets = ok bytes ∧
      m.records.val[dm.answer.length + dm.authority.length + i]? = some r ∧
      (r.kind.val = Dns.RRType.opt ↔ ∃ o, dm.additional[i] = .opt o) ∧
      (∀ o, dm.additional[i] = .opt o → o.extendedRcode.val = r.ttl.val / 2 ^ 24) ∧
      ∀ rr, dm.additional[i] = .rr rr → RowReads inst m (octetsView bytes) r rr := by
  obtain ⟨bytes, hb, hlen, p1, p2, p3, an, ns, ar, han, hns, har, hfit⟩ := fits_parts h
  obtain ⟨hanl, -, -⟩ := rowsAt_bounds han
  obtain ⟨hnsl, -, -⟩ := rowsAt_bounds hns
  obtain ⟨harl, -, -⟩ := rowsAt_bounds har
  simp only [List.length_map] at hanl hnsl
  have hia : i < ar.length := by omega
  obtain ⟨r, hr, hf⟩ := rowsFit_get hfit (dm.answer.length + dm.authority.length + i)
    (by simp only [List.length_append]; omega)
  have hat := rowsAt_get har i hia hi
  rw [List.getElem_append_right (by simp only [List.length_append]; omega)] at hf
  simp only [List.length_append, hanl, hnsl, Nat.add_sub_cancel_left] at hf
  refine ⟨bytes, r, hb, hr, ?_, ?_, ?_⟩
  · obtain ⟨-, hstart, -, hkind, -⟩ := hf
    rw [hkind]
    generalize hx : dm.additional[i] = x at hat
    cases x with
    | rr rr =>
      obtain ⟨f, -, hs, -, -, hne, -⟩ := hat
      rw [hs, Nat.add_sub_cancel]
      exact ⟨fun h => absurd h hne, fun ⟨_, ho⟩ => absurd ho (by simp)⟩
    | opt o =>
      obtain ⟨-, f, -, hs, -, -, hopt, -⟩ := hat
      rw [hs, Nat.add_sub_cancel]
      exact ⟨fun _ => ⟨o, rfl⟩, fun _ => hopt⟩
  · intro o ho
    rw [ho] at hat
    obtain ⟨-, f, -, hs, -, -, -, -, hext⟩ := hat
    obtain ⟨-, -, -, -, -, httl⟩ := hf
    rw [hext, httl, hs, show f + 10 - 6 = f + 4 by omega]
    have := be32_lt (octetsView bytes) (f + 4)
    exact bits_val_of_lt (by omega)
  · intro rr hrr
    rw [hrr] at hat
    exact rowReads_of hb hlen hf hat

/-! ## The reply of the spec trace fits -/

open DnsEngine.Satisfiable in
/-- The server's reply of the spec trace (`DnsSpecTrace.reach_answer`)
fits a Rust message with the engine's table size. -/
theorem replyMsg_fits :
    ∃ m : message.Message (Slice U8) message.RECORDS,
      MessageFits sliceOctets m replyMsg replyBytes.length :=
  messageFits_of_below_records ⟨replyBytes, rfl, by decide, replyBytes_decode⟩

end DnsEngineRust

#print axioms DnsEngineRust.messageFits_below
#print axioms DnsEngineRust.messageFits_of_count
#print axioms DnsEngineRust.messageFits_of_below
#print axioms DnsEngineRust.records_le_of_below
#print axioms DnsEngineRust.records_room
#print axioms DnsEngineRust.messageFits_of_below_records
#print axioms DnsEngineRust.answer_row
#print axioms DnsEngineRust.authority_row
#print axioms DnsEngineRust.additional_row
#print axioms DnsEngineRust.replyMsg_fits
#print axioms DnsEngineRust.name_is_cname
