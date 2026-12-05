import DnsEncWalkOctets
import DnsEncWalkOpaque
import DnsEncWalkChars
import DnsEncWalkNames
import DnsEncWalkRest
import DnsEncWalkTails
import DnsEncWalkNaptrA6
import DnsEncWalkOpt
import DnsEncName
import DnsEncEmitDefs
import DnsEncFlat

/-! # The encoder's pass over RDATA written in full

Every RDATA format takes a `WalkPath` (`walkPath_all`, from the per-format
lemmas); along such a path `rdata_check` and `rdata_walk` both return the
same walk, whose size is the RDATA's length and whose name fields are the
RDATA's name fields in a row (`rdata_check_path`, `rdata_walk_path`). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

theorem walkPath_all (kind cls : U16) (bytes : Slice U8) (s e : Nat) {rd : Dns.RData}
    {t : Dns.Table}
    (hd : Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat kind.val cls.val) s e = .ok (rd, t))
    (hflat : Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd)
    (hse : s ≤ e) (he : e ≤ bytes.length) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hk : kind.val ≠ 41) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  cases h : Dns.rdataFormat kind.val cls.val
  all_goals first
    | (refine walkPath_opaque kind cls bytes s e ?_ hd hflat hse he hmax hk; rw [h]; all_goals decide)
    | (refine walkPath_chars kind cls bytes s e ?_ hd hflat hse he hmax hk; rw [h]; all_goals decide)
    | (refine walkPath_names kind cls bytes s e ?_ hd hflat hse he hmax hk; rw [h]; all_goals decide)
    | (refine walkPath_rest kind cls bytes s e ?_ hd hflat hse he hmax hk; rw [h]; all_goals decide)
    | (refine walkPath_tails kind cls bytes s e ?_ hd hflat hse he hmax hk; rw [h]; all_goals decide)
    | (refine walkPath_naptra6 kind cls bytes s e ?_ hd hflat hse he hmax hk; rw [h]; all_goals decide)

/-- What the pass returns along a path: size the RDATA's length, the name
fields from `names` in a row, none past `e`. -/
def WalkOut (bytes : Slice U8) (s e : Nat) (w : dns_message.Walk) : Prop :=
  w.size.val = e - s ∧ s ≤ w.names.val ∧ w.count.val ≤ 2 ∧
  (∃ q, DnsEncEmit.NamesSeq bytes e w.count.val w.names.val q) ∧
  (w.count.val = 0 → w.names.val = e)

/-! ## Steps of the pass

Each lemma below is one step: a walk operation on a walk the pass reaches,
stated with the values the step gives. `rdata_check` and `rdata_walk` make
the same calls on the same walks (`expand` and `name_size` give the same
size and end on a name written in full), so one walk serves both. -/

theorem rd_usize_val (n : Nat) (h : n ≤ Usize.max) : (⟨BitVec.ofNat _ n⟩ : Usize).val = n :=
  DnsRData.mkUsize_val n h

theorem rd_usize_eq {x : Usize} {n : Nat} (hn : n ≤ Usize.max) (h : x.val = n) :
    x = ⟨BitVec.ofNat _ n⟩ :=
  UScalar.eq_of_val_eq (by rw [rd_usize_val n hn, h])

theorem rd_sat_usize (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (core.num.Usize.saturating_add x y).val = x.val + y.val := by
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
  exact Nat.min_eq_right h

theorem rd_walk_new (record : dns_message.Record) (bytes : Slice U8) (r0 : dns_message.DataRule)
    (hnew : dns_message.DataRule.new record.kind record.class
      ⟨BitVec.ofNat _ (record.data.end.val - record.data.start.val)⟩ record.data.start =
      ok (.Ok r0))
    (hse : record.data.start.val ≤ record.data.end.val) (he : record.data.end.val ≤ bytes.length)
    (hmax : bytes.length + 65600 ≤ Usize.max) :
    ∃ W0 : dns_message.Walk, dns_message.Walk.new record bytes = ok (.Ok W0) ∧
      W0.rule = r0 ∧ W0.at = record.data.start ∧ W0.size.val = 0 ∧ W0.count = 0#u8 ∧
      W0.names = record.data.end := by
  obtain ⟨v, hv⟩ : ∃ v, fictionet_codec.parse.Span.of record.data bytes = ok (some v) := by
    unfold fictionet_codec.parse.Span.of
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    have h : record.data.start ≤ record.data.end ∧ record.data.end ≤ Slice.length bytes := by
      constructor <;> scalar_tac
    simp only [h, and_self, ↓reduceIte]
    exact ⟨_, rfl⟩
  have hsm : record.data.end.val - record.data.start.val ≤ Usize.max := by omega
  have hlen : fictionet_codec.parse.Span.len record.data =
      ok ⟨BitVec.ofNat _ (record.data.end.val - record.data.start.val)⟩ := by
    unfold fictionet_codec.parse.Span.len
    have h : core.num.Usize.saturating_sub record.data.end record.data.start =
        ⟨BitVec.ofNat _ (record.data.end.val - record.data.start.val)⟩ :=
      rd_usize_eq hsm (usize_sat_val _ _)
    rw [h]
  refine ⟨⟨record.data.end, 0#u8, 0#usize, r0, record.data.start⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold dns_message.Walk.new
  simp only [hv, hlen, hnew, bind_ok, core.option.Option.ok_or, Library.result_branch_ok]

theorem rd_done (w : dns_message.Walk) (E : Usize) (hat : w.at.val = E.val)
    (hf : dns_message.DataRule.finish w.rule = ok (.Ok ())) :
    dns_message.Walk.done w E = ok (.Ok ()) := by
  have he : w.at = E := UScalar.eq_of_val_eq hat
  unfold dns_message.Walk.done
  simp [he, hf, Library.result_branch_ok, bind_ok]

theorem rd_take_name (w : dns_message.Walk) (sz after : Usize) (r' : dns_message.DataRule)
    (hn : dns_message.DataRule.name_taken w.rule after = ok r')
    (hs : w.size.val + sz.val ≤ Usize.max) :
    ∃ W' : dns_message.Walk, dns_message.Walk.take_name w sz after = ok W' ∧
      W'.rule = r' ∧ W'.at = after ∧ W'.size.val = w.size.val + sz.val ∧
      W'.count = core.num.U8.saturating_add w.count 1#u8 ∧
      (w.count = 0#u8 → W'.names = w.at) ∧ (w.count ≠ 0#u8 → W'.names = w.names) := by
  refine ⟨⟨(if w.count = 0#u8 then w.at else w.names),
    core.num.U8.saturating_add w.count 1#u8,
    core.num.Usize.saturating_add w.size sz, r', after⟩,
    ?_, rfl, rfl, rd_sat_usize _ _ hs, rfl, ?_, ?_⟩
  · unfold dns_message.Walk.take_name
    by_cases h : w.count = 0#u8 <;> simp [h, hn, lift, bind_ok]
  · intro h; simp [h]
  · intro h; simp [h]

theorem rd_octets (w : dns_message.Walk) (bytes : Slice U8) (e : Usize) (n : Nat)
    (r' : dns_message.DataRule)
    (hc : Clean w.rule w.at (octs bytes w.at.val n) r')
    (hle : w.at.val + n ≤ e.val) (he : e.val ≤ bytes.length)
    (hmax : bytes.length + 65600 ≤ Usize.max) (hsz : w.size.val + n ≤ Usize.max)
    (hstop : w.at.val + n = e.val ∨ dns_message.DataRule.at_name r' = ok true) :
    ∃ W' : dns_message.Walk, dns_message.Walk.octets w bytes e = ok (.Ok (), W') ∧
      W'.rule = r' ∧ W'.at.val = w.at.val + n ∧ W'.size.val = w.size.val + n ∧
      W'.names = w.names ∧ W'.count = w.count := by
  obtain ⟨at', size', h1, h2, hl⟩ := octets_clean w bytes e n r' hc hle he hmax hsz hstop
  exact ⟨_, hl, rfl, h1, h2, rfl, rfl⟩

theorem rd_name_len (bytes : Slice U8) {p q e : Nat} {n : Dns.Name} {t : Dns.Table}
    (hd : Dns.decodeName (spec bytes) [] e p = .ok (n, q, t)) (he : e ≤ bytes.length) :
    p < q ∧ q ≤ e ∧ n.wireLength = q - p := by
  have hlim : e ≤ (spec bytes).length := by
    simp only [spec, List.length_map]; exact he
  obtain ⟨h1, h2, h3, -⟩ := DnsEncFlat.decodeName_nil (spec bytes) e p hd hlim
  refine ⟨h1, h2, ?_⟩
  have hl := DnsEncName.slice_length (spec bytes) p (q - p) (by omega)
  rw [h3] at hl
  exact (Dns.Wire.length_flat n).symm.trans hl

theorem rd_name_both (bytes : Slice U8) (ch : dns_message.Chains) (s E : Usize) {p1 : Nat}
    {n : Dns.Name} {t : Dns.Table}
    (hd : Dns.decodeName (spec bytes) [] E.val s.val = .ok (n, p1, t))
    (hl : E.val ≤ bytes.length) :
    ∃ sz ev : Usize, sz.val = n.wireLength ∧ ev.val = p1 ∧
      dns_message.expand bytes ch s E = ok (.Ok (sz, ev), ch) ∧
      dns_message.name_size bytes ch s E = ok (.Ok (sz, ev)) := by
  obtain ⟨sz, ev, hsz, hev, hx⟩ := DnsEncName.expand_flat bytes ch s E hd hl
  obtain ⟨sz', ev', hsz', hev', hn⟩ := DnsEncName.name_size_flat bytes ch s E hd hl
  have e1 : sz = sz' := UScalar.eq_of_val_eq (by omega)
  have e2 : ev = ev' := UScalar.eq_of_val_eq (by omega)
  subst e1 e2
  exact ⟨sz, ev, hsz, hev, hx, hn⟩

theorem rd_names_one {bytes : Slice U8} {e p q : Nat} {r r' : dns_message.DataRule}
    (h : NamesPath bytes e 1 r p q r') :
    ∃ (n : Dns.Name) (t : Dns.Table), dns_message.DataRule.at_name r = ok true ∧
      Dns.decodeName (spec bytes) [] e p = .ok (n, q, t) ∧
      dns_message.DataRule.name_taken r ⟨BitVec.ofNat _ q⟩ = ok r' := by
  cases h with
  | cons _ _ _ _ _ p1 _ n t hat hd hu htk h' =>
    cases h' with
    | nil _ _ => exact ⟨n, t, hat, hd, htk⟩

theorem rd_names_two {bytes : Slice U8} {e p q : Nat} {r r' : dns_message.DataRule}
    (h : NamesPath bytes e 2 r p q r') :
    ∃ (n1 : Dns.Name) (t1 : Dns.Table) (p1 : Nat) (n2 : Dns.Name) (t2 : Dns.Table)
      (r1 : dns_message.DataRule),
      dns_message.DataRule.at_name r = ok true ∧
      Dns.decodeName (spec bytes) [] e p = .ok (n1, p1, t1) ∧
      dns_message.DataRule.name_taken r ⟨BitVec.ofNat _ p1⟩ = ok r1 ∧
      dns_message.DataRule.at_name r1 = ok true ∧
      Dns.decodeName (spec bytes) [] e p1 = .ok (n2, q, t2) ∧
      dns_message.DataRule.name_taken r1 ⟨BitVec.ofNat _ q⟩ = ok r' := by
  cases h with
  | cons _ _ _ _ _ p1 _ n1 t1 hat hd hu htk h' =>
    obtain ⟨n2, t2, hat2, hd2, htk2⟩ := rd_names_one h'
    exact ⟨n1, t1, p1, n2, t2, _, hat, hd, htk, hat2, hd2, htk2⟩

/-- The pass from a walk at the RDATA's start up to the first name (or the
end) and the octets after it, with no name field: the walk ends at `e`. -/
theorem rd_pass_no_name (record : dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (r0 r1 : dns_message.DataRule) (p : Nat)
    (hnew : dns_message.DataRule.new record.kind record.class
      ⟨BitVec.ofNat _ (record.data.end.val - record.data.start.val)⟩ record.data.start =
      ok (.Ok r0))
    (hse : record.data.start.val ≤ record.data.end.val) (he : record.data.end.val ≤ bytes.length)
    (hmax : bytes.length + 65600 ≤ Usize.max)
    (_hsp : record.data.start.val ≤ p)
    (hc1 : Clean r0 ⟨BitVec.ofNat _ record.data.start.val⟩
      (octs bytes record.data.start.val (p - record.data.start.val)) r1)
    (hpe : p = record.data.end.val) (hat : dns_message.DataRule.at_name r1 = ok false)
    (hfin : dns_message.DataRule.finish r1 = ok (.Ok ())) :
    ∃ w, dns_message.rdata_check record bytes ch = ok (.Ok w, ch) ∧
      dns_message.rdata_walk record bytes ch = ok (.Ok w) ∧
      WalkOut bytes record.data.start.val record.data.end.val w := by
  obtain ⟨W0, hW0, hW0r, hW0a, hW0s, hW0c, hW0n⟩ := rd_walk_new record bytes r0 hnew hse he hmax
  have hS : (⟨BitVec.ofNat _ record.data.start.val⟩ : Usize) = record.data.start :=
    (rd_usize_eq (by omega) rfl).symm
  rw [hS] at hc1
  have hW0v : W0.at.val = record.data.start.val := by rw [hW0a]
  have hc1' : Clean W0.rule W0.at (octs bytes W0.at.val (p - record.data.start.val)) r1 := by
    rw [hW0r, hW0a]; exact hc1
  obtain ⟨W1, hW1, hW1r, hW1a, hW1s, hW1n, hW1c⟩ :=
    rd_octets W0 bytes record.data.end (p - record.data.start.val) r1 hc1' (by omega) he hmax
      (by omega) (Or.inl (by omega))
  have hW1v : W1.at.val = p := by omega
  have hc2 : Clean W1.rule W1.at (octs bytes W1.at.val 0) r1 := by
    rw [octs_nil, hW1r]; exact Clean.nil _ _
  obtain ⟨W2, hW2, hW2r, hW2a, hW2s, hW2n, hW2c⟩ :=
    rd_octets W1 bytes record.data.end 0 r1 hc2 (by omega) he hmax (by omega) (Or.inl (by omega))
  have hdone : dns_message.Walk.done W2 record.data.end = ok (.Ok ()) :=
    rd_done W2 _ (by omega) (by rw [hW2r]; exact hfin)
  have hW1c0 : W1.count = 0#u8 := by rw [hW1c, hW0c]
  refine ⟨W2, ?_, ?_, ?_⟩
  · unfold dns_message.rdata_check
    simp [hW0, hW1, hW1r, hat, hW2, hdone, bind_ok, Library.result_branch_ok]
  · unfold dns_message.rdata_walk
    simp [hW0, hW1, hW1r, hat, hW2, hdone, bind_ok, Library.result_branch_ok]
  · unfold WalkOut
    have hn : W2.names = record.data.end := by rw [hW2n, hW1n, hW0n]
    have hcnt : W2.count = 0#u8 := by rw [hW2c, hW1c0]
    have hcv : W2.count.val = 0 := by rw [hcnt]; all_goals rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [hn]; omega
    · omega
    · refine ⟨W2.names.val, ?_⟩
      rw [hcv]
      exact DnsEncEmit.NamesSeq.nil _
    · intro _; rw [hn]

/-- The pass over one name field (then the octets after it). -/
theorem rd_pass_one_name (record : dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (r0 r1 r2 r3 : dns_message.DataRule) (p q : Nat) {n : Dns.Name} {t : Dns.Table}
    (hnew : dns_message.DataRule.new record.kind record.class
      ⟨BitVec.ofNat _ (record.data.end.val - record.data.start.val)⟩ record.data.start =
      ok (.Ok r0))
    (hse : record.data.start.val ≤ record.data.end.val) (he : record.data.end.val ≤ bytes.length)
    (hmax : bytes.length + 65600 ≤ Usize.max)
    (hsp : record.data.start.val ≤ p)
    (hc1 : Clean r0 ⟨BitVec.ofNat _ record.data.start.val⟩
      (octs bytes record.data.start.val (p - record.data.start.val)) r1)
    (hat : dns_message.DataRule.at_name r1 = ok true)
    (hd : Dns.decodeName (spec bytes) [] record.data.end.val p = .ok (n, q, t))
    (htk : dns_message.DataRule.name_taken r1 ⟨BitVec.ofNat _ q⟩ = ok r2)
    (hr2 : dns_message.DataRule.at_name r2 = ok false)
    (hc2 : Clean r2 ⟨BitVec.ofNat _ q⟩ (octs bytes q (record.data.end.val - q)) r3)
    (hfin : dns_message.DataRule.finish r3 = ok (.Ok ())) :
    ∃ w, dns_message.rdata_check record bytes ch = ok (.Ok w, ch) ∧
      dns_message.rdata_walk record bytes ch = ok (.Ok w) ∧
      WalkOut bytes record.data.start.val record.data.end.val w := by
  obtain ⟨hpq, hqe, hwl⟩ := rd_name_len bytes hd he
  obtain ⟨W0, hW0, hW0r, hW0a, hW0s, hW0c, hW0n⟩ := rd_walk_new record bytes r0 hnew hse he hmax
  have hS : (⟨BitVec.ofNat _ record.data.start.val⟩ : Usize) = record.data.start :=
    (rd_usize_eq (by omega) rfl).symm
  rw [hS] at hc1
  have hW0v : W0.at.val = record.data.start.val := by rw [hW0a]
  have hc1' : Clean W0.rule W0.at (octs bytes W0.at.val (p - record.data.start.val)) r1 := by
    rw [hW0r, hW0a]; exact hc1
  obtain ⟨W1, hW1, hW1r, hW1a, hW1s, hW1n, hW1c⟩ :=
    rd_octets W0 bytes record.data.end (p - record.data.start.val) r1 hc1' (by omega) he hmax
      (by omega) (Or.inr hat)
  have hW1v : W1.at.val = p := by omega
  have hW1c0 : W1.count = 0#u8 := by rw [hW1c, hW0c]
  obtain ⟨sz, ev, hsz, hev, hx, hn⟩ :=
    rd_name_both bytes ch W1.at record.data.end (by rw [hW1v]; exact hd) he
  have hevL : ev = ⟨BitVec.ofNat _ q⟩ := rd_usize_eq (by omega) hev
  obtain ⟨W3, htn, hW3r, hW3a, hW3s, hW3c, hW3n0, -⟩ :=
    rd_take_name W1 sz ev r2 (by rw [hW1r, hevL]; exact htk) (by omega)
  have hW3c1 : W3.count = 1#u8 := by rw [hW3c, hW1c0, sat_0_1]
  have hW3v : W3.at.val = q := by rw [hW3a, hev]
  have hc3 : Clean W3.rule W3.at (octs bytes W3.at.val (record.data.end.val - q)) r3 := by
    rw [hW3r, hW3a, hev, hevL]; exact hc2
  obtain ⟨W4, hW4, hW4r, hW4a, hW4s, hW4n, hW4c⟩ :=
    rd_octets W3 bytes record.data.end (record.data.end.val - q) r3 hc3 (by omega) he hmax
      (by omega) (Or.inl (by omega))
  have hdone : dns_message.Walk.done W4 record.data.end = ok (.Ok ()) :=
    rd_done W4 _ (by omega) (by rw [hW4r]; exact hfin)
  have hcnt : W4.count.val = 1 := by rw [hW4c, hW3c1]; all_goals rfl
  have hnames : W4.names = W1.at := by rw [hW4n]; exact hW3n0 hW1c0
  refine ⟨W4, ?_, ?_, ?_⟩
  · unfold dns_message.rdata_check
    simp [hW0, hW1, hW1r, hat, hx, htn, hW3r, hr2, hW4, hdone, bind_ok, Library.result_branch_ok]
  · unfold dns_message.rdata_walk
    simp [hW0, hW1, hW1r, hat, hn, htn, hW3r, hr2, hW4, hdone, bind_ok, Library.result_branch_ok]
  · unfold WalkOut
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [hnames, hW1v]; omega
    · omega
    · refine ⟨q, ?_⟩
      rw [hcnt, hnames, hW1v]
      exact DnsEncEmit.NamesSeq.cons 0 p q q n t hd (DnsEncEmit.NamesSeq.nil q)
    · intro h; rw [hcnt] at h; omega

/-- The pass over two name fields in a row (then the octets after them). -/
theorem rd_pass_two_names (record : dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (r0 r1 r1' r2 r3 : dns_message.DataRule) (p p1 q : Nat) {n1 n2 : Dns.Name}
    {t1 t2 : Dns.Table}
    (hnew : dns_message.DataRule.new record.kind record.class
      ⟨BitVec.ofNat _ (record.data.end.val - record.data.start.val)⟩ record.data.start =
      ok (.Ok r0))
    (hse : record.data.start.val ≤ record.data.end.val) (he : record.data.end.val ≤ bytes.length)
    (hmax : bytes.length + 65600 ≤ Usize.max)
    (hsp : record.data.start.val ≤ p)
    (hc1 : Clean r0 ⟨BitVec.ofNat _ record.data.start.val⟩
      (octs bytes record.data.start.val (p - record.data.start.val)) r1)
    (hat : dns_message.DataRule.at_name r1 = ok true)
    (hd1 : Dns.decodeName (spec bytes) [] record.data.end.val p = .ok (n1, p1, t1))
    (htk1 : dns_message.DataRule.name_taken r1 ⟨BitVec.ofNat _ p1⟩ = ok r1')
    (hat2 : dns_message.DataRule.at_name r1' = ok true)
    (hd2 : Dns.decodeName (spec bytes) [] record.data.end.val p1 = .ok (n2, q, t2))
    (htk2 : dns_message.DataRule.name_taken r1' ⟨BitVec.ofNat _ q⟩ = ok r2)
    (hc2 : Clean r2 ⟨BitVec.ofNat _ q⟩ (octs bytes q (record.data.end.val - q)) r3)
    (hfin : dns_message.DataRule.finish r3 = ok (.Ok ())) :
    ∃ w, dns_message.rdata_check record bytes ch = ok (.Ok w, ch) ∧
      dns_message.rdata_walk record bytes ch = ok (.Ok w) ∧
      WalkOut bytes record.data.start.val record.data.end.val w := by
  obtain ⟨hp1a, hp1b, hwl1⟩ := rd_name_len bytes hd1 he
  obtain ⟨hp2a, hp2b, hwl2⟩ := rd_name_len bytes hd2 he
  obtain ⟨W0, hW0, hW0r, hW0a, hW0s, hW0c, hW0n⟩ := rd_walk_new record bytes r0 hnew hse he hmax
  have hS : (⟨BitVec.ofNat _ record.data.start.val⟩ : Usize) = record.data.start :=
    (rd_usize_eq (by omega) rfl).symm
  rw [hS] at hc1
  have hW0v : W0.at.val = record.data.start.val := by rw [hW0a]
  have hc1' : Clean W0.rule W0.at (octs bytes W0.at.val (p - record.data.start.val)) r1 := by
    rw [hW0r, hW0a]; exact hc1
  obtain ⟨W1, hW1, hW1r, hW1a, hW1s, hW1n, hW1c⟩ :=
    rd_octets W0 bytes record.data.end (p - record.data.start.val) r1 hc1' (by omega) he hmax
      (by omega) (Or.inr hat)
  have hW1v : W1.at.val = p := by omega
  have hW1c0 : W1.count = 0#u8 := by rw [hW1c, hW0c]
  obtain ⟨sz1, ev1, hsz1, hev1, hx1, hn1⟩ :=
    rd_name_both bytes ch W1.at record.data.end (by rw [hW1v]; exact hd1) he
  have hev1L : ev1 = ⟨BitVec.ofNat _ p1⟩ := rd_usize_eq (by omega) hev1
  obtain ⟨W3, htn1, hW3r, hW3a, hW3s, hW3c, hW3n0, -⟩ :=
    rd_take_name W1 sz1 ev1 r1' (by rw [hW1r, hev1L]; exact htk1) (by omega)
  have hW3c1 : W3.count = 1#u8 := by rw [hW3c, hW1c0, sat_0_1]
  have hW3v : W3.at.val = p1 := by rw [hW3a, hev1]
  have hW3n : W3.names = W1.at := hW3n0 hW1c0
  obtain ⟨sz2, ev2, hsz2, hev2, hx2, hn2⟩ :=
    rd_name_both bytes ch W3.at record.data.end (by rw [hW3v]; exact hd2) he
  have hev2L : ev2 = ⟨BitVec.ofNat _ q⟩ := rd_usize_eq (by omega) hev2
  obtain ⟨W5, htn2, hW5r, hW5a, hW5s, hW5c, -, hW5n1⟩ :=
    rd_take_name W3 sz2 ev2 r2 (by rw [hW3r, hev2L]; exact htk2) (by omega)
  have hW5c2 : W5.count = 2#u8 := by rw [hW5c, hW3c1, sat_1_1]
  have hW5v : W5.at.val = q := by rw [hW5a, hev2]
  have hc3 : Clean W5.rule W5.at (octs bytes W5.at.val (record.data.end.val - q)) r3 := by
    rw [hW5r, hW5a, hev2, hev2L]; exact hc2
  obtain ⟨W6, hW6, hW6r, hW6a, hW6s, hW6n, hW6c⟩ :=
    rd_octets W5 bytes record.data.end (record.data.end.val - q) r3 hc3 (by omega) he hmax
      (by omega) (Or.inl (by omega))
  have hdone : dns_message.Walk.done W6 record.data.end = ok (.Ok ()) :=
    rd_done W6 _ (by omega) (by rw [hW6r]; exact hfin)
  have hcnt : W6.count.val = 2 := by rw [hW6c, hW5c2]; all_goals rfl
  have hnames : W6.names = W1.at := by
    rw [hW6n, hW5n1 (by rw [hW3c1]; decide), hW3n]
  refine ⟨W6, ?_, ?_, ?_⟩
  · unfold dns_message.rdata_check
    simp [hW0, hW1, hW1r, hat, hx1, htn1, hW3r, hat2, hx2, htn2, hW6, hdone, bind_ok,
      Library.result_branch_ok]
  · unfold dns_message.rdata_walk
    simp [hW0, hW1, hW1r, hat, hn1, htn1, hW3r, hat2, hn2, htn2, hW6, hdone, bind_ok,
      Library.result_branch_ok]
  · unfold WalkOut
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [hnames, hW1v]; omega
    · omega
    · refine ⟨q, ?_⟩
      rw [hcnt, hnames, hW1v]
      exact DnsEncEmit.NamesSeq.cons 1 p p1 q n1 t1 hd1
        (DnsEncEmit.NamesSeq.cons 0 p1 q q n2 t2 hd2 (DnsEncEmit.NamesSeq.nil q))
    · intro h; rw [hcnt] at h; omega

theorem rdata_check_path (record : dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (r0 : dns_message.DataRule)
    (hnew : dns_message.DataRule.new record.kind record.class
      ⟨BitVec.ofNat _ (record.data.end.val - record.data.start.val)⟩ record.data.start =
      ok (.Ok r0))
    (hpath : WalkPath bytes record.data.start.val record.data.end.val r0)
    (hse : record.data.start.val ≤ record.data.end.val) (he : record.data.end.val ≤ bytes.length)
    (hmax : bytes.length + 65600 ≤ Usize.max) :
    ∃ w, dns_message.rdata_check record bytes ch = ok (.Ok w, ch) ∧
      dns_message.rdata_walk record bytes ch = ok (.Ok w) ∧
      WalkOut bytes record.data.start.val record.data.end.val w := by
  obtain ⟨p, q, k, r1, r2, r3, hk2, hsp, hqe, hc1, hpe, hnp, hk2c, hc2, hfin⟩ := hpath
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · obtain ⟨hq, hr2⟩ : q = p ∧ r2 = r1 := by
      cases hnp; exact ⟨rfl, rfl⟩
    have hat : dns_message.DataRule.at_name r1 = ok false := by
      rw [← hr2]; exact hk2c (by norm_num)
    have hpE : p = record.data.end.val := by
      rcases hpe with h | h
      · exact h
      · rw [hat] at h; simp at h
    have hz : octs bytes q (record.data.end.val - q) = [] := by
      rw [show record.data.end.val - q = 0 by omega, octs_nil]
    rw [hz] at hc2
    have hr3 : r3 = r1 := (clean_nil_eq hc2).trans hr2
    refine rd_pass_no_name record bytes ch r0 r1 p hnew hse he hmax hsp hc1 hpE hat ?_
    rw [← hr3]; exact hfin
  · obtain ⟨n, t, hat, hd, htk⟩ := rd_names_one hnp
    exact rd_pass_one_name record bytes ch r0 r1 r2 r3 p q hnew hse he hmax hsp hc1 hat hd htk
      (hk2c (by norm_num)) hc2 hfin
  · obtain ⟨n1, t1, p1, n2, t2, r1', hat, hd1, htk1, hat2, hd2, htk2⟩ := rd_names_two hnp
    exact rd_pass_two_names record bytes ch r0 r1 r1' r2 r3 p p1 q hnew hse he hmax hsp hc1 hat hd1
      htk1 hat2 hd2 htk2 hc2 hfin

end DnsEncWalk
