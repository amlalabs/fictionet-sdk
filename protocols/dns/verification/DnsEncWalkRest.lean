import DnsEncWalkDefs
import DnsRData

/-! # The encoder's pass over RDATA written in full: Rest

For the formats whose octets after the fixed fields and names are any octets (RFC 2535 4.1 SIG, RFC 4034 3.1 RRSIG, RFC 4034 2.1 and RFC 7344 KEY/DNSKEY/CDNSKEY, RFC 4034 5.1 DS/CDS): RDATA the RFC spec reads (`Dns.decodeRData`, sender profile,
no table) whose octets are that RDATA written in full (`Dns.flatRData`)
takes a `WalkPath` under the rule `DataRule::new` gives for its TYPE and
CLASS. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

open DnsRData (mkUsize mkUsize_val dataRule_new_nonchars at_name_names)

theorem octs_length_le (bytes : Slice U8) (a n : Nat) : (octs bytes a n).length ≤ n := by
  unfold octs
  simp

theorem octs_length_rest (bytes : Slice U8) (a n : Nat) (h : a + n ≤ bytes.val.length) :
    (octs bytes a n).length = n := by
  unfold octs
  simp only [List.length_take, List.length_drop]
  omega

theorem octs_add_rest (bytes : Slice U8) (a n m : Nat) :
    octs bytes a (n + m) = octs bytes a n ++ octs bytes (a + n) m := by
  unfold octs
  simp [List.take_add, List.drop_drop]

/-- Clean octets, the rule `Rest` after `sk` fixed octets and no name field. -/
theorem clean_skip_rest (sc : dns_message.NameScan) (lf : U8) :
    ∀ (n : Nat) (sk : U8) (xs : List U8) (a : Usize), sk.val = n → xs.length = n →
      a.val + n ≤ Usize.max →
      Clean (.Names sk lf .Rest sc) a xs (.Names 0#u8 lf .Rest sc) := by
  intro n
  induction n with
  | zero =>
    intro sk xs a hsk hxs _
    have h0 : sk = 0#u8 := UScalar.eq_of_val_eq (by rw [hsk]; rfl)
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hxs
    subst h0
    subst hx
    exact Clean.nil _ _
  | succ n ih =>
    intro sk xs a hsk hxs hl
    cases xs with
    | nil => simp at hxs
    | cons b xs' =>
      have hne : sk ≠ 0#u8 := by
        intro h
        rw [h] at hsk
        have h0 : (0#u8 : U8).val = 0 := rfl
        omega
      obtain ⟨sk1, hsk1⟩ : ∃ sk1 : U8, core.num.U8.saturating_sub sk 1#u8 = sk1 := ⟨_, rfl⟩
      have hv1 : sk1.val = n := by
        have h := DnsName.u8_sat_sub_val sk 1#u8
        have h1 : (1#u8 : U8).val = 1 := rfl
        rw [hsk1, hsk, h1] at h
        omega
      have hxs' : xs'.length = n := by simpa using hxs
      have ha1 : (mkUsize (a.val + 1)).val = a.val + 1 := mkUsize_val _ (by omega)
      have hsk0 : (sk != 0#u8) = true := by simp [hne]
      refine Clean.cons (.Names sk lf .Rest sc) a (mkUsize (a.val + 1)) b xs'
        (.Names sk1 lf .Rest sc) (.Names 0#u8 lf .Rest sc)
        (fun e h => by cases h) ?_ ?_ ha1 (ih sk1 xs' (mkUsize (a.val + 1)) hv1 hxs' (by omega))
      · rw [at_name_names]
        simp [hne]
      · simp [DnsChars.dataRule_plain_byte_eq, hsk0, hsk1]

/-- Clean octets under `Rest` with no skip and no name field: any octets. -/
theorem clean_rest_zero (sc : dns_message.NameScan) :
    ∀ (xs : List U8) (a : Usize), a.val + xs.length ≤ Usize.max →
      Clean (.Names 0#u8 0#u8 .Rest sc) a xs (.Names 0#u8 0#u8 .Rest sc) := by
  intro xs
  induction xs with
  | nil =>
    intro a _
    exact Clean.nil _ _
  | cons b xs' ih =>
    intro a hl
    simp only [List.length_cons] at hl
    have ha1 : (mkUsize (a.val + 1)).val = a.val + 1 := mkUsize_val _ (by omega)
    refine Clean.cons (.Names 0#u8 0#u8 .Rest sc) a (mkUsize (a.val + 1)) b xs'
      (.Names 0#u8 0#u8 .Rest sc) (.Names 0#u8 0#u8 .Rest sc)
      (fun e h => by cases h) ?_ ?_ ha1 (ih (mkUsize (a.val + 1)) (by omega))
    · rw [at_name_names]
      simp
    · simp [DnsChars.dataRule_plain_byte_eq, DnsTail.tailRule_byte_eq,
        core.result.Result.Insts.CoreOpsTry.branch]

/-- Clean runs concatenate. -/
theorem clean_append_rest {r : dns_message.DataRule} {a : Usize} {xs : List U8}
    {r1 : dns_message.DataRule} (h : Clean r a xs r1) :
    ∀ (ys : List U8) (r2 : dns_message.DataRule) (a' : Usize),
      a'.val = a.val + xs.length → Clean r1 a' ys r2 → Clean r a (xs ++ ys) r2 := by
  induction h with
  | nil r a =>
    intro ys r2 a' ha' hc
    have : a' = a := UScalar.eq_of_val_eq (by simpa using ha')
    subst this
    simpa using hc
  | cons r a a1 b xs r1 r' hnf hn hp ha h ih =>
    intro ys r2 a' ha' hc
    have h2 := ih ys r2 a' (by simp only [List.length_cons] at ha'; omega) hc
    exact Clean.cons r a a1 b (xs ++ ys) r1 r2 hnf hn hp ha h2

theorem name_taken_one_rest (sc : dns_message.NameScan) (e : Usize) :
    ∃ sc2, dns_message.DataRule.name_taken (.Names 0#u8 1#u8 .Rest sc) e =
      ok (.Names 0#u8 0#u8 .Rest sc2) := by
  have hs11 : core.num.U8.saturating_sub 1#u8 1#u8 = 0#u8 := by decide
  obtain ⟨sc2, hsc2⟩ : ∃ sc2, dns_message.NameScan.new e sc.compressed = ok sc2 := ⟨_, DnsName.nameScan_new_eq _ _⟩
  exact ⟨sc2, by simp [DnsChars.dataRule_name_taken_eq, hs11, hsc2]⟩

theorem rdf_sig (t c : Nat) (h : Dns.rdataFormat t c = .sig) : t = 24 := by
  unfold Dns.rdataFormat at h
  by_cases h0 : t = Dns.RRType.a
  · by_cases hc0 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h0, ↓reduceIte] at h
  by_cases h1 : t = Dns.RRType.ns
  · simp_all
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : t = Dns.RRType.md
  · simp_all
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : t = Dns.RRType.mf
  · simp_all
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : t = Dns.RRType.cname
  · simp_all
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : t = Dns.RRType.soa
  · simp_all
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : t = Dns.RRType.mb
  · simp_all
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : t = Dns.RRType.mg
  · simp_all
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : t = Dns.RRType.mr
  · simp_all
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : t = Dns.RRType.null
  · simp_all
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : t = Dns.RRType.wks
  · by_cases hc10 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : t = Dns.RRType.ptr
  · simp_all
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : t = Dns.RRType.hinfo
  · simp_all
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : t = Dns.RRType.minfo
  · simp_all
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : t = Dns.RRType.mx
  · simp_all
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : t = Dns.RRType.txt
  · simp_all
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : t = 17
  · simp_all
  simp only [h16, ↓reduceIte] at h
  by_cases h17 : t = 18
  · simp_all
  simp only [h17, ↓reduceIte] at h
  by_cases h18 : t = 21
  · simp_all
  simp only [h18, ↓reduceIte] at h
  by_cases h19 : t = 24
  · simp_all
  simp only [h19, ↓reduceIte] at h
  by_cases h20 : t = 25 ∨ t = 48 ∨ t = 60
  · simp_all
  simp only [h20, ↓reduceIte] at h
  by_cases h21 : t = 26
  · by_cases hc21 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h21, ↓reduceIte] at h
  by_cases h22 : t = Dns.RRType.aaaa
  · by_cases hc22 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h22, ↓reduceIte] at h
  by_cases h23 : t = 30
  · simp_all
  simp only [h23, ↓reduceIte] at h
  by_cases h24 : t = 33
  · by_cases hc24 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h24, ↓reduceIte] at h
  by_cases h25 : t = 35
  · simp_all
  simp only [h25, ↓reduceIte] at h
  by_cases h26 : t = 36
  · by_cases hc26 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h26, ↓reduceIte] at h
  by_cases h27 : t = 38
  · by_cases hc27 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h27, ↓reduceIte] at h
  by_cases h28 : t = 39
  · simp_all
  simp only [h28, ↓reduceIte] at h
  by_cases h29 : t = 43 ∨ t = 59
  · simp_all
  simp only [h29, ↓reduceIte] at h
  by_cases h30 : t = 46
  · simp_all
  simp only [h30, ↓reduceIte] at h
  by_cases h31 : t = 47
  · simp_all
  simp only [h31, ↓reduceIte] at h
  by_cases h32 : t = 64 ∨ t = 65
  · by_cases hc32 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h32, ↓reduceIte] at h
  by_cases h33 : t = 250
  · simp_all
  simp only [h33, ↓reduceIte] at h
  by_cases h34 : t = 257
  · simp_all
  simp only [h34, ↓reduceIte] at h
  simp at h

theorem rdf_rrsig (t c : Nat) (h : Dns.rdataFormat t c = .rrsig) : t = 46 := by
  unfold Dns.rdataFormat at h
  by_cases h0 : t = Dns.RRType.a
  · by_cases hc0 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h0, ↓reduceIte] at h
  by_cases h1 : t = Dns.RRType.ns
  · simp_all
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : t = Dns.RRType.md
  · simp_all
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : t = Dns.RRType.mf
  · simp_all
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : t = Dns.RRType.cname
  · simp_all
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : t = Dns.RRType.soa
  · simp_all
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : t = Dns.RRType.mb
  · simp_all
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : t = Dns.RRType.mg
  · simp_all
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : t = Dns.RRType.mr
  · simp_all
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : t = Dns.RRType.null
  · simp_all
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : t = Dns.RRType.wks
  · by_cases hc10 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : t = Dns.RRType.ptr
  · simp_all
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : t = Dns.RRType.hinfo
  · simp_all
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : t = Dns.RRType.minfo
  · simp_all
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : t = Dns.RRType.mx
  · simp_all
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : t = Dns.RRType.txt
  · simp_all
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : t = 17
  · simp_all
  simp only [h16, ↓reduceIte] at h
  by_cases h17 : t = 18
  · simp_all
  simp only [h17, ↓reduceIte] at h
  by_cases h18 : t = 21
  · simp_all
  simp only [h18, ↓reduceIte] at h
  by_cases h19 : t = 24
  · simp_all
  simp only [h19, ↓reduceIte] at h
  by_cases h20 : t = 25 ∨ t = 48 ∨ t = 60
  · simp_all
  simp only [h20, ↓reduceIte] at h
  by_cases h21 : t = 26
  · by_cases hc21 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h21, ↓reduceIte] at h
  by_cases h22 : t = Dns.RRType.aaaa
  · by_cases hc22 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h22, ↓reduceIte] at h
  by_cases h23 : t = 30
  · simp_all
  simp only [h23, ↓reduceIte] at h
  by_cases h24 : t = 33
  · by_cases hc24 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h24, ↓reduceIte] at h
  by_cases h25 : t = 35
  · simp_all
  simp only [h25, ↓reduceIte] at h
  by_cases h26 : t = 36
  · by_cases hc26 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h26, ↓reduceIte] at h
  by_cases h27 : t = 38
  · by_cases hc27 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h27, ↓reduceIte] at h
  by_cases h28 : t = 39
  · simp_all
  simp only [h28, ↓reduceIte] at h
  by_cases h29 : t = 43 ∨ t = 59
  · simp_all
  simp only [h29, ↓reduceIte] at h
  by_cases h30 : t = 46
  · simp_all
  simp only [h30, ↓reduceIte] at h
  by_cases h31 : t = 47
  · simp_all
  simp only [h31, ↓reduceIte] at h
  by_cases h32 : t = 64 ∨ t = 65
  · by_cases hc32 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h32, ↓reduceIte] at h
  by_cases h33 : t = 250
  · simp_all
  simp only [h33, ↓reduceIte] at h
  by_cases h34 : t = 257
  · simp_all
  simp only [h34, ↓reduceIte] at h
  simp at h

theorem rdf_key (t c : Nat) (h : Dns.rdataFormat t c = .key) : t = 25 ∨ t = 48 ∨ t = 60 := by
  unfold Dns.rdataFormat at h
  by_cases h0 : t = Dns.RRType.a
  · by_cases hc0 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h0, ↓reduceIte] at h
  by_cases h1 : t = Dns.RRType.ns
  · simp_all
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : t = Dns.RRType.md
  · simp_all
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : t = Dns.RRType.mf
  · simp_all
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : t = Dns.RRType.cname
  · simp_all
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : t = Dns.RRType.soa
  · simp_all
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : t = Dns.RRType.mb
  · simp_all
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : t = Dns.RRType.mg
  · simp_all
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : t = Dns.RRType.mr
  · simp_all
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : t = Dns.RRType.null
  · simp_all
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : t = Dns.RRType.wks
  · by_cases hc10 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : t = Dns.RRType.ptr
  · simp_all
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : t = Dns.RRType.hinfo
  · simp_all
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : t = Dns.RRType.minfo
  · simp_all
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : t = Dns.RRType.mx
  · simp_all
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : t = Dns.RRType.txt
  · simp_all
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : t = 17
  · simp_all
  simp only [h16, ↓reduceIte] at h
  by_cases h17 : t = 18
  · simp_all
  simp only [h17, ↓reduceIte] at h
  by_cases h18 : t = 21
  · simp_all
  simp only [h18, ↓reduceIte] at h
  by_cases h19 : t = 24
  · simp_all
  simp only [h19, ↓reduceIte] at h
  by_cases h20 : t = 25 ∨ t = 48 ∨ t = 60
  · simp_all
  simp only [h20, ↓reduceIte] at h
  by_cases h21 : t = 26
  · by_cases hc21 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h21, ↓reduceIte] at h
  by_cases h22 : t = Dns.RRType.aaaa
  · by_cases hc22 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h22, ↓reduceIte] at h
  by_cases h23 : t = 30
  · simp_all
  simp only [h23, ↓reduceIte] at h
  by_cases h24 : t = 33
  · by_cases hc24 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h24, ↓reduceIte] at h
  by_cases h25 : t = 35
  · simp_all
  simp only [h25, ↓reduceIte] at h
  by_cases h26 : t = 36
  · by_cases hc26 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h26, ↓reduceIte] at h
  by_cases h27 : t = 38
  · by_cases hc27 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h27, ↓reduceIte] at h
  by_cases h28 : t = 39
  · simp_all
  simp only [h28, ↓reduceIte] at h
  by_cases h29 : t = 43 ∨ t = 59
  · simp_all
  simp only [h29, ↓reduceIte] at h
  by_cases h30 : t = 46
  · simp_all
  simp only [h30, ↓reduceIte] at h
  by_cases h31 : t = 47
  · simp_all
  simp only [h31, ↓reduceIte] at h
  by_cases h32 : t = 64 ∨ t = 65
  · by_cases hc32 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h32, ↓reduceIte] at h
  by_cases h33 : t = 250
  · simp_all
  simp only [h33, ↓reduceIte] at h
  by_cases h34 : t = 257
  · simp_all
  simp only [h34, ↓reduceIte] at h
  simp at h

theorem rdf_ds (t c : Nat) (h : Dns.rdataFormat t c = .ds) : t = 43 ∨ t = 59 := by
  unfold Dns.rdataFormat at h
  by_cases h0 : t = Dns.RRType.a
  · by_cases hc0 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h0, ↓reduceIte] at h
  by_cases h1 : t = Dns.RRType.ns
  · simp_all
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : t = Dns.RRType.md
  · simp_all
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : t = Dns.RRType.mf
  · simp_all
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : t = Dns.RRType.cname
  · simp_all
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : t = Dns.RRType.soa
  · simp_all
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : t = Dns.RRType.mb
  · simp_all
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : t = Dns.RRType.mg
  · simp_all
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : t = Dns.RRType.mr
  · simp_all
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : t = Dns.RRType.null
  · simp_all
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : t = Dns.RRType.wks
  · by_cases hc10 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : t = Dns.RRType.ptr
  · simp_all
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : t = Dns.RRType.hinfo
  · simp_all
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : t = Dns.RRType.minfo
  · simp_all
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : t = Dns.RRType.mx
  · simp_all
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : t = Dns.RRType.txt
  · simp_all
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : t = 17
  · simp_all
  simp only [h16, ↓reduceIte] at h
  by_cases h17 : t = 18
  · simp_all
  simp only [h17, ↓reduceIte] at h
  by_cases h18 : t = 21
  · simp_all
  simp only [h18, ↓reduceIte] at h
  by_cases h19 : t = 24
  · simp_all
  simp only [h19, ↓reduceIte] at h
  by_cases h20 : t = 25 ∨ t = 48 ∨ t = 60
  · simp_all
  simp only [h20, ↓reduceIte] at h
  by_cases h21 : t = 26
  · by_cases hc21 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h21, ↓reduceIte] at h
  by_cases h22 : t = Dns.RRType.aaaa
  · by_cases hc22 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h22, ↓reduceIte] at h
  by_cases h23 : t = 30
  · simp_all
  simp only [h23, ↓reduceIte] at h
  by_cases h24 : t = 33
  · by_cases hc24 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h24, ↓reduceIte] at h
  by_cases h25 : t = 35
  · simp_all
  simp only [h25, ↓reduceIte] at h
  by_cases h26 : t = 36
  · by_cases hc26 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h26, ↓reduceIte] at h
  by_cases h27 : t = 38
  · by_cases hc27 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h27, ↓reduceIte] at h
  by_cases h28 : t = 39
  · simp_all
  simp only [h28, ↓reduceIte] at h
  by_cases h29 : t = 43 ∨ t = 59
  · simp_all
  simp only [h29, ↓reduceIte] at h
  by_cases h30 : t = 46
  · simp_all
  simp only [h30, ↓reduceIte] at h
  by_cases h31 : t = 47
  · simp_all
  simp only [h31, ↓reduceIte] at h
  by_cases h32 : t = 64 ∨ t = 65
  · by_cases hc32 : c = Dns.RRClass.inet
    · simp_all
    · simp_all
  simp only [h32, ↓reduceIte] at h
  by_cases h33 : t = 250
  · simp_all
  simp only [h33, ↓reduceIte] at h
  by_cases h34 : t = 257
  · simp_all
  simp only [h34, ↓reduceIte] at h
  simp at h

/-- The name a SIG-like RDATA opens: one name field at `s + 18`, read by the
spec with no table, ends at `p1`. -/
theorem name_end_le (M : Dns.Bytes) (limit pos : Nat) {n : Dns.Name} {p1 : Nat} {t : Dns.Table}
    (h : Dns.decodeName M [] limit pos = .ok (n, p1, t)) : p1 ≤ limit := by
  rw [DnsName.decodeName_eq] at h
  revert h
  cases hr : Dns.readLabels M [] limit pos with
  | error _ => intro h; cases h
  | ok r =>
    obtain ⟨ls, tpos, tail, e'⟩ := r
    have hb := DnsRData.readLabels_bounds M [] limit _ pos rfl ls tpos tail e' hr
    intro h
    dsimp only at h
    split at h
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact hb.2.1

theorem decodeRDataNames_one (M : Dns.Bytes) (e p : Nat) {ns : List Dns.Name} {q : Nat}
    {tbl' : Dns.Table} (h : Dns.decodeRDataNames M false e 1 p [] = .ok (ns, q, tbl')) :
    ∃ n p1 t, Dns.decodeName M [] e p = .ok (n, p1, t) := by
  simp only [Dns.decodeRDataNames, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
    pure, Except.pure] at h
  cases hd : Dns.decodeName M [] e p with
  | error err => simp [hd] at h
  | ok v =>
    obtain ⟨n, p1, t⟩ := v
    exact ⟨n, p1, t, rfl⟩

/-- The decoding of a SIG or RRSIG (RFC 2535 4.1, RFC 4034 3.1) in the sender
profile: 18 fixed octets, then one name the spec reads at `s + 18`. -/
theorem dec_names18 (M : Dns.Bytes) (s e : Nat) {fmt : Dns.RDataFormat} {rd : Dns.RData}
    {t : Dns.Table} (hf : fmt = .sig ∨ fmt = .rrsig)
    (hd : Dns.decodeRData M false [] fmt s e = .ok (rd, t)) :
    s + 18 ≤ e ∧ ∃ n p1 t', Dns.decodeName M [] e (s + 18) = .ok (n, p1, t') := by
  have hx : Dns.decodeRData M false [] fmt s e = Dns.decodeExtension M false [] fmt s e := by
    rcases hf with rfl | rfl <;> rfl
  have hel : Dns.extensionLayout M fmt s e = .ok (18, 1) := by
    rcases hf with rfl | rfl <;> rfl
  rw [hx] at hd
  unfold Dns.decodeExtension at hd
  rw [hel] at hd
  simp only [Bind.bind, Except.bind, pure, Except.pure, Bool.false_and] at hd
  by_cases h : s + 18 > e
  · simp [h, throw, throwThe, MonadExceptOf.throw] at hd
  · simp only [h, ↓reduceIte] at hd
    generalize hn : Dns.decodeRDataNames M false e 1 (s + 18) [] = R at hd
    cases R with
    | error err => simp at hd
    | ok r =>
      obtain ⟨ns, q, tbl'⟩ := r
      exact ⟨by omega, decodeRDataNames_one M e (s + 18) hn⟩

/-- The decoding of a KEY, DNSKEY, CDNSKEY, DS or CDS (RFC 4034 2.1, 5.1,
RFC 7344): 4 fixed octets, no name. -/
theorem dec_key4 (M : Dns.Bytes) (s e : Nat) {fmt : Dns.RDataFormat} {rd : Dns.RData}
    {t : Dns.Table} (hf : fmt = .key ∨ fmt = .ds)
    (hd : Dns.decodeRData M false [] fmt s e = .ok (rd, t)) : s + 4 ≤ e := by
  have hx : Dns.decodeRData M false [] fmt s e = Dns.decodeExtension M false [] fmt s e := by
    rcases hf with rfl | rfl <;> rfl
  have hel : Dns.extensionLayout M fmt s e = .ok (4, 0) := by
    rcases hf with rfl | rfl <;> rfl
  rw [hx] at hd
  unfold Dns.decodeExtension at hd
  rw [hel] at hd
  simp only [Bind.bind, Except.bind, pure, Except.pure, Bool.false_and] at hd
  by_cases h : s + 4 > e
  · simp [h, throw, throwThe, MonadExceptOf.throw] at hd
  · omega

/-- The translated `DataRule::new` for a kind with one name field after 18 (or
4) fixed octets and a `Rest` tail. -/
theorem new_names_rest (kind cls : U16) (len off : Usize) (sk lf : U8) (c : dns_message.Compressed)
    (hk1 : kind ≠ 1#u16) (hk28 : kind ≠ 28#u16) (hk11 : kind ≠ 11#u16) (hk38 : kind ≠ 38#u16)
    (hk35 : kind ≠ 35#u16) (h41 : kind ≠ 41#u16) (h13 : kind ≠ 13#u16) (h16 : kind ≠ 16#u16)
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Rest, c⟩))
    (hfit : off.val + sk.val ≤ Usize.max) :
    ∃ sc, dns_message.DataRule.new kind cls len off = ok (.Ok (.Names sk lf .Rest sc)) := by
  obtain ⟨v, hv, hvv⟩ : ∃ v : Usize,
      Usize.checked_add off (core.convert.num.FromUsizeU8.from sk) = some v ∧
        v.val = off.val + sk.val := by
    have hkv := core.convert.num.FromUsizeU8.from_val_eq sk
    have hs := Usize.checked_add_bv_spec off (core.convert.num.FromUsizeU8.from sk)
    cases hca : Usize.checked_add off (core.convert.num.FromUsizeU8.from sk) with
    | none =>
      simp only [hca] at hs
      omega
    | some v =>
      simp only [hca] at hs
      exact ⟨v, rfl, by omega⟩
  obtain ⟨sc, hsc⟩ : ∃ sc, dns_message.NameScan.new v c = ok sc := ⟨_, DnsName.nameScan_new_eq _ _⟩
  refine ⟨sc, ?_⟩
  rw [dataRule_new_nonchars kind cls len off h41 h13 h16]
  have hc1 : ¬ (cls = 1#u16 ∧ ((kind = 1#u16 ∧ len ≠ 4#usize) ∨
      (kind = 28#u16 ∧ len ≠ 16#usize) ∨ (kind = 11#u16 ∧ len < 5#usize))) := by
    rintro ⟨-, (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)⟩
    · exact hk1 h
    · exact hk28 h
    · exact hk11 h
  have hc2 : ¬ (cls = 1#u16 ∧ kind = 38#u16) := fun h => hk38 h.2
  rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hk35, hlay]
  simp [lift, DnsTail.tailRule_new_eq, hv, core.option.Option.ok_or,
    Library.result_branch_ok, hsc]

/-- A SIG or RRSIG: 18 fixed octets, one name, then any octets. -/
theorem walk_names18 (kind cls : U16) (bytes : Slice U8) (s e : Nat) (c : dns_message.Compressed)
    (hk1 : kind ≠ 1#u16) (hk28 : kind ≠ 28#u16) (hk11 : kind ≠ 11#u16) (hk38 : kind ≠ 38#u16)
    (hk35 : kind ≠ 35#u16) (h41 : kind ≠ 41#u16) (h13 : kind ≠ 13#u16) (h16 : kind ≠ 16#u16)
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨18#u8, 1#u8, .Rest, c⟩))
    (he : e ≤ bytes.val.length) (hmax : bytes.val.length + 65600 ≤ Usize.max)
    (h18 : s + 18 ≤ e) (n : Dns.Name) (p1 : Nat) (t : Dns.Table)
    (hn : Dns.decodeName (spec bytes) [] e (s + 18) = .ok (n, p1, t)) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  have hbd := name_end_le (spec bytes) e (s + 18) hn
  have hoff : (⟨BitVec.ofNat _ s⟩ : Usize).val = s := mkUsize_val s (by omega)
  have hoff1 : (⟨BitVec.ofNat _ p1⟩ : Usize).val = p1 := mkUsize_val p1 (by omega)
  obtain ⟨sc, hnew⟩ := new_names_rest kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ 18#u8 1#u8 c
    hk1 hk28 hk11 hk38 hk35 h41 h13 h16 hlay (by
      have h18v : (18#u8 : U8).val = 18 := rfl
      rw [hoff, h18v]
      omega)
  refine ⟨.Names 18#u8 1#u8 .Rest sc, hnew, ?_⟩
  obtain ⟨sc2, htk⟩ := name_taken_one_rest sc ⟨BitVec.ofNat _ p1⟩
  have hat : dns_message.DataRule.at_name (.Names 0#u8 1#u8 .Rest sc) = ok true := by
    rw [at_name_names]
    simp
  have hpath : NamesPath bytes e 1 (.Names 0#u8 1#u8 .Rest sc) (s + 18) p1
      (.Names 0#u8 0#u8 .Rest sc2) :=
    NamesPath.cons 0 _ _ _ (s + 18) p1 p1 n t hat hn (by omega) htk (NamesPath.nil p1 _)
  have hc1 : Clean (.Names 18#u8 1#u8 .Rest sc) ⟨BitVec.ofNat _ s⟩
      (octs bytes s (s + 18 - s)) (.Names 0#u8 1#u8 .Rest sc) := by
    rw [show s + 18 - s = 18 by omega]
    exact clean_skip_rest sc 1#u8 18 18#u8 (octs bytes s 18) ⟨BitVec.ofNat _ s⟩ rfl
      (octs_length_rest bytes s 18 (by omega)) (by rw [hoff]; omega)
  have hc2 : Clean (.Names 0#u8 0#u8 .Rest sc2) ⟨BitVec.ofNat _ p1⟩
      (octs bytes p1 (e - p1)) (.Names 0#u8 0#u8 .Rest sc2) :=
    clean_rest_zero sc2 _ ⟨BitVec.ofNat _ p1⟩ (by
      have := octs_length_le bytes p1 (e - p1)
      rw [hoff1]
      omega)
  have hfin : dns_message.DataRule.finish (.Names 0#u8 0#u8 .Rest sc2) =
      ok (core.result.Result.Ok ()) := by
    simp [DnsChars.dataRule_finish_eq, DnsTail.tailRule_finish_eq]
  have hat2 : dns_message.DataRule.at_name (.Names 0#u8 0#u8 .Rest sc2) = ok false := by
    rw [at_name_names]
    simp
  exact ⟨s + 18, p1, 1, .Names 0#u8 1#u8 .Rest sc, .Names 0#u8 0#u8 .Rest sc2,
    .Names 0#u8 0#u8 .Rest sc2, by norm_num, by omega, hbd, hc1, Or.inr hat, hpath,
    fun _ => hat2, hc2, hfin⟩

/-- A KEY, DS (4 fixed octets, no name, then any octets). -/
theorem walk_key4 (kind cls : U16) (bytes : Slice U8) (s e : Nat) (c : dns_message.Compressed)
    (hk1 : kind ≠ 1#u16) (hk28 : kind ≠ 28#u16) (hk11 : kind ≠ 11#u16) (hk38 : kind ≠ 38#u16)
    (hk35 : kind ≠ 35#u16) (h41 : kind ≠ 41#u16) (h13 : kind ≠ 13#u16) (h16 : kind ≠ 16#u16)
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨4#u8, 0#u8, .Rest, c⟩))
    (hse : s ≤ e) (he : e ≤ bytes.val.length) (hmax : bytes.val.length + 65600 ≤ Usize.max)
    (h4 : s + 4 ≤ e) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  have hoff : (⟨BitVec.ofNat _ s⟩ : Usize).val = s := mkUsize_val s (by omega)
  have hoff2 : (⟨BitVec.ofNat _ (s + 4)⟩ : Usize).val = s + 4 := mkUsize_val (s + 4) (by omega)
  obtain ⟨sc, hnew⟩ := new_names_rest kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ 4#u8 0#u8 c
    hk1 hk28 hk11 hk38 hk35 h41 h13 h16 hlay (by
      have h4v : (4#u8 : U8).val = 4 := rfl
      rw [hoff, h4v]
      omega)
  refine ⟨.Names 4#u8 0#u8 .Rest sc, hnew, ?_⟩
  have hc1 : Clean (.Names 4#u8 0#u8 .Rest sc) ⟨BitVec.ofNat _ s⟩ (octs bytes s 4)
      (.Names 0#u8 0#u8 .Rest sc) :=
    clean_skip_rest sc 0#u8 4 4#u8 (octs bytes s 4) ⟨BitVec.ofNat _ s⟩ rfl
      (octs_length_rest bytes s 4 (by omega)) (by rw [hoff]; omega)
  have hc2 : Clean (.Names 0#u8 0#u8 .Rest sc) ⟨BitVec.ofNat _ (s + 4)⟩
      (octs bytes (s + 4) (e - s - 4)) (.Names 0#u8 0#u8 .Rest sc) :=
    clean_rest_zero sc _ ⟨BitVec.ofNat _ (s + 4)⟩ (by
      have := octs_length_le bytes (s + 4) (e - s - 4)
      rw [hoff2]
      omega)
  have hcat := clean_append_rest hc1 (octs bytes (s + 4) (e - s - 4)) (.Names 0#u8 0#u8 .Rest sc)
    ⟨BitVec.ofNat _ (s + 4)⟩ (by rw [hoff2, hoff, octs_length_rest bytes s 4 (by omega)]) hc2
  have hbig : Clean (.Names 4#u8 0#u8 .Rest sc) ⟨BitVec.ofNat _ s⟩ (octs bytes s (e - s))
      (.Names 0#u8 0#u8 .Rest sc) := by
    have hsplit : e - s = 4 + (e - s - 4) := by omega
    rw [hsplit, octs_add_rest]
    exact hcat
  have hnil : octs bytes e 0 = [] := by simp [octs]
  have hemp : Clean (.Names 0#u8 0#u8 .Rest sc) ⟨BitVec.ofNat _ e⟩ (octs bytes e (e - e))
      (.Names 0#u8 0#u8 .Rest sc) := by
    rw [Nat.sub_self, hnil]
    exact Clean.nil _ _
  have hfin : dns_message.DataRule.finish (.Names 0#u8 0#u8 .Rest sc) =
      ok (core.result.Result.Ok ()) := by
    simp [DnsChars.dataRule_finish_eq, DnsTail.tailRule_finish_eq]
  have hat2 : dns_message.DataRule.at_name (.Names 0#u8 0#u8 .Rest sc) = ok false := by
    rw [at_name_names]
    simp
  exact ⟨e, e, 0, .Names 0#u8 0#u8 .Rest sc, .Names 0#u8 0#u8 .Rest sc,
    .Names 0#u8 0#u8 .Rest sc, by norm_num, hse, le_refl e, hbig, Or.inl rfl,
    NamesPath.nil e _, fun _ => hat2, hemp, hfin⟩

theorem rdata_layout_24 (cls : U16) :
    dns_message.rdata_layout 24#u16 cls = ok (some ⟨18#u8, 1#u8, .Rest, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]

theorem rdata_layout_46 (cls : U16) :
    dns_message.rdata_layout 46#u16 cls = ok (some ⟨18#u8, 1#u8, .Rest, .Refused⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]

theorem walkPath_rest (kind cls : U16) (bytes : Slice U8) (s e : Nat) {rd : Dns.RData}
    {t : Dns.Table}
    (hfmt : [.sig, .rrsig, .key, .ds].contains (Dns.rdataFormat kind.val cls.val))
    (hd : Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat kind.val cls.val) s e = .ok (rd, t))
    (hflat : Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd)
    (hse : s ≤ e) (he : e ≤ bytes.length) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hk : kind.val ≠ 41) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  have _ := hflat
  have _ := hk
  have he' : e ≤ bytes.val.length := he
  have hmax' : bytes.val.length + 65600 ≤ Usize.max := hmax
  have hmem : Dns.rdataFormat kind.val cls.val = .sig ∨ Dns.rdataFormat kind.val cls.val = .rrsig ∨
      Dns.rdataFormat kind.val cls.val = .key ∨ Dns.rdataFormat kind.val cls.val = .ds := by
    revert hfmt
    generalize Dns.rdataFormat kind.val cls.val = f
    cases f <;> decide
  rcases hmem with hm | hm | hm | hm
  · have h24 := rdf_sig _ _ hm
    obtain rfl : kind = 24#u16 := UScalar.eq_of_val_eq (by rw [h24]; rfl)
    obtain ⟨h18, n, p1, t1, hn⟩ := dec_names18 (spec bytes) s e (Or.inl hm) hd
    exact walk_names18 (24#u16) cls bytes s e .Allowed (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (rdata_layout_24 cls) he' hmax' h18 n p1 t1 hn
  · have h46 := rdf_rrsig _ _ hm
    obtain rfl : kind = 46#u16 := UScalar.eq_of_val_eq (by rw [h46]; rfl)
    obtain ⟨h18, n, p1, t1, hn⟩ := dec_names18 (spec bytes) s e (Or.inr hm) hd
    exact walk_names18 (46#u16) cls bytes s e .Refused (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (rdata_layout_46 cls) he' hmax' h18 n p1 t1 hn
  · rcases rdf_key _ _ hm with h | h | h
    · obtain rfl : kind = 25#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      have h4 := dec_key4 (spec bytes) s e (Or.inl hm) hd
      exact walk_key4 (25#u16) cls bytes s e .Refused (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hse he' hmax' h4
    · obtain rfl : kind = 48#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      have h4 := dec_key4 (spec bytes) s e (Or.inl hm) hd
      exact walk_key4 (48#u16) cls bytes s e .Refused (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hse he' hmax' h4
    · obtain rfl : kind = 60#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      have h4 := dec_key4 (spec bytes) s e (Or.inl hm) hd
      exact walk_key4 (60#u16) cls bytes s e .Refused (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hse he' hmax' h4
  · rcases rdf_ds _ _ hm with h | h
    · obtain rfl : kind = 43#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      have h4 := dec_key4 (spec bytes) s e (Or.inr hm) hd
      exact walk_key4 (43#u16) cls bytes s e .Refused (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hse he' hmax' h4
    · obtain rfl : kind = 59#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      have h4 := dec_key4 (spec bytes) s e (Or.inr hm) hd
      exact walk_key4 (59#u16) cls bytes s e .Refused (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hse he' hmax' h4

end DnsEncWalk
