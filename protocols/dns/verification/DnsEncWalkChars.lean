import DnsEncWalkDefs
import DnsChars
import DnsName

/-! # The encoder's pass over RDATA written in full: Chars

For the character-string formats TXT and HINFO (RFC 1035 3.3.2, 3.3.14): RDATA the RFC spec reads (`Dns.decodeRData`, sender profile,
no table) whose octets are that RDATA written in full (`Dns.flatRData`)
takes a `WalkPath` under the rule `DataRule::new` gives for its TYPE and
CLASS. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

theorem usize_mk_val (n : Nat) (h : n ≤ Usize.max) :
    (⟨BitVec.ofNat _ n⟩ : Usize).val = n := by
  have hm := Usize.max_succ_eq_pow
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt ?_
  have hw : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hw]
  omega

theorem one_val : (1#usize : Usize).val = 1 := rfl

theorem rdataFormat_txt_kind (k c : Nat) (h : Dns.rdataFormat k c = .txt) : k = 16 := by
  unfold Dns.rdataFormat at h
  by_cases hN : k = Dns.RRType.a
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.ns
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.md
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.mf
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.cname
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.soa
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.mb
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.mg
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.mr
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.null
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.wks
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.ptr
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.hinfo
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.minfo
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.mx
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.txt
  · exact hN
  rw [ite_eq_right hN] at h
  by_cases hN : k = 17
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 18
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 21
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 24
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 25 ∨ k = 48 ∨ k = 60
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 26
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.aaaa
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 30
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 33
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 35
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 36
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 38
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 39
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 43 ∨ k = 59
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 46
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 47
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 64 ∨ k = 65
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 250
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 257
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  cases h

theorem rdataFormat_hinfo_kind (k c : Nat) (h : Dns.rdataFormat k c = .hinfo) : k = 13 := by
  unfold Dns.rdataFormat at h
  by_cases hN : k = Dns.RRType.a
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.ns
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.md
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.mf
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.cname
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.soa
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.mb
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.mg
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.mr
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.null
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.wks
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.ptr
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.hinfo
  · exact hN
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.minfo
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.mx
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.txt
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 17
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 18
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 21
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 24
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 25 ∨ k = 48 ∨ k = 60
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 26
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = Dns.RRType.aaaa
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 30
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 33
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 35
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 36
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 38
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 39
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 43 ∨ k = 59
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 46
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 47
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 64 ∨ k = 65
  · rw [ite_eq_left hN] at h
    split at h <;> cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 250
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  by_cases hN : k = 257
  · rw [ite_eq_left hN] at h
    cases h
  rw [ite_eq_right hN] at h
  cases h

/-- One octet at a character-string rule, as the walk's `plain_byte` and the
fold's `DataRule::byte` step: a successful octet is `plain_byte` accepting
it, with the same rule after. -/
theorem step_chars (left : U8) (count off : Usize) (pair : Bool) (b : U8)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hc : count.val + 1 ≤ Usize.max) (ho : off.val + 1 ≤ Usize.max) :
    ∃ (o1 : Usize) (r1 : dns_message.DataRule), o1.val = off.val + 1 ∧
      DnsChars.step (.Characters left count pair, L, B, off) b = ok (r1, L, B, o1) ∧
      ((∃ e, r1 = .Failed e) ∨
        (∃ (left' : U8) (c : Usize), c.val ≤ count.val + 1 ∧ r1 = .Characters left' c pair ∧
          dns_message.DataRule.plain_byte (.Characters left count pair) b off =
            ok (.Ok (), r1))) := by
  obtain ⟨c1, hc1v, hb⟩ := DnsChars.byte_chars left count pair b off L B hc
  obtain ⟨c1', hc1', hc1v'⟩ := DnsName.usize_add_some count 1#usize (by simpa using hc)
  rw [one_val] at hc1v'
  by_cases hl : left.val ≠ 0
  · rw [ite_eq_left hl] at hb
    obtain ⟨o1, hv, hs⟩ := DnsChars.step_eq _ b off L B _ hb ho
    have hl' : left ≠ 0#u8 := fun h => hl (by rw [h]; rfl)
    refine ⟨o1, _, hv, hs, Or.inr ⟨_, count, by omega, rfl, ?_⟩⟩
    simp [dns_message.DataRule.plain_byte, hl', lift, bind_ok]
  · have hl0 : left = 0#u8 := UScalar.eq_of_val_eq (by simp at hl; simp [hl])
    rw [ite_eq_right hl] at hb
    by_cases hp : pair = true ∧ 2 < count.val + 1
    · rw [ite_eq_left hp] at hb
      obtain ⟨o1, hv, hs⟩ := DnsChars.step_eq _ b off L B _ hb ho
      exact ⟨o1, _, hv, hs, Or.inl ⟨_, rfl⟩⟩
    · rw [ite_eq_right hp] at hb
      obtain ⟨o1, hv, hs⟩ := DnsChars.step_eq _ b off L B _ hb ho
      have hcc : c1 = c1' := UScalar.eq_of_val_eq (by omega)
      subst hcc
      refine ⟨o1, _, hv, hs, Or.inr ⟨b, c1, by omega, rfl, ?_⟩⟩
      subst hl0
      cases pair
      · simp [dns_message.DataRule.plain_byte, hc1', lift, core.option.Option.ok_or,
          Library.result_branch_ok, bind_ok]
      · have hle : c1.val ≤ 2 := by
          have hp' := hp
          simp only [true_and, not_lt] at hp'
          omega
        simp [dns_message.DataRule.plain_byte, hc1', lift, core.option.Option.ok_or,
          Library.result_branch_ok, bind_ok, hle]

/-- The character-string rule's octets, one at a time, as `Clean`: a run
of `plain_byte` steps that end in a non-failed rule is `Clean`, and the
rule at the end is a character-string rule. -/
theorem clean_fold (pair : Bool) : ∀ (xs : List U8) (left : U8) (count off : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize) (st : DnsChars.St),
    off.val + xs.length ≤ Usize.max → count.val + xs.length ≤ Usize.max →
    List.foldlM DnsChars.step (.Characters left count pair, L, B, off) xs = ok st →
    (∀ e, st.1 ≠ .Failed e) →
    (∃ l c, st.1 = .Characters l c pair) ∧ Clean (.Characters left count pair) off xs st.1 := by
  intro xs
  induction xs with
  | nil =>
    intro left count off L B st _ _ h _
    have h' : (ok (.Characters left count pair, L, B, off) : Result DnsChars.St) = ok st := h
    simp only [ok.injEq] at h'
    subst h'
    exact ⟨⟨left, count, rfl⟩, Clean.nil _ _⟩
  | cons b xs ih =>
    intro left count off L B st hoff hcnt h hnf
    have hc : count.val + 1 ≤ Usize.max := by simp at hcnt; omega
    have ho : off.val + 1 ≤ Usize.max := by simp at hoff; omega
    obtain ⟨o1, r1, hv, hs, hcase⟩ := step_chars left count off pair b L B hc ho
    rw [List.foldlM_cons, hs, bind_tc_ok] at h
    rcases hcase with ⟨e, rfl⟩ | ⟨l', c, hcle, rfl, hplain⟩
    · obtain ⟨o', ho'⟩ := DnsChars.fold_failed e L B xs o1 (by simp at hoff; omega)
      rw [ho'] at h
      simp only [ok.injEq] at h
      subst h
      exact absurd rfl (hnf e)
    · have hih := ih l' c o1 L B st (by simp at hoff; omega) (by simp at hcnt; omega) h hnf
      refine ⟨hih.1, ?_⟩
      exact Clean.cons _ off o1 b xs _ st.1 (fun e h => by cases h)
        (by simp [dns_message.DataRule.at_name]) hplain hv hih.2

/-- A whole pass over character-string RDATA written in full: the walk with
no name field, the rule accepting at the end. -/
theorem walk_core (bytes : Slice U8) (s e : Nat) (pair : Bool)
    (hse : s ≤ e) (he : e ≤ bytes.length) (hmax : bytes.length + 65600 ≤ Usize.max)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize) (st : DnsChars.St)
    (hf : List.foldlM DnsChars.step
        (.Characters 0#u8 0#usize pair, L, B, (⟨BitVec.ofNat _ s⟩ : Usize))
        (octs bytes s (e - s)) = ok st)
    (hfin : dns_message.DataRule.finish st.1 = ok (.Ok ())) :
    WalkPath bytes s e (.Characters 0#u8 0#usize pair) := by
  have hoff : (⟨BitVec.ofNat _ s⟩ : Usize).val = s := usize_mk_val s (by omega)
  have hlen : (octs bytes s (e - s)).length = e - s := by
    unfold octs
    simp only [List.length_take, List.length_drop, Slice.length] at *
    omega
  have hnf : ∀ x, st.1 ≠ .Failed x := by
    intro x hx
    rw [hx] at hfin
    simp [dns_message.DataRule.finish] at hfin
  obtain ⟨⟨l, c, hst⟩, hcl⟩ := clean_fold pair (octs bytes s (e - s)) 0#u8 0#usize
    ⟨BitVec.ofNat _ s⟩ L B st (by rw [hoff, hlen]; omega)
    (by rw [hlen]; have : (0#usize : Usize).val = 0 := rfl; omega) hf hnf
  have hnil : octs bytes e (e - e) = [] := by simp [octs]
  refine ⟨e, e, 0, st.1, st.1, st.1, by norm_num, hse, le_refl e, hcl, Or.inl rfl,
    NamesPath.nil _ _, fun _ => ?_, ?_, hfin⟩
  · rw [hst]; simp [dns_message.DataRule.at_name]
  · rw [hnil]; exact Clean.nil _ _

/-- The spec's octets from `s` are the octets of `[s, e)` written in full,
then the octets from `e`. -/
theorem drop_split (bytes : Slice U8) (s e : Nat) (hse : s ≤ e) :
    (spec bytes).drop s =
      List.map (fun b : U8 => UInt8.ofBitVec b.bv) (octs bytes s (e - s)) ++
        (spec bytes).drop e := by
  have h1 := (List.take_append_drop (e - s) ((spec bytes).drop s)).symm
  rw [List.drop_drop, show s + (e - s) = e by omega] at h1
  rw [h1]
  congr 1
  simp [spec, octs, List.map_drop, List.map_take]

/-- **TXT and HINFO RDATA: the encoder's pass is a `WalkPath`.** -/
theorem walkPath_chars (kind cls : U16) (bytes : Slice U8) (s e : Nat) {rd : Dns.RData}
    {t : Dns.Table}
    (hfmt : Dns.rdataFormat kind.val cls.val = .txt ∨ Dns.rdataFormat kind.val cls.val = .hinfo)
    (hd : Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat kind.val cls.val) s e = .ok (rd, t))
    (hflat : Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd)
    (hse : s ≤ e) (he : e ≤ bytes.length) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hk : kind.val ≠ 41) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  have _ := hflat
  have hk' : kind = 16#u16 ∨ kind = 13#u16 := by
    rcases hfmt with h | h
    · exact Or.inl (UScalar.eq_of_val_eq (by rw [rdataFormat_txt_kind _ _ h]; rfl))
    · exact Or.inr (UScalar.eq_of_val_eq (by rw [rdataFormat_hinfo_kind _ _ h]; rfl))
  refine ⟨_, DnsChars.new_chars kind cls _ _ hk', ?_⟩
  have hoff : (⟨BitVec.ofNat _ s⟩ : Usize).val = s := usize_mk_val s (by omega)
  have hlen : (octs bytes s (e - s)).length = e - s := by
    unfold octs
    simp only [List.length_take, List.length_drop, Slice.length] at *
    omega
  have hm := drop_split bytes s e hse
  have hsum : s + (octs bytes s (e - s)).length = e := by omega
  rcases hk' with rfl | rfl
  · obtain ⟨rule, hnew, st, hf, hiff⟩ := DnsChars.txt_rfc (octs bytes s (e - s)) (spec bytes) s
      ((spec bytes).drop e) hm cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩
      (Array.repeat 16384#usize 0#u8) (Array.repeat 128#usize (0#u16, 0#u8)) false []
      (by rw [hlen]; omega) (by rw [hoff, hlen]; omega)
    rw [DnsChars.new_chars 16#u16 cls _ _ (Or.inl rfl)] at hnew
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hnew
    subst hnew
    have hd16 : Dns.rdataFormat (16#u16 : U16).val cls.val = Dns.rdataFormat 16 cls.val := rfl
    rw [hd16] at hd
    rw [hsum] at hiff
    have hfin := hiff.mpr ⟨_, hd⟩
    have hf' : List.foldlM DnsChars.step
        (.Characters 0#u8 0#usize (decide ((16#u16 : U16) = 13#u16)),
          Array.repeat 16384#usize 0#u8, Array.repeat 128#usize (0#u16, 0#u8),
          (⟨BitVec.ofNat _ s⟩ : Usize))
        (octs bytes s (e - s)) = ok st := by
      rw [DnsChars.step_eq_fun]; exact hf
    exact walk_core bytes s e _ hse he hmax _ _ st hf' hfin
  · obtain ⟨rule, hnew, st, hf, hiff⟩ := DnsChars.hinfo_rfc (octs bytes s (e - s)) (spec bytes) s
      ((spec bytes).drop e) hm cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩
      (Array.repeat 16384#usize 0#u8) (Array.repeat 128#usize (0#u16, 0#u8)) false []
      (by rw [hlen]; omega) (by rw [hoff, hlen]; omega)
    rw [DnsChars.new_chars 13#u16 cls _ _ (Or.inr rfl)] at hnew
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hnew
    subst hnew
    have hd13 : Dns.rdataFormat (13#u16 : U16).val cls.val = Dns.rdataFormat 13 cls.val := rfl
    rw [hd13] at hd
    rw [hsum] at hiff
    have hfin := hiff.mpr ⟨_, hd⟩
    have hf' : List.foldlM DnsChars.step
        (.Characters 0#u8 0#usize (decide ((13#u16 : U16) = 13#u16)),
          Array.repeat 16384#usize 0#u8, Array.repeat 128#usize (0#u16, 0#u8),
          (⟨BitVec.ofNat _ s⟩ : Usize))
        (octs bytes s (e - s)) = ok st := by
      rw [DnsChars.step_eq_fun]; exact hf
    exact walk_core bytes s e _ hse he hmax _ _ st hf' hfin

end DnsEncWalk
