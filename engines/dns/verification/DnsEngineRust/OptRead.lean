import DnsEngineRust.MessageFits

/-! # OPT and the full RCODE of a received message (step 4)

`classify` (`DnsEngineSpec.lean`) reads whether a reply carries OPT
(`Message.opt?`) and its 12-bit RCODE (`Message.rcode`, RFC 6891 section
6.1.3). On a message that fits (`MessageFits`), the Rust scans the
additional rows for TYPE 41 (`opt_ttl`); `has_opt_spec` and
`full_rcode_spec` say that the scan and the RCODE are the decoded
message's. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.NameReads

namespace DnsEngineRust

/-- The OPT pseudo-record of an additional entry. -/
def isOpt : Dns.AdditionalRecord → Option Dns.Opt
  | .opt o => some o
  | .rr _ => none

theorem opt?_eq (dm : Dns.Message) : dm.opt? = dm.additional.findSome? isOpt := by
  unfold Dns.Message.opt?
  congr 1

/-- The Rust result of the scan, `v`, against the spec's OPT: one is
present exactly when the other is, the extended RCODE is the high octet of
the TTL the scan returns, and the version is the next octet. -/
def OptTtl (v : Option U32) (o? : Option Dns.Opt) : Prop :=
  v.isSome = o?.isSome ∧
    ∀ ttl o, v = some ttl → o? = some o → o.extendedRcode.val = ttl.val / 2 ^ 24 ∧
      o.version.val = ttl.val / 2 ^ 16 % 2 ^ 8

theorem decodeWith_header {opq : Bool} {msg : Dns.Bytes} {m : Dns.Message}
    (h : Dns.decodeWith opq msg = .ok m) : m.header = Dns.decodeHeader msg := by
  simp only [Dns.decodeWith, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (simp only [Except.ok.injEq] at h; subst h; rfl) | cases h

/-- The scan from additional row `k` on is the spec's search for OPT from
additional entry `k` on. -/
theorem opt_ttl_loop_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    ∀ n (k : Nat) (at' end' : Usize), dm.additional.length - k = n →
      k ≤ dm.additional.length →
      at'.val = dm.answer.length + dm.authority.length + k →
      end'.val = dm.answer.length + dm.authority.length + dm.additional.length →
      ∃ v, message.Message.opt_ttl_loop m.records at' end' = ok v ∧
        OptTtl v ((dm.additional.drop k).findSome? isOpt) := by
  intro n
  induction n with
  | zero =>
    intro k at' end' hn hk hat hend
    have hk' : k = dm.additional.length := by omega
    rw [message.Message.opt_ttl_loop]
    have : ¬ at' < end' := by scalar_tac
    simp only [this, ite_false]
    refine ⟨none, rfl, ?_⟩
    subst hk'
    simp [OptTtl]
  | succ n ih =>
    intro k at' end' hn hk hat hend
    have hkl : k < dm.additional.length := by omega
    have hlt : at' < end' := by scalar_tac
    obtain ⟨a1, ha1, ha1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨bytes, r, -, hr, hkind, hext, -⟩ := additional_row h k hkl
    obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp hr
    have hRlen := m.records.length_eq
    rw [message.Message.opt_ttl_loop]
    have hltR : at' < R := by scalar_tac
    simp only [hlt, hltR, ite_true]
    obtain ⟨row, hrow, hrowv⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec m.records at' (by simp only [Array.length]; omega))
    have hrr : row = r := by
      rw [hrowv, ← hget]
      simp only [hat]
    subst hrr
    simp only [hrow, bind_ok]
    rw [List.drop_eq_getElem_cons hkl, List.findSome?_cons]
    by_cases h41 : row.kind = 41#u16
    · have hk41 : row.kind.val = Dns.RRType.opt := by
        rw [h41]
        rfl
      obtain ⟨o, ho⟩ := hkind.mp hk41
      simp only [h41, ite_true]
      simp only [ho, isOpt]
      refine ⟨_, rfl, rfl, ?_⟩
      intro ttl o' h1 h2
      cases h1
      cases h2
      exact hext o ho
    · have hk41 : row.kind.val ≠ Dns.RRType.opt := by
        intro he
        apply h41
        apply UScalar.eq_of_val_eq
        rw [he]
        rfl
      have hnot : isOpt dm.additional[k] = none := by
        cases hx : dm.additional[k] with
        | opt o => exact absurd (hkind.mpr ⟨o, hx⟩) hk41
        | rr _ => rfl
      simp only [h41, ite_false]
      rw [hnot]
      simp only [ha1, bind_ok]
      exact ih (k + 1) a1 end' (by omega) (by omega) (by simp at ha1v; omega) hend

/-- The scan is the spec's search for OPT. -/
theorem opt_ttl_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    ∃ v, message.Message.opt_ttl inst m = ok v ∧ OptTtl v dm.opt? := by
  have h' := h
  obtain ⟨bytes, -, -, -, -, -, hna, hns, hnr, -⟩ := h'
  unfold message.Message.opt_ttl
  simp only [lift, bind_ok]
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := UScalar.cast .Usize m.answers) (y := UScalar.cast .Usize m.authorities)
      (by rw [cast_u16_usize, cast_u16_usize]; scalar_tac))
  simp only [hi, bind_ok]
  obtain ⟨e, he, hev⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := i) (y := UScalar.cast .Usize m.additionals)
      (by rw [hiv, cast_u16_usize, cast_u16_usize, cast_u16_usize]; scalar_tac))
  simp only [he, bind_ok]
  rw [opt?_eq, ← List.drop_zero (l := dm.additional)]
  rw [cast_u16_usize, cast_u16_usize] at hiv
  rw [cast_u16_usize] at hev
  exact opt_ttl_loop_spec h _ 0 i e rfl (Nat.zero_le _) (by omega) (by omega)

/-- `has_opt` is whether the decoded message carries OPT (RFC 6891
section 6.1.1). -/
theorem has_opt_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    message.Message.has_opt inst m = ok dm.opt?.isSome := by
  obtain ⟨v, hv, hs, -⟩ := opt_ttl_spec h
  unfold message.Message.has_opt
  simp only [hv, bind_ok]
  cases v <;> simp_all [core.option.Option.is_some]

/-- `full_rcode` is the decoded message's 12-bit RCODE (RFC 6891 section
6.1.3). -/
theorem full_rcode_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    ∃ x : U16, message.Message.full_rcode inst m = ok x ∧ x.val = dm.rcode := by
  have h' := h
  obtain ⟨bytes, hb, -, -, hd, -⟩ := h'
  obtain ⟨r, hr, hrv⟩ := rcode_spec inst m hb
  rw [← decodeWith_header hd] at hrv
  obtain ⟨v, hv, hs, hext⟩ := opt_ttl_spec h
  have hr16 : r.val < 16 := by
    rw [hrv]
    exact dm.header.rcode.isLt
  have hlow : (UScalar.cast .U16 r).val = r.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  unfold message.Message.full_rcode
  simp only [hr, hv, lift, bind_ok]
  cases v with
  | none =>
    cases ho : dm.opt? with
    | some o => simp [ho] at hs
    | none =>
      refine ⟨_, rfl, ?_⟩
      rw [hlow, hrv, Dns.Message.rcode, ho]
  | some ttl =>
    cases ho : dm.opt? with
    | none => simp [ho] at hs
    | some o =>
      have hx := (hext ttl o rfl ho).1
      obtain ⟨s, hs', hsv, -⟩ := TableProofs.ok_of_spec
        (UScalar.ShiftRight_IScalar_spec ttl 24#i32 (by decide) (by decide))
      have hsv' : s.val = ttl.val / 2 ^ 24 := by
        rw [hsv, Nat.shiftRight_eq_div_pow]
        rfl
      have hs256 : s.val < 256 := by
        have : ttl.val < 2 ^ 32 := by scalar_tac
        omega
      have hc : (UScalar.cast .U16 s).val = s.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      obtain ⟨p, hp, hpv⟩ := TableProofs.ok_of_spec
        (U16.mul_spec (x := UScalar.cast .U16 s) (y := 16#u16) (by rw [hc]; scalar_tac))
      obtain ⟨q, hq, hqv⟩ := TableProofs.ok_of_spec
        (U16.add_spec (x := p) (y := UScalar.cast .U16 r) (by rw [hpv, hc, hlow]; scalar_tac))
      simp only [hs', hp, hq, bind_ok]
      refine ⟨q, rfl, ?_⟩
      rw [hqv, hpv, hc, hlow, hsv', hrv, Dns.Message.rcode, ho]
      simp [hx]

end DnsEngineRust

#print axioms DnsEngineRust.opt_ttl_spec
#print axioms DnsEngineRust.has_opt_spec
#print axioms DnsEngineRust.full_rcode_spec
