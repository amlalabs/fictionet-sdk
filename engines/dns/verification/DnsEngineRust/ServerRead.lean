import DnsEngineRust.OptRead
import DnsEngineRust.Reply

/-! # What a server reads of a decoded query (step 4, `qr = false`)

The spec's `Receive` constructors for a query (`error`, `question`,
`busy`, `serverOversize`, `busyUdpDrop`) test two things of the message
before any zone is read: `immediateError` (the RCODE returned at once,
RFC 1035 section 4.1.1, RFC 6891 sections 6.1.1 and 6.1.3, RFC 9619
section 4) and `serverSizeOk` (RFC 1035 section 4.2.1, RFC 6891 section
6.2.4, RFC 7766 section 8). On a message that fits (`MessageFits`):

* `immediate_error_spec`: `Message::immediate_error` is `immediateError`
  of the decoded message, in the spec's order of precedence;
* `server_size_ok_spec`: `Dns::server_size_ok` is `serverSizeOk` of the
  related configuration.

Their parts: `opts_up_to_two_spec` (the OPT rows of the additional
section, counted up to two, against `Dns.optCount`),
`other_version_spec` (OPT's version, through `opt_ttl_spec`) and
`last_question_type_spec` (QTYPE of the one question). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.NameReads

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

/-- An additional entry counts 1 toward `Dns.optCount` when it is OPT. -/
def optOne : Dns.AdditionalRecord → Nat
  | .opt _ => 1
  | .rr _ => 0

theorem optCount_cons (x : Dns.AdditionalRecord) (xs : List Dns.AdditionalRecord) :
    Dns.optCount (x :: xs) = optOne x + Dns.optCount xs := by
  cases x with
  | rr r => simp [Dns.optCount, optOne, List.filter_cons]
  | opt o =>
    simp [Dns.optCount, optOne, List.filter_cons]
    omega

/-- The count from additional row `k` on, up to two, starting from `seen`
OPT rows already met (at most one). -/
theorem opts_up_to_two_loop_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    ∀ n (k : Nat) (at' end' : Usize) (seen : U8), dm.additional.length - k = n →
      k ≤ dm.additional.length → seen.val ≤ 1 →
      at'.val = dm.answer.length + dm.authority.length + k →
      end'.val = dm.answer.length + dm.authority.length + dm.additional.length →
      ∃ v : U8, message.Message.opts_up_to_two_loop m.records at' end' seen = ok v ∧
        v.val = min 2 (seen.val + Dns.optCount (dm.additional.drop k)) := by
  intro n
  induction n with
  | zero =>
    intro k at' end' seen hn hk hs hat hend
    have hk' : k = dm.additional.length := by omega
    rw [message.Message.opts_up_to_two_loop]
    have : ¬ at' < end' := by scalar_tac
    simp only [this, ite_false]
    refine ⟨seen, rfl, ?_⟩
    subst hk'
    simp only [List.drop_length]
    rw [show Dns.optCount [] = 0 from rfl]
    omega
  | succ n ih =>
    intro k at' end' seen hn hk hs hat hend
    have hkl : k < dm.additional.length := by omega
    have hlt : at' < end' := by scalar_tac
    obtain ⟨a1, ha1, ha1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨bytes, r, -, hr, hkind, -, -⟩ := additional_row h k hkl
    obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp hr
    have hRlen := m.records.length_eq
    rw [message.Message.opts_up_to_two_loop]
    have hltR : at' < R := by scalar_tac
    simp only [hlt, hltR, ite_true]
    obtain ⟨row, hrow, hrowv⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec m.records at' (by simp only [Array.length]; omega))
    have hrr : row = r := by
      rw [hrowv, ← hget]
      simp only [hat]
    subst hrr
    simp only [hrow, bind_ok]
    rw [List.drop_eq_getElem_cons hkl, optCount_cons]
    by_cases h41 : row.kind = 41#u16
    · have hk41 : row.kind.val = Dns.RRType.opt := by
        rw [h41]
        rfl
      obtain ⟨o, ho⟩ := hkind.mp hk41
      have hone : optOne dm.additional[k] = 1 := by rw [ho]; rfl
      simp only [h41, ite_true]
      by_cases h1 : seen = 1#u8
      · simp only [h1, ite_true]
        refine ⟨2#u8, rfl, ?_⟩
        rw [hone]
        simp
        omega
      · simp only [h1, ite_false]
        have hs0 : seen.val = 0 := by
          have : seen.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          omega
        simp only [ha1, bind_ok]
        obtain ⟨v, hv, hvv⟩ := ih (k + 1) a1 end' 1#u8 (by omega) (by omega) (by decide)
          (by simp at ha1v; omega) hend
        refine ⟨v, hv, ?_⟩
        rw [hvv, hone, hs0]
        simp
    · have hk41 : row.kind.val ≠ Dns.RRType.opt := by
        intro he
        apply h41
        apply UScalar.eq_of_val_eq
        rw [he]
        rfl
      have hzero : optOne dm.additional[k] = 0 := by
        cases hx : dm.additional[k] with
        | opt o => exact absurd (hkind.mpr ⟨o, hx⟩) hk41
        | rr _ => rfl
      simp only [h41, ite_false, ha1, bind_ok]
      obtain ⟨v, hv, hvv⟩ := ih (k + 1) a1 end' seen (by omega) (by omega) hs
        (by simp at ha1v; omega) hend
      refine ⟨v, hv, ?_⟩
      rw [hvv, hzero, Nat.zero_add]

/-- The OPT rows of the additional section, counted up to two, are the
decoded message's (RFC 6891 section 6.1.1: a second one is a format
error). -/
theorem opts_up_to_two_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    ∃ v : U8, message.Message.opts_up_to_two inst m = ok v ∧
      v.val = min 2 (Dns.optCount dm.additional) := by
  have h' := h
  obtain ⟨bytes, -, -, -, -, -, hna, hns, hnr, -⟩ := h'
  unfold message.Message.opts_up_to_two
  simp only [lift, bind_ok]
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := UScalar.cast .Usize m.answers) (y := UScalar.cast .Usize m.authorities)
      (by rw [cast_u16_usize, cast_u16_usize]; scalar_tac))
  simp only [hi, bind_ok]
  obtain ⟨e, he, hev⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := i) (y := UScalar.cast .Usize m.additionals)
      (by rw [hiv, cast_u16_usize, cast_u16_usize, cast_u16_usize]; scalar_tac))
  simp only [he, bind_ok]
  rw [cast_u16_usize, cast_u16_usize] at hiv
  rw [cast_u16_usize] at hev
  obtain ⟨v, hv, hvv⟩ := opts_up_to_two_loop_spec h _ 0 i e 0#u8 rfl (Nat.zero_le _)
    (by decide) (by omega) (by omega)
  refine ⟨v, hv, ?_⟩
  rw [hvv, List.drop_zero]
  simp

/-- `other_version` is whether the decoded message's OPT names a version
other than 0 (RFC 6891 section 6.1.3). -/
theorem other_version_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    message.Message.other_version inst m = ok (dm.opt?.any fun o => o.version.val != 0) := by
  obtain ⟨v, hv, hs, hext⟩ := opt_ttl_spec h
  unfold message.Message.other_version
  simp only [hv, bind_ok]
  cases v with
  | none =>
    cases ho : dm.opt? with
    | some o => simp [ho] at hs
    | none => rfl
  | some ttl =>
    cases ho : dm.opt? with
    | none => simp [ho] at hs
    | some o =>
      have hx := (hext ttl o rfl ho).2
      obtain ⟨s, hs', hsv, -⟩ := TableProofs.ok_of_spec
        (UScalar.ShiftRight_IScalar_spec ttl 16#i32 (by decide) (by decide))
      have hsv' : s.val = ttl.val / 2 ^ 16 := by
        rw [hsv, Nat.shiftRight_eq_div_pow]
        rfl
      simp only [hs', bind_ok, lift]
      have hand : (s &&& 255#u32).val = ttl.val / 2 ^ 16 % 2 ^ 8 := by
        rw [UScalar.val_and, hsv', show (255#u32).val = 2 ^ 8 - 1 by rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      simp only [Option.any_some]
      by_cases hz : o.version.val = 0
      · have : (s &&& 255#u32) = 0#u32 := UScalar.eq_of_val_eq (by rw [hand, ← hx, hz]; rfl)
        simp [this, hz]
      · have : (s &&& 255#u32) ≠ 0#u32 := fun e => hz (by
          rw [hx, ← hand, e]
          rfl)
        have h1 : (s &&& 255#u32 != 0#u32) = true := by simpa using this
        have h2 : (o.version.val != 0) = true := by simpa using hz
        rw [h1, h2]

/-- With one question, `last_question_type` is its QTYPE (RFC 1035
section 4.1.2). -/
theorem last_question_type_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size)
    {q : Dns.Question} (hq : dm.question = [q]) :
    ∃ t : U16, message.Message.last_question_type inst m = ok t ∧ t.val = q.qtype.val := by
  obtain ⟨bytes, hb, hlen, hmax, -, hat12, -, -, -, p1, p2, p3, an, ns, ar, hqs, hend, -⟩ := h
  rw [hq] at hqs
  obtain ⟨f, hname, hf4, hqt, hqc, hrest⟩ := hqs
  simp only [QuestionsAt] at hrest
  have hfb := hname.2.bounds
  have hbl : (octetsView bytes).length = bytes.length := octetsView_length' bytes
  have hendv : (UScalar.cast .Usize m.question_end).val = f + 4 := by
    rw [cast_u16_usize, hend, hrest]
  unfold message.Message.last_question_type
  have hge : ¬ UScalar.cast .Usize m.question_end < 4#usize := by scalar_tac
  simp only [lift, bind_ok, hge, ↓reduceIte, hb]
  obtain ⟨e4, he4, he4v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := UScalar.cast .Usize m.question_end) (y := 4#usize) (by scalar_tac))
  obtain ⟨t, ht, htv⟩ := be16_spec bytes e4 (by scalar_tac)
  simp only [he4, ht, bind_ok]
  have he4' : e4.val = f := by simp at he4v; omega
  refine ⟨t, rfl, ?_⟩
  rw [hqt, htv, he4', bits_val_of_lt (be16_lt _ _), be16_eq (by omega)]

theorem u8_eq_zero_iff (x : U8) : x = 0#u8 ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

theorem u16_eq_iff' (x : U16) (n : Nat) (hn : n < 2 ^ 16) :
    x = (U16.ofNatCore n (by simpa using hn)) ↔ x.val = n :=
  ⟨fun h => by rw [h, U16.ofNatCore_val_eq], fun h => UScalar.eq_of_val_eq (by
    rw [h, U16.ofNatCore_val_eq])⟩

/-- `immediate_error` is `immediateError` of the decoded message: the same
RCODE in the same order of precedence, or none for a query to answer. -/
theorem immediate_error_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    ∃ v : Option U16, message.Message.immediate_error inst m = ok v ∧
      v.map (·.val) = DnsEngine.immediateError dm := by
  have h' := h
  obtain ⟨bytes, hb, -, -, hd, -⟩ := h'
  obtain ⟨c, hc, hcv⟩ := opts_up_to_two_spec h
  obtain ⟨op, hop, hopv⟩ := opcode_spec inst m hb
  rw [← decodeWith_header hd] at hopv
  obtain ⟨qc, hqc, hqcv⟩ := question_count_spec h
  have hver := other_version_spec h
  unfold message.Message.immediate_error DnsEngine.immediateError
  simp only [hc, bind_ok]
  by_cases h2 : Dns.optCount dm.additional > 1
  · have hgt : c > 1#u8 := by scalar_tac
    simp only [hgt, ↓reduceIte, h2]
    exact ⟨_, rfl, rfl⟩
  have hgt : ¬ c > 1#u8 := by scalar_tac
  simp only [hgt, ↓reduceIte, h2, hop, hqc, bind_ok]
  have hop0 : (op = 0#u8) ↔ dm.header.opcode.val = 0 := by rw [u8_eq_zero_iff, hopv]
  have hqc1 : (qc > 1#u16) ↔ 1 < dm.question.length := by
    rw [← hqcv]
    constructor <;> intro x <;> scalar_tac
  by_cases hmany : dm.header.opcode.val = 0 ∧ 1 < dm.question.length
  · have : ((decide (op = 0#u8)) && (decide (qc > 1#u16))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hop0, hqc1]
      exact hmany
    simp only [this, ↓reduceIte, hmany, and_self]
    exact ⟨_, rfl, rfl⟩
  have : ((decide (op = 0#u8)) && (decide (qc > 1#u16))) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, hop0, hqc1]
    tauto
  simp only [this, Bool.false_eq_true, ↓reduceIte, hmany, hver, bind_ok]
  by_cases hv : (dm.opt?.any fun o => o.version.val != 0) = true
  · simp only [hv, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  simp only [Bool.not_eq_true] at hv
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  by_cases hopn : dm.header.opcode.val = 0
  · have hne : ¬ (op != 0#u8) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      exact hop0.mpr hopn
    simp only [hne, ↓reduceIte, hopn, bne_self_eq_false, Bool.false_eq_true]
    by_cases hone : dm.question.length = 1
    · have hqe : ¬ (qc != 1#u16) = true := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not]
        exact UScalar.eq_of_val_eq (by rw [hqcv, hone]; rfl)
      simp only [hqe, ↓reduceIte, hone, bne_self_eq_false, Bool.false_eq_true]
      obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hone
      obtain ⟨t, ht, htv⟩ := last_question_type_spec h hq
      simp only [ht, bind_ok, hq, List.any_cons, List.any_nil, Bool.or_false]
      have h251 : (t = 251#u16) ↔ q.qtype.val = 251 :=
        ⟨fun e => by rw [← htv, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [htv, e]; rfl)⟩
      have h252 : (t = 252#u16) ↔ q.qtype.val = 252 :=
        ⟨fun e => by rw [← htv, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [htv, e]; rfl)⟩
      by_cases hx : q.qtype.val = 251 ∨ q.qtype.val = 252
      · have : ((decide (t = 251#u16)) || (decide (t = 252#u16))) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, h251, h252]
          exact hx
        have hs : (q.qtype.val == 251 || q.qtype.val == 252) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]
          exact hx
        simp only [this, ↓reduceIte, hs]
        exact ⟨_, rfl, rfl⟩
      · have : ((decide (t = 251#u16)) || (decide (t = 252#u16))) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, h251, h252]
          omega
        have hs : (q.qtype.val == 251 || q.qtype.val == 252) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          omega
        simp only [this, Bool.false_eq_true, ↓reduceIte, hs]
        exact ⟨_, rfl, rfl⟩
    · have hqe : (qc != 1#u16) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro e
        apply hone
        rw [← hqcv, e]
        rfl
      have hs : (dm.question.length != 1) = true := by
        simp only [bne_iff_ne, ne_eq]
        exact hone
      simp only [hqe, ↓reduceIte, hs]
      exact ⟨_, rfl, rfl⟩
  · have hne : (op != 0#u8) = true := by
      simp only [bne_iff_ne, ne_eq]
      exact fun e => hopn (hop0.mp e)
    have hs : (dm.header.opcode.val != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      exact hopn
    simp only [hne, ↓reduceIte, hs]
    exact ⟨_, rfl, rfl⟩

/-- `server_size_ok` is the spec's `serverSizeOk` for the configuration the
engine's agrees with: the receive size is the configuration's. -/
theorem server_size_ok_spec {B : Type} [ob : message.Octets B] {L S A C Q P X R : Usize}
    {cfg : DnsEngine.Config} (st : Dns B L S A C Q P X)
    (hudp : st.config.udp_receive.val = cfg.udpReceive.val) (route : Route)
    {m : message.Message B R} {dm : Dns.Message} {n : Nat} (h : MessageFits ob m dm n)
    (size : Usize) :
    server.Dns.server_size_ok ob st route m size =
      ok (DnsEngine.serverSizeOk cfg (routeView route) dm size.val) := by
  unfold server.Dns.server_size_ok
  cases route with
  | Tcp key =>
    simp only [routeView, DnsEngine.serverSizeOk]
    congr 1
  | Udp l r =>
    simp only [routeView, DnsEngine.serverSizeOk, has_opt_spec h, bind_ok]
    cases ho : dm.opt?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
    · simp only [↓reduceIte, lift, bind_ok]
      congr 1
      simp only [decide_eq_decide]
      have hc : (UScalar.cast .Usize st.config.udp_receive).val = cfg.udpReceive.val := by
        rw [cast_u16_usize, hudp]
      constructor <;> intro x <;> scalar_tac

end DnsEngineRust

#print axioms DnsEngineRust.opts_up_to_two_spec
#print axioms DnsEngineRust.other_version_spec
#print axioms DnsEngineRust.last_question_type_spec
#print axioms DnsEngineRust.immediate_error_spec
#print axioms DnsEngineRust.server_size_ok_spec
