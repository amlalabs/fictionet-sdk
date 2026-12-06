import FictionetEngineDns
import DnsEngine.Lemmas.Resolver.ReplyLookup
import Dns.Facts.ProtoSpec
import DnsEngine.Record.Notation

/-! # What a reply's header decides: `reply::classify_header`, read against `rfc/dns`

The engine reads a reply through `message::Message`: the header octets, and
the record rows the decoder found. `msgView` below (a hypothesis of each
theorem, spelled out) says the rows of the additional section are the decoded
message's: as many, OPT (TYPE 41) exactly where the decoded message has its
OPT records, and the high octet of an OPT row's TTL is that record's extended
RCODE (RFC 6891 6.1.3).

* `truncated_spec`, `rcode_spec`: TC and the header RCODE as `Dns.decodeHeader`
  reads them (RFC 1035 4.1.1);
* `opt_ttl_spec`, `has_opt_spec`, `full_rcode_spec`: OPT is present exactly
  when `Dns.Message.opt?` finds one, and the 12-bit RCODE is `Dns.Message.rcode`
  (RFC 6891 6.1.3);
* `classify_header_spec`: the decision, as a function of TC, the channel the
  reply came on, `Dns.Message.rcode`, OPT and the lookup's EDNS mode. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineTakeReplyHeader

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {B : Type} {S A R : Std.Usize}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- TC, as `Dns.decodeHeader` reads it: bit 1 of octet 2. -/
theorem truncated_spec (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    message.Message.truncated octInst msg = ok r.header.tc := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  set b2 := bytes.val[2]'h2lt with hb2
  have htc : r.header.tc = ((b2.val / 2) % 2 == 1) := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.octet, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem h2lt, b2]
  obtain ⟨sh, hshr, hshv0, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := b2) (y := 1#i32) (by decide) (by decide))
  have hshv : sh.val = b2.val / 2 := by
    simpa [Nat.shiftRight_eq_div_pow] using hshv0
  have hand : (sh &&& 1#u8).val = (b2.val / 2) % 2 := by
    rw [UScalar.val_and, show (1#u8).val = 1 from rfl, hshv, Nat.and_one_is_mod]
  have hoct2 : message.octet bytes 2#usize = ok (bytes.val[2]'h2lt) :=
    DnsEffect.Message.octet_of_lt (by change 2 < bytes.val.length; exact h2lt)
  unfold message.Message.truncated
  simp only [hoct, bind_ok, bind_tc_ok, hoct2, ← hb2,
    hshr, lift]
  rw [htc]
  rcases Nat.mod_two_eq_zero_or_one (b2.val / 2) with h | h
  · have hne : ¬ (sh &&& 1#u8 = 1#u8) := fun he => by
      have := congrArg UScalar.val he
      rw [hand, h] at this
      simp at this
    simp [hne, h]
  · have he : sh &&& 1#u8 = 1#u8 := UScalar.eq_of_val_eq (by rw [hand, h]; rfl)
    simp [he, h]

/-- The header RCODE, as `Dns.decodeHeader` reads it: the low four bits of
octet 3. -/
theorem rcode_spec (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    ∃ x, message.Message.rcode octInst msg = ok x ∧ x.val = r.header.rcode.val := by
  have h3lt : 3 < bytes.val.length := by change 3 < bytes.length; omega
  set b3 := bytes.val[3]'h3lt with hb3
  have hoct3 : message.octet bytes 3#usize = ok b3 := by
    unfold message.octet
    have hlt : 3#usize < Slice.len bytes := by scalar_tac
    simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using h3lt), b3]
  have hrc : r.header.rcode.val = b3.val % 16 := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.bits, Dns.octet, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem h3lt, b3]
  refine ⟨b3 &&& 15#u8, ?_, ?_⟩
  · unfold message.Message.rcode
    simp only [hoct, bind_ok, bind_tc_ok, hoct3]
  · rw [UScalar.val_and, show (15#u8).val = 15 from rfl, hrc]
    have h := Nat.and_two_pow_sub_one_eq_mod b3.val 4
    simpa using h

/-- What `Dns.Message.opt?` reads from one additional record. -/
def optOf : Dns.AdditionalRecord → Option Dns.Opt
  | .opt o => some o
  | .rr _ => none

theorem opt_eq (m : Dns.Message) : m.opt? = m.additional.findSome? optOf := by
  unfold Dns.Message.opt?
  congr 1

/-- `opt_ttl`'s walk over the additional rows from position `base + k`. -/
theorem opt_ttl_loop_spec (records : Array message.Record R) (base : Nat)
    (adds : List Dns.AdditionalRecord) (hfit : base + adds.length ≤ R.val)
    (hrows : ∀ (k : Nat) (row : message.Record), k < adds.length →
      records.val[base + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, adds[k]? = some (.opt o)) ∧
      (∀ o, adds[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val)) :
    ∀ (n k : Nat) (at_ end_ : Std.Usize), at_.val = base + k →
      end_.val = base + adds.length → adds.length - k = n → k ≤ adds.length →
      ∃ res, message.Message.opt_ttl_loop records at_ end_ = ok res ∧
        (res = none ↔ (adds.drop k).findSome? optOf = none) ∧
        (∀ ttl o, res = some ttl → (adds.drop k).findSome? optOf = some o →
          ttl.val / 2 ^ 24 = o.extendedRcode.val) := by
  intro n
  induction n with
  | zero =>
    intro k at_ end_ hat hend hn hk
    have hkl : k = adds.length := by omega
    have hge : ¬ (at_ < end_) := by scalar_tac
    refine ⟨none, by unfold message.Message.opt_ttl_loop; simp [hge], ?_, ?_⟩
    · simp [hkl]
    · intro ttl o h; cases h
  | succ n ih =>
    intro k at_ end_ hat hend hn hk
    have hkl : k < adds.length := by omega
    have hlt : at_ < end_ := by scalar_tac
    have hltR : at_ < R := by scalar_tac
    have hrl : at_.val < records.val.length := by rw [records.property]; scalar_tac
    set row := records.val[at_.val]'hrl with hrow_def
    have hrow : records.val[base + k]? = some row := by
      rw [← hat]; exact List.getElem?_eq_getElem hrl
    have hidx : Array.index_usize records at_ = ok row := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hrl, row]
    obtain ⟨hkind, httl⟩ := hrows k row hkl hrow
    have hdrop : adds.drop k = adds[k] :: adds.drop (k + 1) := List.drop_eq_getElem_cons hkl
    obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
    by_cases h41 : row.kind = 41#u16
    · have hkv : row.kind.val = 41 := by rw [h41]; rfl
      obtain ⟨o, ho⟩ := hkind.mp hkv
      have hko : adds[k] = .opt o := by
        rw [List.getElem?_eq_getElem hkl] at ho; exact Option.some.inj ho
      refine ⟨some row.ttl, ?_, ?_, ?_⟩
      · unfold message.Message.opt_ttl_loop
        simp [hlt, hltR, hidx, h41]
      · rw [hdrop, hko]; simp [List.findSome?_cons, optOf]
      · intro ttl o' h1 h2
        rw [hdrop, hko] at h2
        simp [List.findSome?_cons, optOf] at h1 h2
        rw [← h1, ← h2]
        exact httl o ho
    · have hkv : row.kind.val ≠ 41 := fun h => h41 (UScalar.eq_of_val_eq h)
      have hrr : optOf adds[k] = none := by
        cases hx : adds[k] with
        | opt o =>
          exfalso; apply hkv; apply hkind.mpr
          exact ⟨o, by rw [List.getElem?_eq_getElem hkl, hx]⟩
        | rr x => rfl
      obtain ⟨res, hres, h1, h2⟩ := ih (k + 1) at1 end_ (by simp at hat1v; omega) hend
        (by omega) (by omega)
      refine ⟨res, ?_, ?_, ?_⟩
      · unfold message.Message.opt_ttl_loop
        simp [hlt, hltR, hidx, h41, hat1, hres]
      · rw [hdrop, List.findSome?_cons, hrr]; exact h1
      · intro ttl o hr hf
        rw [hdrop, List.findSome?_cons, hrr] at hf
        exact h2 ttl o hr hf

/-- `opt_ttl` finds OPT exactly when the decoded message has one, and its
TTL's high octet is that OPT's extended RCODE. -/
theorem opt_ttl_spec (octInst : message.Octets B)
    (msg : message.Message B R) (r : Dns.Message)
    (hfit : msg.answers.val + msg.authorities.val + r.additional.length ≤ R.val)
    (hadds : msg.additionals.val = r.additional.length)
    (hrows : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, r.additional[k]? = some (.opt o)) ∧
      (∀ o, r.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val)) :
    ∃ res, message.Message.opt_ttl octInst msg = ok res ∧
      (res = none ↔ r.opt? = none) ∧
      (∀ ttl o, res = some ttl → r.opt? = some o → ttl.val / 2 ^ 24 = o.extendedRcode.val) := by
  have hR : R.val ≤ Usize.max := by scalar_tac
  have ha : (UScalar.cast .Usize msg.answers).val = msg.answers.val := by scalar_tac
  have hu : (UScalar.cast .Usize msg.authorities).val = msg.authorities.val := by scalar_tac
  have hd : (UScalar.cast .Usize msg.additionals).val = msg.additionals.val := by scalar_tac
  obtain ⟨at_, hat, hatv⟩ := usize_add_ok (UScalar.cast .Usize msg.answers)
    (UScalar.cast .Usize msg.authorities) (by rw [ha, hu]; omega)
  obtain ⟨end_, hend, hendv⟩ := usize_add_ok at_ (UScalar.cast .Usize msg.additionals)
    (by rw [hatv, ha, hu, hd]; omega)
  obtain ⟨res, hres, h1, h2⟩ := opt_ttl_loop_spec msg.records
    (msg.answers.val + msg.authorities.val) r.additional hfit hrows
    r.additional.length 0 at_ end_ (by rw [hatv, ha, hu]; rfl) (by rw [hendv, hatv, ha, hu, hd, hadds])
    (by simp) (by simp)
  refine ⟨res, ?_, ?_, ?_⟩
  · unfold message.Message.opt_ttl
    simp only [lift, bind_ok, bind_tc_ok, hat, hend, hres]
  · rw [opt_eq]; simpa using h1
  · intro ttl o hr ho
    rw [opt_eq] at ho
    exact h2 ttl o hr (by simpa using ho)

/-- The view of the decoded message `r` the engine's reads rely on: the
additional rows are `r`'s additional records, OPT where `r` has OPT. -/
theorem has_opt_spec (octInst : message.Octets B)
    (msg : message.Message B R) (r : Dns.Message)
    (hfit : msg.answers.val + msg.authorities.val + r.additional.length ≤ R.val)
    (hadds : msg.additionals.val = r.additional.length)
    (hrows : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, r.additional[k]? = some (.opt o)) ∧
      (∀ o, r.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val)) :
    message.Message.has_opt octInst msg = ok r.opt?.isSome := by
  obtain ⟨res, hres, h1, -⟩ := opt_ttl_spec octInst msg r hfit hadds hrows
  unfold message.Message.has_opt
  simp only [hres, bind_ok, bind_tc_ok]
  cases hr : res with
  | none =>
    have : r.opt? = none := h1.mp hr
    simp [this, core.option.Option.is_some]
  | some t =>
    have : r.opt? ≠ none := fun h => by rw [h1.mpr h] at hr; cases hr
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp this
    simp [ho, core.option.Option.is_some]

/-- The 12-bit RCODE the engine reads is `Dns.Message.rcode` (RFC 6891 6.1.3). -/
theorem full_rcode_spec (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hfit : msg.answers.val + msg.authorities.val + r.additional.length ≤ R.val)
    (hadds : msg.additionals.val = r.additional.length)
    (hrows : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, r.additional[k]? = some (.opt o)) ∧
      (∀ o, r.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val)) :
    ∃ rc, message.Message.full_rcode octInst msg = ok rc ∧ rc.val = r.rcode := by
  obtain ⟨x, hx, hxv⟩ := rcode_spec octInst msg bytes r hoct hlen hdec
  obtain ⟨res, hres, h1, h2⟩ := opt_ttl_spec octInst msg r hfit hadds hrows
  have hx16 : x.val < 16 := by rw [hxv]; exact r.header.rcode.isLt
  have hlow : (UScalar.cast .U16 x).val = x.val := by scalar_tac
  unfold message.Message.full_rcode
  cases hr : res with
  | none =>
    have hn : r.opt? = none := h1.mp hr
    refine ⟨UScalar.cast .U16 x, ?_, ?_⟩
    · simp only [hx, lift, bind_ok, bind_tc_ok, hres, hr]
    · rw [hlow, hxv]; unfold Dns.Message.rcode; rw [hn]
  | some ttl =>
    have hne : r.opt? ≠ none := fun h => by rw [h1.mpr h] at hr; cases hr
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hne
    have hhi := h2 ttl o hr ho
    obtain ⟨sh, hsh, hshv0, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec (x := ttl) (y := 24#i32) (by decide) (by decide))
    have hshv : sh.val = ttl.val / 2 ^ 24 := by
      simpa [Nat.shiftRight_eq_div_pow] using hshv0
    have hsh256 : sh.val < 256 := by rw [hshv, hhi]; exact o.extendedRcode.isLt
    have hc16 : (UScalar.cast .U16 sh).val = sh.val := by scalar_tac
    obtain ⟨m, hm, hmv⟩ := ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .U16 sh) (y := 16#u16) (by scalar_tac))
    obtain ⟨s, hs, hsv⟩ := ok_of_spec
      (UScalar.add_spec (x := m) (y := UScalar.cast .U16 x) (by scalar_tac))
    refine ⟨s, ?_, ?_⟩
    · simp only [hx, lift, bind_ok, bind_tc_ok, hres, hr, hsh, hm, hs]
    · have hsval : s.val = sh.val * 16 + x.val := by
        simp at hmv hsv hlow hc16
        omega
      have hgoal : s.val = o.extendedRcode.val * 16 + r.header.rcode.val := by
        rw [hsval, hshv, hhi, hxv]
      unfold Dns.Message.rcode
      simp only [ho]
      exact hgoal

/-- `reply::classify_header`, read against the decoded reply `r`: a
truncated reply goes to TCP when it came over UDP and fails over TCP
(RFC 2181 9); BADVERS to a query with OPT, or an EDNS query answered without OPT with FORMERR,
NOTIMP or where EDNS is required, is an extension failure (RFC 6891 6.1.3,
6.2.2); any other RCODE but NOERROR and NXDOMAIN is a server fault; NOERROR
and NXDOMAIN go on to the answer section. -/
structure ClassifyHeaderSpec (octInst : message.Octets B) (p : Pending S A) (route : Route)
    (msg : message.Message B R) (r : Dns.Message) (act : reply.HeaderAction) : Prop where
  ok_eq : reply.classify_header octInst p route msg = ok act
  on_tc : r.header.tc = true → act = match route with
    | .Tcp _ => reply.HeaderAction.Truncated
    | .Udp _ _ => reply.HeaderAction.Tcp
  on_badvers : r.header.tc = false → r.rcode = 16 → p.edns = true → act = .EdnsFailure
  on_edns_fail : r.header.tc = false → ¬ (r.rcode = 16 ∧ p.edns = true) → p.edns = true → r.opt? = none →
    (r.rcode = 1 ∨ r.rcode = 4 ∨ p.request.edns = .Required) → act = .EdnsFailure
  on_server_fault : r.header.tc = false → ¬ (r.rcode = 16 ∧ p.edns = true) →
    ¬ (p.edns = true ∧ r.opt? = none ∧
      (r.rcode = 1 ∨ r.rcode = 4 ∨ p.request.edns = .Required)) →
    r.rcode ≠ 0 → r.rcode ≠ 3 → act = .ServerFault
  on_answer : r.header.tc = false → ¬ (r.rcode = 16 ∧ p.edns = true) →
    ¬ (p.edns = true ∧ r.opt? = none ∧
      (r.rcode = 1 ∨ r.rcode = 4 ∨ p.request.edns = .Required)) →
    (r.rcode = 0 ∨ r.rcode = 3) → act = .Answer

theorem classify_header_spec (octInst : message.Octets B)
    (p : Pending S A) (route : Route) (msg : message.Message B R) (bytes : Slice Std.U8)
    (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hfit : msg.answers.val + msg.authorities.val + r.additional.length ≤ R.val)
    (hadds : msg.additionals.val = r.additional.length)
    (hrows : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, r.additional[k]? = some (.opt o)) ∧
      (∀ o, r.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val)) :
    ∃ act, ClassifyHeaderSpec octInst p route msg r act := by
  have htc := truncated_spec octInst msg bytes r hoct hlen hdec
  obtain ⟨rc, hrc, hrcv⟩ := full_rcode_spec octInst msg bytes r hoct hlen hdec hfit hadds hrows
  have hopt := has_opt_spec octInst msg r hfit hadds hrows
  have h16 : rc = 16#u16 ↔ r.rcode = 16 :=
    ⟨fun h => by rw [← hrcv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hrcv, h]; rfl)⟩
  have h1 : rc = 1#u16 ↔ r.rcode = 1 :=
    ⟨fun h => by rw [← hrcv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hrcv, h]; rfl)⟩
  have h4 : rc = 4#u16 ↔ r.rcode = 4 :=
    ⟨fun h => by rw [← hrcv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hrcv, h]; rfl)⟩
  have h0 : rc = 0#u16 ↔ r.rcode = 0 :=
    ⟨fun h => by rw [← hrcv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hrcv, h]; rfl)⟩
  have h3 : rc = 3#u16 ↔ r.rcode = 3 :=
    ⟨fun h => by rw [← hrcv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hrcv, h]; rfl)⟩
  have href : ∃ refused, reply.edns_refused octInst p msg rc = ok refused ∧
      (refused = true ↔ (p.edns = true ∧ r.opt? = none ∧
        (r.rcode = 1 ∨ r.rcode = 4 ∨ p.request.edns = .Required))) := by
    unfold reply.edns_refused
    cases hpe : p.edns with
    | false => exact ⟨false, by simp, by simp⟩
    | true =>
      simp only [↓reduceIte, hopt, bind_ok, bind_tc_ok]
      cases ho : r.opt? with
      | some o => exact ⟨false, by simp, by simp⟩
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        cases hm : p.request.edns with
        | Off =>
          exact ⟨decide (rc = 1#u16) || decide (rc = 4#u16), by simp, by simp [h1, h4]⟩
        | Optional =>
          exact ⟨decide (rc = 1#u16) || decide (rc = 4#u16), by simp, by simp [h1, h4]⟩
        | Required => exact ⟨true, by simp, by simp⟩
  obtain ⟨refused, hrf, hrfiff⟩ := href
  cases ht : r.header.tc with
  | true =>
    cases route with
    | Tcp key =>
      exact ⟨.Truncated, {
        ok_eq := by unfold reply.classify_header; rw [htc]; simp [ht, reply.truncation],
        on_tc := fun _ => rfl,
        on_badvers := fun h => (by rw [ht] at h; cases h),
        on_edns_fail := fun h => (by rw [ht] at h; cases h),
        on_server_fault := fun h => (by rw [ht] at h; cases h),
        on_answer := fun h => (by rw [ht] at h; cases h) }⟩
    | Udp l rem =>
      exact ⟨.Tcp, {
        ok_eq := by unfold reply.classify_header; rw [htc]; simp [ht, reply.truncation],
        on_tc := fun _ => rfl,
        on_badvers := fun h => (by rw [ht] at h; cases h),
        on_edns_fail := fun h => (by rw [ht] at h; cases h),
        on_server_fault := fun h => (by rw [ht] at h; cases h),
        on_answer := fun h => (by rw [ht] at h; cases h) }⟩
  | false =>
    by_cases hb : r.rcode = 16 ∧ p.edns = true
    · have hy : rc = 16#u16 := h16.mpr hb.1
      exact ⟨.EdnsFailure, {
        ok_eq := by unfold reply.classify_header; rw [htc]; simp [ht, hrc, hy, hb.2],
        on_tc := fun h => (by rw [ht] at h; cases h), on_badvers := fun _ _ _ => rfl,
        on_edns_fail := fun _ h => absurd hb h, on_server_fault := fun _ h => absurd hb h,
        on_answer := fun _ h => absurd hb h }⟩
    · have hn16 : (decide (rc = 16#u16) && p.edns) = false := by
        cases hpe : p.edns
        · simp
        · have : ¬ rc = 16#u16 := fun h => hb ⟨h16.mp h, hpe⟩
          simp [this]
      by_cases hr : refused = true
      · exact ⟨.EdnsFailure, {
          ok_eq := by unfold reply.classify_header; rw [htc]; simp [ht, hrc, hn16, hrf, hr],
          on_tc := fun h => (by rw [ht] at h; cases h),
          on_badvers := fun _ h1 h2 => absurd ⟨h1, h2⟩ hb, on_edns_fail := fun _ _ _ _ _ => rfl,
          on_server_fault := fun _ _ hn => absurd (hrfiff.mp hr) hn,
          on_answer := fun _ _ hn => absurd (hrfiff.mp hr) hn }⟩
      · have hrF : refused = false := by simpa using hr
        by_cases hans : r.rcode = 0 ∨ r.rcode = 3
        · have hz : rc = 0#u16 ∨ rc = 3#u16 := by
            rcases hans with h | h
            · exact Or.inl (h0.mpr h)
            · exact Or.inr (h3.mpr h)
          refine ⟨.Answer, {
            ok_eq := ?_, on_tc := fun h => (by rw [ht] at h; cases h),
            on_badvers := fun _ h1 h2 => absurd ⟨h1, h2⟩ hb,
            on_edns_fail := fun _ _ hpe ho hx => absurd (hrfiff.mpr ⟨hpe, ho, hx⟩) hr,
            on_server_fault := ?_, on_answer := fun _ _ _ _ => rfl }⟩
          · unfold reply.classify_header; rw [htc]
            simp only [bind_ok, bind_tc_ok, ht, Bool.false_eq_true, ↓reduceIte, hrc, hn16, hrf, hrF]
            rcases hz with h | h <;> simp [h]
          · intro _ _ _ hne0 hne3
            rcases hans with h | h
            · exact absurd h hne0
            · exact absurd h hne3
        · have hn0 : ¬ rc = 0#u16 := fun h => hans (Or.inl (h0.mp h))
          have hn3 : ¬ rc = 3#u16 := fun h => hans (Or.inr (h3.mp h))
          refine ⟨.ServerFault, {
            ok_eq := by unfold reply.classify_header; rw [htc]; simp only [bind_ok, bind_tc_ok, ht, Bool.false_eq_true, ↓reduceIte, hrc, hn16, hrf, hrF]; simp [hn0, hn3],
            on_tc := fun h => (by rw [ht] at h; cases h),
            on_badvers := fun _ h1 h2 => absurd ⟨h1, h2⟩ hb,
            on_edns_fail := fun _ _ hpe ho hx => absurd (hrfiff.mpr ⟨hpe, ho, hx⟩) hr,
            on_server_fault := fun _ _ _ _ _ => rfl,
            on_answer := fun _ _ _ hx => absurd hx hans }⟩

end DnsEngineTakeReplyHeader
