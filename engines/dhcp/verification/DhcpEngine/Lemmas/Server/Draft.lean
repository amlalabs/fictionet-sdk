import FictionetEngineDhcp
import DhcpEngine.Record.Server.View
import DhcpEngine.Lemmas.Server.Step
import DhcpValues
import DhcpEncodeBase
import DhcpEncodeValidate
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Select.EntriesMax
import DhcpEngine.Effect.Server.Select.DraftNew
import DhcpEngine.Effect.Server.Select.DraftPush

/-! # A reply's draft (`engines/dhcp/src/server/select.rs`, `reply.rs`)

A `Draft` holds the options of a reply being built: `count` entries whose
values lie in the first `used` octets of `values`. `itemsOf` reads it as the
list of (code, value) pairs it holds, in order; `DraftOk` is what every
draft the server builds keeps. `push_spec`: `Draft::push` appends one pair
exactly when there is an entry and room for the value, and changes nothing
otherwise. `controls_spec` and `closing_spec` are the control options every
reply carries (message type, server identifier; client identifier and
message). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView

namespace DhcpServerDraft

/-! ## Octets of words -/

/-- An octet of `x`, as the spec's. -/
theorem oct_eq_ofNat (c : U8) (n : Nat) (h : c.val = n % 256) : oct c = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change c.val = (UInt8.ofNat n).toNat
  rw [h]; simp

theorem shr_spec (a : U32) (y : I32) (k : Nat) (hy : y.toNat = k) (h0 : 0 ≤ y.val)
    (hk : y.val < 32) : ∃ r, a >>> y = ok r ∧ r.val = a.val / 2 ^ k := by
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := a) (y := y) h0 (by simpa using hk))
  exact ⟨r, hr, by rw [hrv.1, ← hy, Nat.shiftRight_eq_div_pow]⟩

/-- `word_octets` (and `address_octets`): the octets of `a`, big-endian
(RFC 2132 section 2, `wordBytes`). -/
theorem word_octets_spec (a : U32) :
    ∃ w, server.reply.word_octets a = ok w ∧ octs w.val = DhcpHostDefaults.wordBytes (ip a) := by
  unfold server.reply.word_octets
  obtain ⟨r24, h24, h24v⟩ := shr_spec a 24#i32 24 rfl (by scalar_tac) (by scalar_tac)
  obtain ⟨r16, h16, h16v⟩ := shr_spec a 16#i32 16 rfl (by scalar_tac) (by scalar_tac)
  obtain ⟨r8, h8, h8v⟩ := shr_spec a 8#i32 8 rfl (by scalar_tac) (by scalar_tac)
  have ha := DhcpEngineValues.u32_lt a
  simp only [h24, h16, h8, bind_ok, lift]
  refine Exists.intro _ ⟨rfl, ?_⟩
  change List.map oct [UScalar.cast UScalarTy.U8 r24, UScalar.cast UScalarTy.U8 r16,
    UScalar.cast UScalarTy.U8 r8, UScalar.cast UScalarTy.U8 a] = _
  simp only [DhcpHostDefaults.wordBytes, ip, DhcpEngineValues.u32_ofNat_toNat,
    List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_⟩ <;>
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, h24v, h16v, h8v] <;> omega

/-- `address_octets` is `word_octets`. -/
theorem address_octets_spec (a : U32) :
    ∃ w, server.select.address_octets a = ok w ∧ octs w.val = DhcpHostDefaults.wordBytes (ip a) := by
  have h : server.select.address_octets a = server.reply.word_octets a := rfl
  rw [h]; exact word_octets_spec a

/-- `Octets::value`: the value's octets in the joined-value arena. -/
theorem value_spec (o : server.request.Octets) (j : Slice U8)
    (h : o.start.val + o.length.val ≤ j.val.length) :
    ∃ s, server.request.Octets.value o j = ok s ∧ s.val = DhcpServerStep.valueOf j.val o := by
  unfold server.request.Octets.value
  obtain ⟨e, he, hev⟩ := Library.ok_of_spec
    (Usize.add_spec (x := o.start) (y := o.length) (by have := j.property; scalar_tac))
  rw [he, bind_ok]
  have hev' : e.val = o.start.val + o.length.val := by simpa using hev
  obtain ⟨r, hr, hrv⟩ := DhcpValues.range_index j o.start e (by omega) (by omega)
  refine ⟨r, hr, ?_⟩
  rw [hrv]
  simp only [List.slice, DhcpServerStep.valueOf, hev']
  congr 1
  omega

theorem valueOf_length (o : server.request.Octets) (j : List U8)
    (h : o.start.val + o.length.val ≤ j.length) :
    (DhcpServerStep.valueOf j o).length = o.length.val := by
  simp [DhcpServerStep.valueOf]; omega

/-! ## Control options -/

/-- The message type octet of an answer (RFC 2132 section 9.6). -/
def typeOctet : server.reply.Answer → U8
  | .Offer => 2#u8
  | .Ack => 5#u8
  | .Inform => 5#u8
  | .Nak => 6#u8

theorem type_octet_spec (a : server.reply.Answer) :
    server.reply.type_octet a = ok (typeOctet a) := by
  cases a <;> rfl

/-- `controls`: the message type (53) and the server identifier (54). -/
theorem controls_spec (d : server.select.Draft) (answer : server.reply.Answer) (own : U32)
    (hd : DraftOk d) :
    ∃ b d', server.reply.controls d answer own = ok (b, d') ∧ DraftOk d' ∧
      (b = true → ∃ w, octs w = DhcpHostDefaults.wordBytes (ip own) ∧
        itemsOf d' = itemsOf d ++ [(53#u8, [typeOctet answer]), (54#u8, w)]) ∧
      (d.count.val + 2 ≤ 160 → d.used.val + 5 ≤ 548 →
        b = true ∧ d'.count.val = d.count.val + 2 ∧ d'.used.val = d.used.val + 5) := by
  unfold server.reply.controls
  simp only [type_octet_spec, bind_ok, lift]
  obtain ⟨d1, hp1, hd1, ⟨hi1, hn1⟩⟩ := push_spec d 53#u8
    (Array.to_slice (Array.make 1#usize [typeOctet answer])) hd
  rw [hp1, bind_ok₂]
  have hl1 : (Array.to_slice (Array.make 1#usize [typeOctet answer])).val = [typeOctet answer] := by
    simp [Array.to_slice]
  rw [hl1] at hi1 hn1
  simp only [hl1, List.length_singleton] at hi1 hn1 ⊢
  by_cases c1 : d.count.val < 160 ∧ 1 + d.used.val ≤ 548
  · rw [decide_eq_true c1, ite_t _ _ c1] at *
    simp only [↓reduceIte]
    obtain ⟨hc1, hu1⟩ := hn1 c1
    obtain ⟨w, hw, hwv⟩ := word_octets_spec own
    rw [hw]
    simp only [bind_ok]
    obtain ⟨d2, hp2, hd2, ⟨hi2, hn2⟩⟩ := push_spec d1 54#u8 (Array.to_slice w) hd1
    have hw4 : (Array.to_slice w).val = w.val := by simp [Array.to_slice]
    have hwl : w.val.length = 4 := by simp
    rw [hw4, hwl] at hi2 hn2
    refine ⟨_, d2, hp2, ⟨hd2, fun hb => ?_, fun hc hu => ?_⟩⟩
    · refine ⟨w.val, hwv, ?_⟩
      have hc2 := of_decide_eq_true hb
      rw [hw4, hwl] at hc2
      rw [hi2, ite_t _ _ hc2, hi1]; simp
    · have hc2 : d1.count.val < 160 ∧ 4 + d1.used.val ≤ 548 := ⟨by omega, by omega⟩
      obtain ⟨h1, h2⟩ := hn2 hc2
      exact ⟨decide_eq_true (by rw [hw4, hwl]; exact hc2), by omega, by omega⟩
  · rw [decide_eq_false c1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨false, d1, rfl, ⟨hd1, fun h => absurd h (by simp), fun hc hu => absurd ⟨by omega, by omega⟩ c1⟩⟩

/-- The 'message' option's text: "NAK" in a DHCPNAK, "OK" otherwise (RFC 2131
Table 3). -/
def msgText : server.reply.Answer → List U8
  | .Nak => [78#u8, 65#u8, 75#u8]
  | _ => [79#u8, 75#u8]

/-- The 'message' option's value as `closing` builds it. -/
def msgSlice : server.reply.Answer → Slice U8
  | .Nak => Array.to_slice (Array.make 3#usize [78#u8, 65#u8, 75#u8])
  | _ => Array.to_slice (Array.make 2#usize [79#u8, 75#u8])

/-- The options `closing` adds: the client identifier when the request
carries one (RFC 6842 section 3), then the message. -/
def closingItems (r : server.request.Request) (j : List U8) (answer : server.reply.Answer) :
    List (U8 × List U8) :=
  (if r.client_id.present then [(61#u8, DhcpServerStep.valueOf j r.client_id)]
    else []) ++ [(56#u8, msgText answer)]

theorem closing_eq (d : server.select.Draft) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) :
    server.reply.closing d r j answer =
      if r.client_id.present then do
        let s ← server.request.Octets.value r.client_id j
        let (b, d1) ← server.select.Draft.push d 61#u8 s
        if b then server.select.Draft.push d1 56#u8 (msgSlice answer) else ok (false, d1)
      else server.select.Draft.push d 56#u8 (msgSlice answer) := by
  unfold server.reply.closing
  cases answer <;> simp [lift, msgSlice]

/-- `closing`: the client identifier, unaltered, and the message. -/
theorem closing_spec (d : server.select.Draft) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (hd : DraftOk d)
    (hin : r.client_id.start.val + r.client_id.length.val ≤ j.val.length) :
    ∃ b d', server.reply.closing d r j answer = ok (b, d') ∧ DraftOk d' ∧
      (b = true → itemsOf d' = itemsOf d ++ closingItems r j.val answer) ∧
      (d.count.val + 2 ≤ 160 → d.used.val + r.client_id.length.val + 3 ≤ 548 → b = true) := by
  rw [closing_eq]
  have hms : (msgSlice answer).val = msgText answer := by cases answer <;> rfl
  have hml : (msgText answer).length ≤ 3 := by cases answer <;> simp [msgText]
  cases hpr : r.client_id.present
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨d1, hp1, hd1, ⟨hi1, -⟩⟩ := push_spec d 56#u8 (msgSlice answer) hd
    rw [hms] at hi1
    refine ⟨_, d1, hp1, ⟨hd1, fun hb => ?_, fun h1 h2 => ?_⟩⟩
    · have c : d.count.val < 160 ∧ (msgText answer).length + d.used.val ≤ 548 := by
        rw [hms] at hb; simpa using hb
      rw [hi1, ite_t _ _ c]; simp [closingItems, hpr]
    · rw [hms]; simp only [decide_eq_true_eq]; omega
  · simp only [↓reduceIte]
    obtain ⟨cs, hcs, hcsv⟩ := value_spec r.client_id j hin
    rw [hcs, bind_ok]
    obtain ⟨d1, hp1, hd1, ⟨hi1, hn1⟩⟩ := push_spec d 61#u8 cs hd
    rw [hp1, bind_ok₂]
    have hcl' : cs.val.length = r.client_id.length.val := by
      rw [hcsv]; exact valueOf_length _ _ hin
    by_cases c1 : d.count.val < 160 ∧ cs.val.length + d.used.val ≤ 548
    · rw [decide_eq_true c1]
      simp only [↓reduceIte]
      obtain ⟨hc1, hu1⟩ := hn1 c1
      obtain ⟨d2, hp2, hd2, ⟨hi2, -⟩⟩ := push_spec d1 56#u8 (msgSlice answer) hd1
      rw [hms] at hi2
      refine ⟨_, d2, hp2, ⟨hd2, fun hb => ?_, fun h1 h2 => ?_⟩⟩
      · have c2 : d1.count.val < 160 ∧ (msgText answer).length + d1.used.val ≤ 548 := by
          rw [hms] at hb; simpa using hb
        rw [hi2, ite_t _ _ c2, hi1, ite_t _ _ c1, hcsv]
        simp [closingItems, hpr]
      · rw [hms]; simp only [decide_eq_true_eq]; omega
    · rw [decide_eq_false c1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨false, d1, rfl, ⟨hd1, fun h => absurd h (by simp),
        fun h1 h2 => absurd ⟨by omega, by omega⟩ c1⟩⟩

end DhcpServerDraft
