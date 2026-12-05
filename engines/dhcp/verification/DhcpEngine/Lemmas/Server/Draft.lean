import FictionetEngineDhcp
import DhcpEngine.Record.Server.View
import DhcpEngine.Lemmas.Server.Step
import DhcpValues
import DhcpEncodeBase
import DhcpEncodeValidate
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Select.EntriesMax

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

theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

theorem ite_t {α : Type} {p : Prop} [Decidable p] (a b : α) (h : p) :
    (if p then a else b) = a := by simp [h]

theorem ite_f {α : Type} {p : Prop} [Decidable p] (a b : α) (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- The options a draft holds, in order: each entry's code and value. -/
def itemsOf (d : server.select.Draft) : List (U8 × List U8) :=
  (d.entries.val.take d.count.val).map
    (fun e => (e.code, d.values.val.slice e.start.val (e.start.val + e.len.val)))

/-- The octets the values of `l` take. -/
def usedOf (l : List (U8 × List U8)) : Nat := (l.map (fun p => p.2.length)).sum

/-- What every draft the server builds keeps: at most 160 entries, the
values in the first `used` of the 548 octets, `used` the octets the values
take. -/
structure DraftOk (d : server.select.Draft) : Prop where
  count : d.count.val ≤ 160
  room : d.used.val ≤ 548
  used : d.used.val = usedOf (itemsOf d)
  bounds : ∀ e ∈ d.entries.val.take d.count.val, e.start.val + e.len.val ≤ d.used.val

theorem usedOf_append (l l' : List (U8 × List U8)) : usedOf (l ++ l') = usedOf l + usedOf l' := by
  simp [usedOf, List.sum_append]

theorem usedOf_cons (p : U8 × List U8) (l : List (U8 × List U8)) :
    usedOf (p :: l) = p.2.length + usedOf l := by
  simp [usedOf]

theorem usedOf_nil : usedOf [] = 0 := rfl

theorem entries_length (d : server.select.Draft) : d.entries.val.length = 160 := by
  simp

theorem values_length (d : server.select.Draft) : d.values.val.length = 548 := by
  simp

theorem itemsOf_length (d : server.select.Draft) (hd : DraftOk d) :
    (itemsOf d).length = d.count.val := by
  simp only [itemsOf, List.length_map, List.length_take, entries_length]
  have := hd.count
  omega

/-- `Draft::new`: no options. -/
theorem new_spec :
    ∃ d, server.select.Draft.new = ok d ∧ DraftOk d ∧ itemsOf d = [] := by
  obtain ⟨d, hd⟩ : ∃ d, server.select.Draft.new = ok d := ⟨_, rfl⟩
  have hc : d.count.val = 0 := by
    unfold server.select.Draft.new at hd
    simp only [Result.ok.injEq] at hd
    rw [← hd]; rfl
  have hu : d.used.val = 0 := by
    unfold server.select.Draft.new at hd
    simp only [Result.ok.injEq] at hd
    rw [← hd]; rfl
  have hi : itemsOf d = [] := by simp only [itemsOf, hc, List.take_zero, List.map_nil]
  refine ⟨d, hd, ⟨by omega, by omega, by rw [hi, hu]; rfl, fun e he => ?_⟩, hi⟩
  rw [hc, List.take_zero] at he
  cases he

private theorem take_set_succ {α : Type} (l : List α) (i : Nat) (v : α) (h : i < l.length) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_take, List.length_set] at h1
    by_cases hj : j < i
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_take]
      rw [List.getElem_set_ne (by omega)]
    · have hji : j = i := by omega
      subst hji
      rw [List.getElem_append_right (by simp)]
      simp [List.getElem_take]

/-- `Draft::push`: with an entry and room for the value, the pair is
appended; otherwise nothing changes. -/
theorem push_spec (d : server.select.Draft) (code : U8) (v : Slice U8) (hd : DraftOk d) :
    ∃ d', server.select.Draft.push d code v =
        ok (decide (d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548), d') ∧
      DraftOk d' ∧
      itemsOf d' = (if d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548
        then itemsOf d ++ [(code, v.val)] else itemsOf d) ∧
      (d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548 →
        d'.count.val = d.count.val + 1 ∧ d'.used.val = d.used.val + v.val.length) := by
  have hE : server.select.ENTRIES_MAX.val = 160 := DhcpServerEffect.ENTRIES_MAX_val
  have hR : server.budget.REPLY_BYTES_MAX.val = 548 := DhcpServerEffect.REPLY_BYTES_MAX_val
  have hvl := values_length d
  have hel := entries_length d
  have hroom := hd.room
  have hcnt := hd.count
  have hmax := DhcpEncode.usize_max_ge_2_32
  have hlen : (Slice.len v).val = v.val.length := by simp
  unfold server.select.Draft.push
  by_cases hc : d.count.val < 160
  · have h1 : ¬ (d.count >= server.select.ENTRIES_MAX) := by
      change ¬ (server.select.ENTRIES_MAX.val ≤ d.count.val); omega
    simp only [h1, ↓reduceIte]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec
      (x := server.budget.REPLY_BYTES_MAX) (y := d.used) (by omega))
    have hi1' : i1.val = 548 - d.used.val := by have := hi1v.1; rw [hR] at this; omega
    simp only [hi1, bind_ok]
    by_cases hr : v.val.length + d.used.val ≤ 548
    · have h2 : ¬ (Slice.len v > i1) := by
        change ¬ (i1.val < (Slice.len v).val); omega
      simp only [h2, ↓reduceIte]
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec
        (x := d.used) (y := Slice.len v) (by omega))
      have hi3' : i3.val = d.used.val + v.val.length := by rw [hi3v]; omega
      simp only [hi3, bind_ok]
      obtain ⟨⟨s, back⟩, hs, hsv⟩ := Library.ok_of_spec
        (Array.index_mut_SliceIndexRangeUsizeSlice.step d.values
          { start := d.used, «end» := i3 }
          (by change d.used.val ≤ i3.val; omega) (by change i3.val ≤ (548#usize).val; simp; omega))
      obtain ⟨hsval, hslen, hback⟩ := hsv
      rw [hs, bind_ok₂]
      have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s v = ok v :=
        DhcpEncode.copy_from_slice_ok s v (by
          rw [hsval]; simp only [List.slice, List.length_take, List.length_drop]; omega)
      simp only [hcopy, bind_ok]
      -- the entry the code writes
      generalize hU : Array.update d.entries d.count _ = U
      obtain ⟨ent, hU, hent⟩ : ∃ ent : dhcp.OptionEntry, Array.update d.entries d.count ent = U ∧
          (ent.code = code ∧ ent.start = d.used ∧ ent.len = Slice.len v) :=
        ⟨_, hU, by exact ⟨rfl, rfl, rfl⟩⟩
      obtain ⟨hec, hes, hel⟩ := hent
      subst hU
      obtain ⟨a, ha, hav⟩ := DhcpEncode.array_update_ok d.entries d.count ent
        (by change d.count.val < (160#usize).val; simp; omega)
      simp only [ha, bind_ok]
      obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.add_spec
        (x := d.count) (y := 1#usize) (by simp; omega))
      have hi7' : i7.val = d.count.val + 1 := by rw [hi7v]; simp
      simp only [hi7, bind_ok]
      have hcond : d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548 := ⟨hc, hr⟩
      have hvals : (back v).val = d.values.val.take d.used.val ++ v.val ++
          d.values.val.drop (d.used.val + v.val.length) := by
        have hb' : (back v).val = d.values.val.setSlice! d.used.val v.val := hback v
        rw [hb', DhcpEncode.setSlice_eq_append _ _ _ (by omega)]
      have htake : a.val.take i7.val = d.entries.val.take d.count.val ++ [ent] := by
        rw [hav, hi7', take_set_succ _ _ _ (by omega)]
      -- the items of the draft the code returns
      have hitems : (a.val.take i7.val).map
          (fun e => (e.code, (back v).val.slice e.start.val (e.start.val + e.len.val))) =
          itemsOf d ++ [(code, v.val)] := by
        simp only [itemsOf, htake, hec, hes, hel, List.map_append, List.map_cons, List.map_nil]
        congr 1
        · apply List.map_congr_left
          intro e he
          rw [hvals, DhcpEncode.slice_append_left _ _ _ _ _ (by omega) (hd.bounds e he)]
        · rw [hvals, hlen]
          have hmid := DhcpEncode.slice_append_mid (d.values.val.take d.used.val) v.val
            (d.values.val.drop (d.used.val + v.val.length))
          rw [List.length_take, Nat.min_eq_left (by omega)] at hmid
          rw [hmid]
      refine ⟨_, by rw [decide_eq_true hcond], ⟨?_, ?_, ?_, ?_⟩, ⟨?_, fun _ => ⟨hi7', hi3'⟩⟩⟩
      · change i7.val ≤ 160; omega
      · change i3.val ≤ 548; omega
      · change i3.val = usedOf ((a.val.take i7.val).map
          (fun e => (e.code, (back v).val.slice e.start.val (e.start.val + e.len.val))))
        rw [hitems, usedOf_append, ← hd.used, hi3']
        simp [usedOf]
      · intro e he
        change e ∈ a.val.take i7.val at he
        change e.start.val + e.len.val ≤ i3.val
        rw [htake, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · have := hd.bounds e he; omega
        · rw [hes, hel]; omega
      · rw [ite_t _ _ hcond]; exact hitems
    · have h2 : Slice.len v > i1 := by
        change i1.val < (Slice.len v).val; omega
      simp only [h2, ↓reduceIte]
      have hcond : ¬ (d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548) := fun h => hr h.2
      exact ⟨d, by rw [decide_eq_false hcond], hd, ⟨by rw [ite_f _ _ hcond], fun h => absurd h hcond⟩⟩
  · have h1 : d.count >= server.select.ENTRIES_MAX := by
      change server.select.ENTRIES_MAX.val ≤ d.count.val; omega
    simp only [h1, ↓reduceIte]
    have hcond : ¬ (d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548) := fun h => hc h.1
    exact ⟨d, by rw [decide_eq_false hcond], hd, ⟨by rw [ite_f _ _ hcond], fun h => absurd h hcond⟩⟩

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
