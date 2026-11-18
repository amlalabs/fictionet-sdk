import DnsEngineRust.OptRead
import DnsPendingNames
import DnsCountEncoding

/-! # Which lookup a reply answers (step 4, `ReplyMatches`)

`reply::Dns::reply_lookup` (`src/reply.rs`) returns the list position of
the first lookup a received message answers, or the number of lookups
when it answers none. `reply_lookup_spec` is both sides of the spec's
`ReplyMatches` (`DnsEngineSpec.lean`, RFC 5452 section 9.1, RFC 7766
section 7, RFC 6891 sections 6.2.3 to 6.2.5): a position below the count
names a lookup the reply matches, and the count means no lookup matches,
for a message that fits (`MessageFits`) and an engine related to a
reachable spec state.

The reads it makes are the decoder's: OPCODE, QDCOUNT, the size, the one
question's QTYPE and QCLASS at the end of the question section and its name
through `name_is` (`opcode_spec`, `question_count_spec`, `size_spec`,
`question_is_spec`). Every lookup's current name is valid in a reachable
state (`reachable_pendingNames`), so its wire form is exactly the name
(`suffixAt_of_valid`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.NameReads

namespace DnsEngineRust

set_option linter.unusedSectionVars false

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize}

/-! ## Header reads -/

theorem bits3 (x : U8) : x.val >>> 3 &&& 15 = x.val / 8 % 16 := by
  rw [Nat.shiftRight_eq_div_pow, show (15 : Nat) = 2 ^ 4 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- OPCODE is the decoder's `opcode`. -/
theorem opcode_spec {B : Type} {R : Usize} (inst : message.Octets B) (m : message.Message B R)
    {bytes : Slice U8} (hb : inst.octets m.octets = ok bytes) :
    ∃ r : U8, message.Message.opcode inst m = ok r ∧
      r.val = (Dns.decodeHeader (octetsView bytes)).opcode.val := by
  obtain ⟨v, hv, hvv⟩ := octet_spec bytes 2#usize
  unfold message.Message.opcode
  simp only [hb, hv, bind_ok]
  obtain ⟨w, hw, hwv, -⟩ := TableProofs.ok_of_spec
    (U8.ShiftRight_IScalar_spec v 3#i32 (by decide) (by decide))
  simp only [hw, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have hwv' : w.val = v.val >>> 3 := by simpa using hwv
  simp only [Dns.decodeHeader, Dns.bits, UScalar.val_and, hwv']
  rw [show Dns.octet (octetsView bytes) 2 = v.val from hvv.symm]
  exact bits3 v

/-- Two octets read big-endian, where both are in the message. -/
theorem be16_eq {msg : Dns.Bytes} {i : Nat} (h : i + 2 ≤ msg.length) :
    Dns.be16 msg i = Dns.octet msg i * 256 + Dns.octet msg (i + 1) := by
  obtain ⟨x0, x1, rest, hx⟩ : ∃ x0 x1 rest, msg.drop i = x0 :: x1 :: rest := by
    match hm : msg.drop i with
    | [] => have := congrArg List.length hm; simp at this; omega
    | [_] => have := congrArg List.length hm; simp at this; omega
    | x0 :: x1 :: rest => exact ⟨x0, x1, rest, rfl⟩
  have g0 : msg[i]? = some x0 := by
    have := congrArg (fun l : Dns.Bytes => l[0]?) hx
    simpa [List.getElem?_drop] using this
  have g1 : msg[i + 1]? = some x1 := by
    have := congrArg (fun l : Dns.Bytes => l[1]?) hx
    simpa [List.getElem?_drop] using this
  have e0 : Dns.octet msg i = x0.toNat := by simp [Dns.octet, List.getD_eq_getElem?_getD, g0]
  have e1 : Dns.octet msg (i + 1) = x1.toNat := by
    simp [Dns.octet, List.getD_eq_getElem?_getD, g1]
  rw [e0, e1]
  simp [Dns.be16, Dns.slice, Dns.beNat, hx]

/-- The Rust big-endian read: the octets at `at` and `at + 1`, each 0
past the end. -/
theorem be16_spec (bytes : Slice U8) (at' : Usize) (h : at'.val + 1 ≤ Usize.max) :
    ∃ r : U16, message.be16 bytes at' = ok r ∧
      r.val = Dns.octet (octetsView bytes) at'.val * 256 +
        Dns.octet (octetsView bytes) (at'.val + 1) := by
  obtain ⟨v0, hv0, hvv0⟩ := octet_spec bytes at'
  obtain ⟨at1, hadd, hat1⟩ := add_one_ok at' h
  obtain ⟨v1, hv1, hvv1⟩ := octet_spec bytes at1
  unfold message.be16
  simp only [hv0, bind_ok, lift]
  obtain ⟨w, hw, hwv, -⟩ := TableProofs.ok_of_spec
    (U16.ShiftLeft_IScalar_spec (UScalar.cast .U16 v0) 8#i32 (by decide) (by decide))
  simp only [hw, hadd, hv1, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have h0 : v0.val < 256 := by scalar_tac
  have h1 : v1.val < 256 := by scalar_tac
  have hc0 : (UScalar.cast .U16 v0).val = v0.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hc1 : (UScalar.cast .U16 v1).val = v1.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hwv' : w.val = v0.val * 256 := by
    rw [hwv, hc0]
    simp only [IScalar.toNat, Nat.shiftLeft_eq, U16.size, U16.numBits]
    simp
    omega
  rw [UScalar.val_or, hwv', hc1]
  have hor : v0.val * 256 ||| v1.val = v0.val * 256 + v1.val := by
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (show v1.val < 2 ^ 8 by omega) v0.val
    rw [Nat.shiftLeft_eq] at this
    simpa using this.symm
  rw [hor, hvv0, hvv1, hat1]

/-- A decoded message has its 12-octet header, and QDCOUNT questions. -/
theorem decodeWith_qcount {b : Dns.Bytes} {opq : Bool} {m : Dns.Message}
    (h : Dns.decodeWith opq b = .ok m) : 12 ≤ b.length ∧ m.question.length = Dns.be16 b 4 := by
  simp only [Dns.decodeWith, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i hl
    split at h
    · cases h
    · rename_i questions hquestions
      obtain ⟨qs, p, entries⟩ := questions
      have hq := DnsEngine.Interface.decodeQuestions_length _ hquestions
      simp only at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact ⟨by omega, hq⟩)

/-- QDCOUNT is the number of decoded questions. -/
theorem question_count_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    ∃ r : U16, message.Message.question_count inst m = ok r ∧ r.val = dm.question.length := by
  obtain ⟨bytes, hb, -, -, hd, -⟩ := h
  obtain ⟨h12, hq⟩ := decodeWith_qcount hd
  rw [octetsView_length'] at h12
  obtain ⟨r, hr, hrv⟩ := be16_spec bytes 4#usize (by scalar_tac)
  refine ⟨r, by simp only [message.Message.question_count, hb, bind_ok]; exact hr, ?_⟩
  rw [hq, be16_eq (by rw [octetsView_length']; omega), hrv]
  rfl

/-- The size is the octet count, which a fitting message carries. -/
theorem size_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    ∃ r : Usize, message.Message.size inst m = ok r ∧ r.val = size := by
  obtain ⟨bytes, hb, hlen, -⟩ := h
  exact ⟨Slice.len bytes, by simp [message.Message.size, hb], by simpa using hlen⟩

/-! ## The question -/

/-- The labels of a valid wire name are exactly its octets. -/
theorem nameWire_labels : ∀ (fuel : Nat) (ys : List U8),
    (∀ l ∈ labels fuel ys, Dns.Label.Valid l) → nameWire (labels fuel ys) = ys
  | 0, _, h => absurd h badName_invalid
  | _ + 1, [], h => absurd h badName_invalid
  | n + 1, t :: rest, h => by
    simp only [labels] at h ⊢
    by_cases h0 : t.val = 0
    · by_cases hr : rest = []
      · subst hr
        simp only [h0, ↓reduceIte, nameWire]
        congr 1
        exact UScalar.eq_of_val_eq (by rw [h0]; rfl)
      · simp only [h0, hr, ↓reduceIte] at h
        exact absurd h badName_invalid
    · by_cases h63 : 63 < t.val
      · simp only [h0, h63, ↓reduceIte] at h
        exact absurd h badName_invalid
      · by_cases hl : rest.length < t.val
        · simp only [h0, h63, hl, ↓reduceIte] at h
          exact absurd h badName_invalid
        · simp only [h0, h63, hl, ↓reduceIte] at h ⊢
          have htail := nameWire_labels n (rest.drop t.val)
            (fun l hl' => h l (List.mem_cons_of_mem _ hl'))
          simp only [nameWire, List.length_map, List.length_take, htail]
          have hmin : min t.val rest.length = t.val := by omega
          rw [hmin]
          have ht : natU8 t.val = t := by
            apply UScalar.eq_of_val_eq
            rw [natU8_val]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          have hrt : ((rest.take t.val).map octet).map toU8 = rest.take t.val := by
            rw [List.map_map]
            conv => rhs; rw [← List.map_id (rest.take t.val)]
            apply List.map_congr_left
            intro b _
            apply UScalar.eq_of_val_eq
            simp only [Function.comp, id, toU8_val, octet, UInt8.toNat_ofNatLT]
          rw [ht, hrt, List.take_append_drop]

/-- An engine name whose view is valid is held as its own wire form. -/
theorem suffixAt_of_valid (n : names.Name) (h : Dns.Name.Valid (nameView n)) :
    SuffixAt n.wire.val n.len.val 0 (nameView n) := by
  have hw := nameWire_labels 256 (n.wire.val.take n.len.val) h.1
  have hlen : n.len.val ≤ 255 := by scalar_tac
  have hwire : n.wire.val.length = 255 := by simp
  refine ⟨h.1, ?_, ?_, hlen⟩
  · unfold nameView
    rw [hw]
    simp only [List.drop_zero, List.length_take]
    congr 1
    omega
  · unfold nameView
    rw [hw]
    simp only [List.length_take]
    omega

/-- The single question of a fitting message, as the Rust compares it:
QTYPE and QCLASS exactly, the name without ASCII case. -/
theorem question_is_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size)
    {q : Dns.Question} (hq : dm.question = [q]) (nm : names.Name) {mine : Dns.Name}
    (hs : SuffixAt nm.wire.val nm.len.val 0 mine) (qt qc : U16) :
    message.Message.question_is inst m nm qt qc =
      ok (decide (q.qtype.val = qt.val ∧ q.qclass.val = qc.val ∧
        Dns.Name.canon q.qname = Dns.Name.canon mine)) := by
  obtain ⟨bytes, hb, hlen, hmax, -, hat12, -, -, -, p1, p2, p3, an, ns, ar, hqs, hend, -⟩ := h
  rw [hq] at hqs
  obtain ⟨f, hname, hf4, hqt, hqc, hrest⟩ := hqs
  simp only [QuestionsAt] at hrest
  have hfb := hname.2.bounds
  have hbl : (octetsView bytes).length = bytes.length := octetsView_length' bytes
  have hendv : (UScalar.cast .Usize m.question_end).val = f + 4 := by
    rw [cast_u16_usize, hend, hrest]
  unfold message.Message.question_is
  have hge : ¬ UScalar.cast .Usize m.question_end < 4#usize := by scalar_tac
  simp only [lift, bind_ok, hge, ↓reduceIte, hb]
  obtain ⟨e4, he4, he4v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := UScalar.cast .Usize m.question_end) (y := 4#usize) (by scalar_tac))
  obtain ⟨t, ht, htv⟩ := be16_spec bytes e4 (by scalar_tac)
  simp only [he4, ht, bind_ok]
  have he4' : e4.val = f := by simp at he4v; omega
  have htq : t.val = q.qtype.val := by
    rw [hqt, htv, he4', bits_val_of_lt (be16_lt _ _), be16_eq (by omega)]
  by_cases hqt' : q.qtype.val = qt.val
  · have : t = qt := UScalar.eq_of_val_eq (by rw [htq, hqt'])
    simp only [this, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨e2, he2, he2v⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := UScalar.cast .Usize m.question_end) (y := 2#usize) (by scalar_tac))
    obtain ⟨c, hc, hcv⟩ := be16_spec bytes e2 (by scalar_tac)
    simp only [he2, hc, bind_ok]
    have he2' : e2.val = f + 2 := by simp at he2v; omega
    have hcq : c.val = q.qclass.val := by
      rw [hqc, hcv, he2', bits_val_of_lt (be16_lt _ _), be16_eq (by omega)]
    by_cases hqc' : q.qclass.val = qc.val
    · have : c = qc := UScalar.eq_of_val_eq (by rw [hcq, hqc'])
      simp only [this, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hat : NameAt (octetsView bytes) (UScalar.cast .Usize m.question_at).val q.qname f := by
        rw [cast_u16_usize, hat12]
        exact hname
      rw [name_is_at inst m hb (by omega) _ hat nm hs]
      simp [hqt', hqc']
    · have : c ≠ qc := fun e => hqc' (by rw [← hcq, e])
      simp [this, hqc']
  · have : t ≠ qt := fun e => hqt' (by rw [← htq, e])
    simp [this, hqt']


/-! ## The per-transmission test -/

/-- The size test of `ReplyMatches` for a transmission that offered `o`,
on the reply's route `r`. -/
def SizeFits (r : DnsEngine.Route) (o : Option Dns.Opt) (size : Nat) : Prop :=
  match r with
  | .udp _ _ => size ≤ (o.map Dns.Opt.payloadSize).getD 512
  | .tcp _ => size ≤ 65535

instance (r : DnsEngine.Route) (o : Option Dns.Opt) (size : Nat) :
    Decidable (SizeFits r o size) := by
  unfold SizeFits; split <;> infer_instance

theorem offered_spec (o : Option U16) :
    ∃ n : Usize, reply.offered o = ok n ∧ n.val = ((optView o).map Dns.Opt.payloadSize).getD 512 := by
  cases o with
  | none => exact ⟨512#usize, rfl, rfl⟩
  | some s =>
    have hs : (fin16 s).val = s.val := rfl
    by_cases h : s < 512#u16
    · refine ⟨512#usize, by simp [reply.offered, h], ?_⟩
      have : s.val < 512 := by scalar_tac
      simp only [optView, Option.map_some, Option.getD_some, Dns.Opt.payloadSize, hs]
      simp
      omega
    · refine ⟨UScalar.cast .Usize s, by simp [reply.offered, h], ?_⟩
      have : 512 ≤ s.val := by scalar_tac
      simp only [optView, Option.map_some, Option.getD_some, Dns.Opt.payloadSize, hs]
      have hc : (UScalar.cast .Usize s).val = s.val := by
        rw [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        have : s.val < 2 ^ 16 := by scalar_tac
        have : 2 ^ 16 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide)
          (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])
        omega
      rw [hc]
      omega

/-- The Rust test of one transmission: the same ID and route, and a size
within its offer (UDP) or 65,535 octets (TCP). -/
theorem answers_test (r : Route) (id : U16) (size : Usize) (a : Attempt) :
    reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test { route := r, id, size } a =
      ok (decide (fin16 a.id = fin16 id ∧ routeView a.route = routeView r ∧
        SizeFits (routeView r) (optView a.opt) size.val)) := by
  unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
  by_cases h : a.id = id
  · have h' : fin16 a.id = fin16 id := by rw [h]
    simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, route_same_spec, bind_ok]
    by_cases hr : routeView a.route = routeView r
    · simp only [hr, decide_true, ↓reduceIte]
      cases r with
      | Udp l e =>
        obtain ⟨n, hn, hnv⟩ := offered_spec a.opt
        simp only [hn, bind_ok, routeView, SizeFits]
        congr 1
        refine decide_eq_decide.mpr ?_
        rw [← hnv, true_and, true_and]
        constructor <;> intro x <;> scalar_tac
      | Tcp k =>
        simp only [routeView, SizeFits]
        congr 1
    · simp [hr]
  · have : ¬ fin16 a.id = fin16 id := fun e => h (fin16_inj.mp e)
    simp [h, this]

/-! ## The question part of `Matches` -/

/-- The question section matches the current question `cur`: one question
that matches it, or none on TCP. -/
def QuestionFits (r : DnsEngine.Route) (dm : Dns.Message) (cur : Dns.Question) : Prop :=
  (dm.question = [] ∧ ∃ c, r = .tcp c) ∨ ∃ q, dm.question = [q] ∧ Dns.QuestionMatches cur q

theorem question_fits_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (hf : MessageFits inst m dm size)
    (route : Route) (p : Pending S A) (hv : Dns.Name.Valid (nameView p.current)) :
    ∃ b, reply.question_fits inst m route p = ok b ∧
      (b = true ↔ QuestionFits (routeView route) dm (currentView p)) := by
  obtain ⟨c, hc, hcv⟩ := question_count_spec hf
  unfold reply.question_fits
  simp only [hc, bind_ok]
  match hq : dm.question with
  | [] =>
    have : c = 0#u16 := UScalar.eq_of_val_eq (by rw [hcv, hq]; rfl)
    simp only [this, ↓reduceIte]
    cases route with
    | Udp l e => exact ⟨false, rfl, by simp [QuestionFits, routeView, hq]⟩
    | Tcp k => exact ⟨true, rfl, by simp [QuestionFits, routeView, hq]⟩
  | [q] =>
    have h1 : c = 1#u16 := UScalar.eq_of_val_eq (by rw [hcv, hq]; rfl)
    have hn0 : ¬ (1#u16 : U16) = 0#u16 := by decide
    simp only [h1, hn0, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
    rw [question_is_spec hf hq p.current (suffixAt_of_valid p.current hv)]
    refine ⟨_, rfl, ?_⟩
    rw [decide_eq_true_iff]
    unfold QuestionFits
    rw [hq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact Or.inr ⟨q, rfl, h3.symm, Fin.ext h1.symm, Fin.ext h2.symm⟩
    · rintro (⟨h, -⟩ | ⟨q', hq', hn, ht, hc⟩)
      · cases h
      · cases List.cons.inj hq' |>.1
        exact ⟨(congrArg Fin.val ht).symm, (congrArg Fin.val hc).symm, hn.symm⟩
  | q1 :: q2 :: rest =>
    have hl : c.val = rest.length + 2 := by rw [hcv, hq]; simp
    have hn0 : c ≠ 0#u16 := fun e => by rw [e] at hl; simp at hl
    have hn1 : c ≠ 1#u16 := fun e => by rw [e] at hl; simp at hl
    simp only [hn0, hn1, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]
    exact ⟨false, rfl, by simp [QuestionFits, hq]⟩

/-! ## One lookup -/

/-- What `answered` decides of a lookup: within its deadline, a
transmission with the reply's ID, on its route, within the size test, and
the question part of `Matches`. -/
def AnsweredBy (now : Nat) (r : DnsEngine.Route) (dm : Dns.Message) (size : Nat)
    (id : Fin (2^16)) (p : DnsEngine.Pending) : Prop :=
  now < p.request.deadline ∧ (∃ a ∈ p.attempts, a.id = id ∧ a.route = r ∧ SizeFits r a.opt size) ∧
    QuestionFits r dm p.current

theorem answered_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (hf : MessageFits inst m dm size)
    (x : Pending S A) (hv : Dns.Name.Valid (nameView x.current)) (now : U64) (route : Route)
    (id : U16) (sz : Usize) :
    ∃ b, reply.answered inst x now route m { route, id, size := sz } = ok b ∧
      (b = true ↔ AnsweredBy now.val (routeView route) dm sz.val (fin16 id) (pendView x)) := by
  unfold reply.answered
  by_cases hd : x.request.deadline ≤ now
  · refine ⟨false, by simp [hd], ?_⟩
    have : ¬ now.val < x.request.deadline.val := by scalar_tac
    simp [AnsweredBy, pendView, lookupView, this]
  · have hd' : now.val < x.request.deadline.val := by scalar_tac
    simp only [hd, ↓reduceIte]
    rw [any_all _ _ _ (answers_test route id sz) _ _, bind_ok]
    have hany : ((x.attempts.val.take x.attempt_count.val).any fun a =>
        decide (fin16 a.id = fin16 id ∧ routeView a.route = routeView route ∧
          SizeFits (routeView route) (optView a.opt) sz.val)) = true ↔
        ∃ a ∈ (pendView x).attempts, a.id = fin16 id ∧ a.route = routeView route ∧
          SizeFits (routeView route) a.opt sz.val := by
      rw [List.any_eq_true, pendView_attempts]
      simp only [decide_eq_true_eq, List.mem_map, rowAttempts, attemptView]
      constructor
      · rintro ⟨a, ha, h1, h2, h3⟩
        exact ⟨_, ⟨a, ha, rfl⟩, h1, h2, h3⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, h1, h2, h3⟩
        exact ⟨a, ha, h1, h2, h3⟩
    cases hb : ((x.attempts.val.take x.attempt_count.val).any fun a =>
        decide (fin16 a.id = fin16 id ∧ routeView a.route = routeView route ∧
          SizeFits (routeView route) (optView a.opt) sz.val)) with
    | false =>
      refine ⟨false, by simp, ?_⟩
      rw [hb] at hany
      simp only [Bool.false_eq_true, false_iff] at hany ⊢
      exact fun h => hany h.2.1
    | true =>
      obtain ⟨b, hq, hqv⟩ := question_fits_spec hf route x hv
      refine ⟨b, by simpa using hq, ?_⟩
      rw [hb] at hany
      rw [hqv]
      simp only [AnsweredBy, pendView, lookupView]
      exact ⟨fun h => ⟨hd', hany.mp rfl, h⟩, fun h => h.2.2⟩

/-! ## The scan -/

theorem first_answered_loop_spec {B : Type} {R : Usize} (inst : message.Octets B)
    (m : message.Message B R) (now : U64) (route : Route) (test : reply.Answers)
    (pb : Pending S A → Bool) (sl : slots.Slots (Pending S A) L) (h : SlotsOk sl)
    (hp : ∀ x ∈ live sl, reply.answered inst x now route m test = ok (pb x)) :
    ∀ (n : Nat) (at' : Usize), sl.count.val - at'.val = n → at'.val ≤ sl.count.val →
      ∃ r : Usize, reply.first_answered_loop inst sl.rows sl.order sl.count now route m test
          sl.count at' = ok r ∧
        r.val = at'.val + ((live sl).drop at'.val).findIdx pb := by
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    have hnot : ¬ at' < sl.count := by scalar_tac
    refine ⟨sl.count, by rw [reply.first_answered_loop]; simp [hnot], ?_⟩
    have : (live sl).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; rw [h.live_length]; omega
    rw [this]; simp; omega
  | succ n ih =>
    intro at' hn hle
    have hlt : at' < sl.count := by scalar_tac
    have hltv : at'.val < sl.count.val := by omega
    obtain ⟨hs, hdrop⟩ := h.live_drop at'.val hltv
    obtain ⟨i, hi, hiv⟩ := slot_spec (Pending.Insts.CoreMarkerCopy S A) sl h at' hltv
    have hi' : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A)
        { rows := sl.rows, order := sl.order, count := sl.count } at' = ok i := hi
    have hiN : i.val < L.val := by rw [hiv]; exact hs
    have hiL : i < L := by scalar_tac
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    have hrow : sl.rows.val[i.val]'(by rw [array_length]; exact hiN) ∈ live sl := by
      have : sl.rows.val[i.val]'(by rw [array_length]; exact hiN) ∈ (live sl).drop at'.val := by
        rw [hdrop]; simp only [hiv]; exact List.mem_cons_self
      exact List.mem_of_mem_drop this
    rw [reply.first_answered_loop]
    simp only [hlt, ↓reduceIte, hi', bind_ok, hiL, index_ok _ _ hiN, hp _ hrow]
    have hdrop' : (live sl).drop at'.val =
        sl.rows.val[i.val]'(by rw [array_length]; exact hiN) :: (live sl).drop (at'.val + 1) := by
      rw [hdrop]; simp only [hiv]
    rw [hdrop', List.findIdx_cons]
    cases hpx : pb (sl.rows.val[i.val]'(by rw [array_length]; exact hiN)) with
    | true => exact ⟨at', by simp, by simp⟩
    | false =>
      obtain ⟨r, run, hr⟩ := ih at1 (by omega) (by omega)
      refine ⟨r, by simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok]; exact run, ?_⟩
      rw [hr, hv]; simp; omega

/-! ## Reachable lookups ask valid names -/

theorem reachable_pendingNames {cfg : DnsEngine.Config} {s : DnsEngine.State}
    (h : DnsEngine.Interface.Reachable cfg s) : DnsEngine.Interface.PendingNamesValid s := by
  induction h with
  | start => intro p hp; cases hp
  | step _ hi ht ih => exact DnsEngine.Interface.transition_pending_names ht hi ih

/-! ## `ReplyMatches`, both sides -/

/-- On a lookup the engine holds, `ReplyMatches` is `AnsweredBy` once the
message-wide parts hold: a response, OPCODE 0, the route connected and
the ID read. -/
theorem replyMatches_iff {cfg : DnsEngine.Config} {st : Dns B L S A C Q P X}
    {s : DnsEngine.State} (h : Rel cfg st s) {r : DnsEngine.Route} {dm : Dns.Message}
    {size : Nat} {id : Fin (2^16)} (hqr : dm.header.qr = true) (hop : dm.header.opcode.val = 0)
    (hc : DnsEngine.connected s r = true) (hid : dm.header.id = id) {x : Pending S A}
    (hx : x ∈ live st.lookups) :
    DnsEngine.ReplyMatches s r dm (pendView x) size ↔
      AnsweredBy st.now.val r dm size id (pendView x) := by
  have hmem : pendView x ∈ s.lookups := by rw [h.lookups]; exact List.mem_map_of_mem hx
  unfold DnsEngine.ReplyMatches AnsweredBy
  rw [← h.now]
  constructor
  · rintro ⟨-, hd, -, a, ha, ⟨hroute, hida, -, -, hq⟩, hsz⟩
    have haq : a.question = (pendView x).current := by
      rw [pendView_attempts] at ha
      obtain ⟨a0, -, rfl⟩ := List.mem_map.mp ha
      rfl
    refine ⟨hd, ⟨a, ha, by rw [← hida, hid], hroute, hsz⟩, ?_⟩
    rw [← haq]
    exact hq
  · rintro ⟨hd, ⟨a, ha, hida, hroute, hsz⟩, hq⟩
    have haq : a.question = (pendView x).current := by
      rw [pendView_attempts] at ha
      obtain ⟨a0, -, rfl⟩ := List.mem_map.mp ha
      rfl
    refine ⟨hmem, hd, hc, a, ha, ⟨hroute, by rw [hid, hida], hqr, hop, by rw [haq]; exact hq⟩, ?_⟩
    exact hsz

/-- What `reply_lookup_spec` concludes of a result `r`. -/
def Picks (s : DnsEngine.State) (route : DnsEngine.Route) (dm : Dns.Message) (size : Nat)
    (r : Nat) : Prop :=
  r ≤ s.lookups.length ∧
    (∀ hlt : r < s.lookups.length, DnsEngine.ReplyMatches s route dm s.lookups[r] size) ∧
    (r = s.lookups.length → ¬ ∃ p, DnsEngine.ReplyMatches s route dm p size)

/-- `reply_lookup` returns a position below the number of lookups only
for a lookup the reply matches, and the number of lookups only when it
matches none (`ReplyMatches`, RFC 5452 section 9.1, RFC 7766 section 7). -/
theorem reply_lookup_spec {cfg : DnsEngine.Config} {st : Dns B L S A C Q P X}
    {s : DnsEngine.State} (h : Rel cfg st s) (hr : DnsEngine.Interface.Reachable cfg s)
    {R : Usize} (m : message.Message B R)
    {dm : Dns.Message} {size : Nat} (hf : MessageFits ob m dm size) (route : Route) :
    ∃ r : Usize, reply.Dns.reply_lookup ob st route m = ok r ∧
      Picks s (routeView route) dm size r.val := by
  classical
  obtain ⟨bytes, hb, hlen, hmax, hd, -⟩ := id hf
  have hdh := decodeWith_header hd
  have h12 := (decodeWith_qcount hd).1
  rw [octetsView_length'] at h12
  have hcount : st.lookups.count.val = s.lookups.length := by
    rw [h.lookups, List.length_map, h.lookupsOk.live_length]
  have hnames := reachable_pendingNames hr
  have hvalid : ∀ x ∈ live st.lookups, Dns.Name.Valid (nameView x.current) := by
    intro x hx
    have hmem : pendView x ∈ s.lookups := by rw [h.lookups]; exact List.mem_map_of_mem hx
    exact (hnames _ hmem).1
  have hheld : ∀ p, DnsEngine.ReplyMatches s (routeView route) dm p size →
      ∃ x ∈ live st.lookups, p = pendView x := by
    intro p hp
    have := hp.1
    rw [h.lookups] at this
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
    exact ⟨x, hx, rfl⟩
  -- The count, when a message-wide part fails.
  have none_of : (∀ p, ¬ DnsEngine.ReplyMatches s (routeView route) dm p size) →
      Picks s (routeView route) dm size st.lookups.count.val :=
    fun hno => ⟨by omega, fun hlt => absurd hlt (by omega), fun _ ⟨p, hp⟩ => hno p hp⟩
  -- The ID and the size.
  obtain ⟨i1, hi1, hi1v⟩ := id_spec ob m hb (by omega)
  have hid : dm.header.id = fin16 i1 := by
    rw [hdh]
    exact Fin.ext hi1v.symm
  obtain ⟨i2, hi2, hi2v⟩ := size_spec hf
  -- The scan, once the message-wide parts hold.
  have main : dm.header.qr = true → dm.header.opcode.val = 0 →
      DnsEngine.connected s (routeView route) = true →
      ∃ r : Usize, reply.first_answered ob st.lookups st.now route m
          { route, id := i1, size := i2 } = ok r ∧ Picks s (routeView route) dm size r.val := by
    intro hqr hop hc
    let pb : Pending S A → Bool := fun x =>
      decide (AnsweredBy st.now.val (routeView route) dm size (fin16 i1) (pendView x))
    have hp : ∀ x ∈ live st.lookups,
        reply.answered ob x st.now route m { route, id := i1, size := i2 } = ok (pb x) := by
      intro x hx
      obtain ⟨b, hb', hiff⟩ := answered_spec hf x (hvalid x hx) st.now route i1 i2
      rw [hb']
      congr 1
      rw [hi2v] at hiff
      cases b with
      | true => exact (decide_eq_true (hiff.mp rfl)).symm
      | false =>
        refine (decide_eq_false ?_).symm
        intro hx'
        exact absurd (hiff.mpr hx') (by simp)
    obtain ⟨r, run, hrv⟩ := first_answered_loop_spec ob m st.now route _ pb st.lookups
      h.lookupsOk hp (st.lookups.count.val - 0) 0#usize (by simp) (by simp)
    have hrv' : r.val = (live st.lookups).findIdx pb := by simpa using hrv
    have hlen' : (live st.lookups).length = s.lookups.length := by
      rw [h.lookups, List.length_map]
    refine ⟨r, run, ?_, ?_, ?_⟩
    · rw [hrv', ← hlen']
      exact List.findIdx_le_length
    · intro hlt
      have hlt' : (live st.lookups).findIdx pb < (live st.lookups).length := by omega
      have hpick := List.findIdx_getElem (w := hlt')
      have hget : s.lookups[r.val] = pendView ((live st.lookups)[(live st.lookups).findIdx pb]) := by
        simp only [h.lookups, List.getElem_map, hrv']
      rw [hget]
      have hx := List.getElem_mem hlt'
      exact (replyMatches_iff h hqr hop hc hid hx).mpr (of_decide_eq_true hpick)
    · intro heq ⟨p, hp'⟩
      obtain ⟨x, hx, rfl⟩ := hheld p hp'
      have hall := List.findIdx_eq_length.mp (by rw [← hrv', heq, hlen'])
      have := hall x hx
      simp only [pb, decide_eq_false_iff_not] at this
      exact this ((replyMatches_iff h hqr hop hc hid hx).mp hp')
  unfold reply.Dns.reply_lookup
  rw [response_spec ob m hb, bind_ok]
  cases hqr : (Dns.decodeHeader (octetsView bytes)).qr with
  | false =>
    refine ⟨st.lookups.count, by simp, none_of ?_⟩
    intro p hp
    obtain ⟨-, -, -, a, -, ⟨-, -, hq, -⟩, -⟩ := hp
    rw [hdh, hqr] at hq
    cases hq
  | true =>
    have hqr' : dm.header.qr = true := by rw [hdh]; exact hqr
    obtain ⟨op, hop, hopv⟩ := opcode_spec ob m hb
    simp only [↓reduceIte, hop, bind_ok]
    by_cases hop0 : op = 0#u8
    · have hopz : dm.header.opcode.val = 0 := by rw [hdh, ← hopv, hop0]; rfl
      simp only [hop0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases route with
      | Udp l e =>
        simp only [hi1, hi2, bind_ok, ↓reduceIte]
        exact main hqr' hopz rfl
      | Tcp key =>
        have hany := any_spec table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection key
          (fun row => decide (row.key = key)) (keyIs_test key) st.connections st.connection_count
          h.connectionCount
        have hcond : DnsEngine.connected s (routeView (.Tcp key)) =
            (st.connections.val.take st.connection_count.val).any
              (fun row => decide (row.key = key)) := by
          simp only [DnsEngine.connected, routeView]
          rw [h.connections, List.any_map]
          congr 1
          funext row
          simp only [Function.comp, connView]
          by_cases e : row.key = key
          · simp [e]
          · have hv : row.key.val ≠ key.val := fun v => e (UScalar.eq_of_val_eq v)
            simp [e, hv]
        simp only [Dns.has_connection, hany, bind_ok]
        cases hcon : (st.connections.val.take st.connection_count.val).any
            (fun row => decide (row.key = key)) with
        | false =>
          refine ⟨st.lookups.count, by simp, none_of ?_⟩
          intro p hp
          have := hp.2.2.1
          rw [hcond, hcon] at this
          cases this
        | true =>
          simp only [↓reduceIte, hi1, hi2, bind_ok]
          exact main hqr' hopz (by rw [hcond, hcon])
    · have hne : (op != 0#u8) = true := by simpa using hop0
      simp only [hne, ↓reduceIte]
      refine ⟨st.lookups.count, rfl, none_of ?_⟩
      intro p hp
      obtain ⟨-, -, -, a, -, ⟨-, -, -, hq, -⟩, -⟩ := hp
      rw [hdh, ← hopv] at hq
      exact hop0 (UScalar.eq_of_val_eq (by rw [hq]; rfl))

end DnsEngineRust

#print axioms DnsEngineRust.opcode_spec
#print axioms DnsEngineRust.be16_spec
#print axioms DnsEngineRust.question_count_spec
#print axioms DnsEngineRust.suffixAt_of_valid
#print axioms DnsEngineRust.question_is_spec
#print axioms DnsEngineRust.answers_test
#print axioms DnsEngineRust.question_fits_spec
#print axioms DnsEngineRust.answered_spec
#print axioms DnsEngineRust.first_answered_loop_spec
#print axioms DnsEngineRust.reachable_pendingNames
#print axioms DnsEngineRust.replyMatches_iff
#print axioms DnsEngineRust.reply_lookup_spec
