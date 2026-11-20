import LinkNdHeader
import LinkNdChecksum
import LinkNdOptions

/-! # Reading a whole header or option from the slice

`Message::run` (the `Bytewise::run` of `ndp::Message`) reads the fixed
header, and then each whole option, straight from the visible input, with
one checksum run over its octets. This file proves it is the byte path:
the state `run` leaves is the state `Bytewise::byte` leaves taking the same
octets one at a time (`run_spec`), whatever the input, for a receiver whose
methods answer as `LinkNdHeader.ReceiverCalls` says. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning

namespace LinkNdRun

attribute [local simp] Library.result_branch_ok Library.result_branch_err
  Library.result_residual_same

section

variable {R : Type} (inst : ndp.ReceiverView R)

/-- One octet through the byte path. -/
abbrev mbyte (s : ndp.Message R) (b : U8) : Result (ndp.Message R) :=
  ndp.Message.Insts.Fictionet_codecParseBytewise.byte inst s b

/-- Octets one at a time through the byte path. -/
def feed : ndp.Message R → List U8 → Result (ndp.Message R)
  | s, [] => ok s
  | s, b :: l => do
    let t ← mbyte inst s b
    feed t l

theorem feed_nil (s : ndp.Message R) : feed inst s [] = ok s := rfl

theorem feed_cons (s : ndp.Message R) (b : U8) (l : List U8) :
    feed inst s (b :: l) = (do let t ← mbyte inst s b; feed inst t l) := rfl

theorem feed_append (s : ndp.Message R) (a c : List U8) :
    feed inst s (a ++ c) = (do let t ← feed inst s a; feed inst t c) := by
  induction a generalizing s with
  | nil => simp [feed]
  | cons b a ih =>
    simp only [List.cons_append, feed_cons, ih, Std.bind_assoc]

/-- Whether the message takes no more octets. -/
def Full (s : ndp.Message R) : Prop := s.done = true ∨ s.out.isSome = true

theorem full_spec (s : ndp.Message R) :
    ndp.Message.Insts.Fictionet_codecParseBytewise.full inst s =
      ok (s.done || s.out.isSome) := by
  unfold ndp.Message.Insts.Fictionet_codecParseBytewise.full
  cases s.done <;> simp [core.option.Option.is_some]

theorem byte_full (s : ndp.Message R) (b : U8) (h : Full s) : mbyte inst s b = ok s := by
  unfold mbyte ndp.Message.Insts.Fictionet_codecParseBytewise.byte
  rw [full_spec]
  rcases h with h | h <;> simp [h]

theorem feed_full (s : ndp.Message R) (l : List U8) (h : Full s) : feed inst s l = ok s := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [feed_cons, byte_full inst s b h, ih]

end

/-- The largest message: the upper-layer length is 32 bits. -/
abbrev MAX : Nat := 4294967295

theorem max_message : ndp.MAX_MESSAGE = ok (UScalar.cast .Usize core.num.U32.MAX) := by
  unfold ndp.MAX_MESSAGE
  rfl

theorem max_message_val : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = MAX := by
  rw [UScalar.cast_val_eq]
  have h : core.num.U32.MAX.val = MAX := rfl
  rw [h]
  cases System.Platform.numBits_eq <;> simp_all; decide

/-! ## The fixed header from the slice -/

open LinkNdFixed in
/-- The byte path's last step: a run that reaches a result on its last octet
reaches it from the state the octets before it leave. -/
theorem fixedRun_last (s f0 : ndp.fixed.Fixed) (pre : Wire.Bytes) (b : U8)
    (X : core.result.Result (Option ndp.Header) ndp.Error × ndp.fixed.Fixed)
    (hpre : fixedRun s pre = ok (.Ok none, f0)) (hall : fixedRun s (pre ++ [b]) = ok X) :
    ndp.fixed.Fixed.byte f0 b = ok X := by
  induction pre generalizing s with
  | nil =>
    simp only [fixedRun, ok.injEq, Prod.mk.injEq] at hpre
    obtain ⟨-, rfl⟩ := hpre
    simp only [List.nil_append, fixedRun] at hall
    cases hb : ndp.fixed.Fixed.byte s b with
    | ret pair =>
      obtain ⟨r, n⟩ := pair
      rw [hb, bind_ok] at hall
      cases r with
      | Ok v => cases v <;> simp_all
      | Err e => simp_all
    | vis e k => rw [hb] at hall; simp at hall
    | div => rw [hb] at hall; simp at hall
  | cons c pre ih =>
    simp only [fixedRun] at hpre
    simp only [List.cons_append, fixedRun] at hall
    cases hc : ndp.fixed.Fixed.byte s c with
    | ret pair =>
      obtain ⟨r, n⟩ := pair
      rw [hc, bind_ok] at hpre hall
      cases r with
      | Ok v =>
        cases v with
        | none => exact ih n hpre hall
        | some h => simp at hpre
      | Err e => simp at hpre
    | vis e k => rw [hc] at hpre; simp at hpre
    | div => rw [hc] at hpre; simp at hpre

theorem take_snoc (l : Wire.Bytes) (n : Nat) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0#u8] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD, List.getElem?_eq_getElem h]

theorem number_take (l : Wire.Bytes) (m i n : Nat) (h : i + n ≤ m) :
    ((l.take m).drop i).take n = (l.drop i).take n := by
  rw [List.drop_take, List.take_take]
  congr 1
  omega

/-- What `whole` reads, the byte path reads: from `Start`, the octets
before the last leave the header open, and the last gives the same result. -/
def WholeAgrees (bytes : Wire.Bytes) (r : core.result.Result (Option ndp.Header) ndp.Error)
    (n : Nat) : Prop :=
  0 < n ∧ n ≤ bytes.length ∧ ∃ f0 f,
    LinkNdFixed.fixedRun .Start (bytes.take (n - 1)) = ok (.Ok none, f0) ∧
    ndp.fixed.Fixed.byte f0 (bytes.getD (n - 1) 0#u8) = ok (r, f)

open LinkNdFixed in
theorem agrees_of_runs (bytes : Wire.Bytes) (r : core.result.Result (Option ndp.Header) ndp.Error)
    (n : Nat) (f0 f : ndp.fixed.Fixed) (hn : 0 < n) (hlen : n ≤ bytes.length)
    (hopen : fixedRun .Start (bytes.take (n - 1)) = ok (.Ok none, f0))
    (hdone : fixedRun .Start (bytes.take n) = ok (r, f)) : WholeAgrees bytes r n := by
  refine ⟨hn, hlen, f0, f, hopen, ?_⟩
  have hsplit := take_snoc bytes (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hsplit
  rw [hsplit] at hdone
  exact fixedRun_last .Start f0 _ _ _ hopen hdone

theorem take_head (bytes : Wire.Bytes) (k : U8) (hk : bytes.head? = some k) (n : Nat) (hn : 0 < n) :
    bytes.take n = k :: (bytes.take n).tail := by
  cases bytes with
  | nil => simp at hk
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hk
    subst hk
    cases n with
    | zero => omega
    | succ n => simp

open LinkNdFixed in
theorem solicitation_whole (bytes : Slice U8) (hk : bytes.val.head? = some (133#8#uscalar : U8)) :
    ∃ o, ndp.fixed.Solicitation.Insts.Fictionet_codecLayoutLayoutASolicitationFlawRecordSolicitationFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2PutUintBe4Flaw.read
        bytes = ok o ∧
      ∀ wire n, o = some (wire, n) →
        ∃ r, ndp.fixed.finish wire.code ndp.Header.RouterSolicitation = ok r ∧
          WholeAgrees bytes.val r n.val := by
  obtain ⟨o, ho, hsound⟩ := LinkNdSolicitation.solicitation_read_sound bytes
  refine ⟨o, ho, ?_⟩
  intro wire n hwn
  have hreads := hsound wire n hwn
  unfold LinkNdSolicitation.wireReads at hreads
  split at hreads
  · rename_i hlen
    simp only [Verdict.last.injEq] at hreads
    obtain ⟨rfl, hn⟩ := hreads
    obtain ⟨p0, hp0⟩ := LinkNdSolicitation.shape.new_total
    obtain ⟨p, hshort⟩ := solicitation_short ((bytes.val.take 7).tail)
      (by simp; omega) p0 hp0
    obtain ⟨q, hdone⟩ := solicitation_complete ((bytes.val.take 8).tail)
      (by simp; omega) p0 hp0
    rw [← take_head bytes.val _ hk 7 (by omega)] at hshort
    rw [← take_head bytes.val _ hk 8 (by omega)] at hdone
    refine ⟨_, finish_spec _ _, ?_⟩
    have hcode : (LinkNdSolicitation.wireValue (bytes.val.take 8)).code =
        (LinkNdSolicitation.wireValue bytes.val).code := by
      simp only [LinkNdSolicitation.wireValue, LinkNdSolicitation.number,
        number_take _ 8 1 1 (by omega)]
    rw [hcode] at hdone
    exact agrees_of_runs bytes.val _ n.val _ _ (by omega) (by omega)
      (by rw [← hn]; exact hshort) (by rw [← hn]; exact hdone)
  · simp at hreads

open LinkNdFixed in
theorem advertisement_whole (bytes : Slice U8) (hk : bytes.val.head? = some (134#8#uscalar : U8)) :
    ∃ o, ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutLayoutAAdvertisementFlawRecordAdvertisementFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutUintBe4Flaw.read
        bytes = ok o ∧
      ∀ wire n, o = some (wire, n) →
        ∃ r, ndp.fixed.advertisement wire = ok r ∧ WholeAgrees bytes.val r n.val := by
  obtain ⟨o, ho, hsound⟩ := LinkNdAdvertisement.advertisement_read_sound bytes
  refine ⟨o, ho, ?_⟩
  intro wire n hwn
  have hreads := hsound wire n hwn
  unfold LinkNdAdvertisement.wireReads at hreads
  split at hreads
  · rename_i hlen
    simp only [Verdict.last.injEq] at hreads
    obtain ⟨rfl, hn⟩ := hreads
    obtain ⟨p0, hp0⟩ := LinkNdAdvertisement.shape.new_total
    obtain ⟨p, hshort⟩ := advertisement_short ((bytes.val.take 15).tail)
      (by simp; omega) p0 hp0
    obtain ⟨q, hdone⟩ := advertisement_complete ((bytes.val.take 16).tail)
      (by simp; omega) p0 hp0
    rw [← take_head bytes.val _ hk 15 (by omega)] at hshort
    rw [← take_head bytes.val _ hk 16 (by omega)] at hdone
    have hvalue : LinkNdAdvertisement.wireValue (bytes.val.take 16) =
        LinkNdAdvertisement.wireValue bytes.val := by
      simp only [LinkNdAdvertisement.wireValue, LinkNdAdvertisement.number,
        number_take _ 16 0 1 (by omega), number_take _ 16 1 1 (by omega),
        number_take _ 16 2 2 (by omega), number_take _ 16 4 1 (by omega),
        number_take _ 16 5 1 (by omega), number_take _ 16 6 2 (by omega),
        number_take _ 16 8 4 (by omega), number_take _ 16 12 4 (by omega)]
    rw [hvalue] at hdone
    refine ⟨_, ?_, agrees_of_runs bytes.val _ n.val _ _ (by omega) (by omega)
      (by rw [← hn]; exact hshort) (by rw [← hn]; exact hdone)⟩
    simp [ndp.fixed.advertisement, advertisementResult, finish_spec, lift]
  · simp at hreads

open LinkNdFixed in
theorem neighbor_whole (bytes : Slice U8) (k : U8)
    (hk : k = (135#8#uscalar : U8) ∨ k = (136#8#uscalar : U8)) (hhead : bytes.val.head? = some k) :
    ∃ o, ndp.fixed.Neighbor.Insts.Fictionet_codecLayoutLayoutANeighborFlawRecordNeighborFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutArray16Flaw.read
        bytes = ok o ∧
      ∀ wire n, o = some (wire, n) →
        ∃ r, ndp.fixed.neighbor wire = ok r ∧ WholeAgrees bytes.val r n.val := by
  obtain ⟨o, ho, hsound⟩ := LinkNdNeighbor.neighbor_read_sound bytes
  refine ⟨o, ho, ?_⟩
  intro wire n hwn
  have hreads := hsound wire n hwn
  unfold LinkNdNeighbor.wireReads at hreads
  split at hreads
  · rename_i hlen
    simp only [Verdict.last.injEq] at hreads
    obtain ⟨rfl, hn⟩ := hreads
    obtain ⟨p0, hp0⟩ := LinkNdNeighbor.shape.new_total
    obtain ⟨p, hshort⟩ := neighbor_short k hk ((bytes.val.take 23).tail)
      (by simp; omega) p0 hp0
    obtain ⟨q, hdone⟩ := neighbor_complete k hk ((bytes.val.take 24).tail)
      (by simp; omega) p0 hp0
    rw [← take_head bytes.val _ hhead 23 (by omega)] at hshort
    rw [← take_head bytes.val _ hhead 24 (by omega)] at hdone
    have h24 : 24 ≤ (bytes.val.take 24).length := by simp; omega
    have hvalue : LinkNdNeighbor.wireValue (bytes.val.take 24) h24 =
        LinkNdNeighbor.wireValue bytes.val hlen := by
      simp only [LinkNdNeighbor.wireValue, LinkNdNeighbor.number,
        number_take _ 24 0 1 (by omega), number_take _ 24 1 1 (by omega),
        number_take _ 24 2 2 (by omega), number_take _ 24 4 4 (by omega)]
      congr 1
      apply Std.Array.ext
      simp only [Array.from_val]
      exact number_take _ 24 8 16 (by omega)
    have hbytes : neighborResultBytes (bytes.val.take 24) =
        neighborOutcome (LinkNdNeighbor.wireValue bytes.val hlen) := by
      simp only [neighborResultBytes, h24, ↓reduceDIte, hvalue]
    rw [hbytes] at hdone
    refine ⟨_, ?_, agrees_of_runs bytes.val _ n.val _ _ (by omega) (by omega)
      (by rw [← hn]; exact hshort) (by rw [← hn]; exact hdone)⟩
    rw [← neighbor_result_last]
    rfl
  · simp at hreads

open LinkNdFixed in
theorem redirect_whole (bytes : Slice U8) (hk : bytes.val.head? = some (137#8#uscalar : U8)) :
    ∃ o, ndp.fixed.Redirect.Insts.Fictionet_codecLayoutLayoutARedirectFlawRecordRedirectFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4SeqPutArray16PutArray16Flaw.read
        bytes = ok o ∧
      ∀ wire n, o = some (wire, n) →
        ∃ r, ndp.fixed.redirect wire = ok r ∧ WholeAgrees bytes.val r n.val := by
  obtain ⟨o, ho, hsound⟩ := LinkNdRedirect.redirect_read_sound bytes
  refine ⟨o, ho, ?_⟩
  intro wire n hwn
  have hreads := hsound wire n hwn
  unfold LinkNdRedirect.wireReads at hreads
  split at hreads
  · rename_i hlen
    simp only [Verdict.last.injEq] at hreads
    obtain ⟨rfl, hn⟩ := hreads
    obtain ⟨p0, hp0⟩ := LinkNdRedirect.shape.new_total
    obtain ⟨p, hshort⟩ := redirect_short ((bytes.val.take 39).tail)
      (by simp; omega) p0 hp0
    obtain ⟨q, hdone⟩ := redirect_complete ((bytes.val.take 40).tail)
      (by simp; omega) p0 hp0
    rw [← take_head bytes.val _ hk 39 (by omega)] at hshort
    rw [← take_head bytes.val _ hk 40 (by omega)] at hdone
    have h40 : 40 ≤ (bytes.val.take 40).length := by simp; omega
    have hvalue : LinkNdRedirect.wireValue (bytes.val.take 40) h40 =
        LinkNdRedirect.wireValue bytes.val hlen := by
      simp only [LinkNdRedirect.wireValue, LinkNdRedirect.number,
        number_take _ 40 0 1 (by omega), number_take _ 40 1 1 (by omega),
        number_take _ 40 2 2 (by omega), number_take _ 40 4 4 (by omega)]
      congr 1
      · apply Std.Array.ext
        simp only [LinkNdRedirect.wireArray, Array.from_val]
        exact number_take _ 40 8 16 (by omega)
      · apply Std.Array.ext
        simp only [LinkNdRedirect.wireArray, Array.from_val]
        exact number_take _ 40 24 16 (by omega)
    have hbytes : redirectResultBytes (bytes.val.take 40) =
        redirectOutcome (LinkNdRedirect.wireValue bytes.val hlen) := by
      simp only [redirectResultBytes, h40, ↓reduceDIte, hvalue]
    rw [hbytes] at hdone
    refine ⟨_, ?_, agrees_of_runs bytes.val _ n.val _ _ (by omega) (by omega)
      (by rw [← hn]; exact hshort) (by rw [← hn]; exact hdone)⟩
    rw [← redirect_result_last]
    rfl
  · simp at hreads

/-- `whole` reads what the byte path reads. -/
theorem whole_spec (bytes : Slice U8) :
    ∃ o, ndp.fixed.whole bytes = ok o ∧
      ∀ r n, o = some (r, n) → WholeAgrees bytes.val r n.val := by
  unfold ndp.fixed.whole
  simp only [core.slice.Slice.is_empty, bind_ok]
  match hb : bytes.val with
  | [] =>
    have : bytes.length = 0 := by simp [Slice.length, hb]
    simp only [this, ↓reduceIte, decide_true]
    exact ⟨none, rfl, by simp⟩
  | k :: tail =>
    have hne : ¬ (bytes.length = 0) := by simp [Slice.length, hb]
    have hidx : Slice.index_usize bytes 0#usize = ok k := by
      simp [Slice.index_usize, hb]
    have hhead : bytes.val.head? = some k := by simp [hb]
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, hidx, bind_ok]
    split
    · obtain ⟨o, ho, hagree⟩ := solicitation_whole bytes hhead
      rw [ho, bind_ok]
      cases o with
      | none => exact ⟨none, rfl, by simp⟩
      | some p =>
        obtain ⟨wire, size⟩ := p
        obtain ⟨r, hr, ha⟩ := hagree wire size rfl
        refine ⟨some (r, size), by simp [hr], ?_⟩
        rintro r' n' ⟨⟩
        rw [← hb]
        exact ha
    · obtain ⟨o, ho, hagree⟩ := advertisement_whole bytes hhead
      rw [ho, bind_ok]
      cases o with
      | none => exact ⟨none, rfl, by simp⟩
      | some p =>
        obtain ⟨wire, size⟩ := p
        obtain ⟨r, hr, ha⟩ := hagree wire size rfl
        refine ⟨some (r, size), by simp [hr], ?_⟩
        rintro r' n' ⟨⟩
        rw [← hb]
        exact ha
    · obtain ⟨o, ho, hagree⟩ := neighbor_whole bytes _ (Or.inl rfl) hhead
      rw [ho, bind_ok]
      cases o with
      | none => exact ⟨none, rfl, by simp⟩
      | some p =>
        obtain ⟨wire, size⟩ := p
        obtain ⟨r, hr, ha⟩ := hagree wire size rfl
        refine ⟨some (r, size), by simp [hr], ?_⟩
        rintro r' n' ⟨⟩
        rw [← hb]
        exact ha
    · obtain ⟨o, ho, hagree⟩ := neighbor_whole bytes _ (Or.inr rfl) hhead
      rw [ho, bind_ok]
      cases o with
      | none => exact ⟨none, rfl, by simp⟩
      | some p =>
        obtain ⟨wire, size⟩ := p
        obtain ⟨r, hr, ha⟩ := hagree wire size rfl
        refine ⟨some (r, size), by simp [hr], ?_⟩
        rintro r' n' ⟨⟩
        rw [← hb]
        exact ha
    · obtain ⟨o, ho, hagree⟩ := redirect_whole bytes hhead
      rw [ho, bind_ok]
      cases o with
      | none => exact ⟨none, rfl, by simp⟩
      | some p =>
        obtain ⟨wire, size⟩ := p
        obtain ⟨r, hr, ha⟩ := hagree wire size rfl
        refine ⟨some (r, size), by simp [hr], ?_⟩
        rintro r' n' ⟨⟩
        rw [← hb]
        exact ha
    · exact ⟨none, rfl, by simp⟩

#print axioms whole_spec

/-! ## One octet through the byte path -/

section

variable {R : Type} (inst : ndp.ReceiverView R)

/-- The state after one octet is counted and summed. -/
noncomputable def counted (s : ndp.Message R) (b : U8) (t : Usize) : ndp.Message R :=
  { s with sum := ibyte s.sum b, total := t }

theorem advance_spec (s : ndp.Message R) (b : U8) (hroom : s.total.val < MAX) :
    ∃ t : Usize, t.val = s.total.val + 1 ∧
      ndp.Message.advance_byte inst s b =
        (if s.header_done then ndp.Message.option_byte inst (counted s b t) b
         else ndp.Message.header_byte inst (counted s b t) b) := by
  obtain ⟨t, ht, htv⟩ := checked_add_ok s.total 1#usize (by
    have hmax : MAX ≤ Usize.max := by
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [MAX] <;> scalar_tac
    have hone : (1#usize : Usize).val = 1 := rfl
    omega)
  refine ⟨t, by simpa using htv, ?_⟩
  unfold ndp.Message.advance_byte
  rw [max_message, bind_ok]
  have hm := max_message_val
  have hlt : ¬ (s.total ≥ UScalar.cast .Usize core.num.U32.MAX) := by
    intro h
    have : (UScalar.cast .Usize core.num.U32.MAX : Usize).val ≤ s.total.val := h
    omega
  simp only [hlt, ↓reduceIte, lift, ht, bind_ok, core.option.Option.ok_or]
  obtain ⟨p, tick, rest, hp, hs⟩ := step_buffer (fun a : Array U8 1#usize => a.to_slice)
    (Array.Insts.CoreConvertAsRefSlice U8 1#usize) array_as_ref s.sum 0#u64
    (Array.make 1#usize [b])
  simp only [Array.val_to_slice] at hs
  simp only [Library.result_branch_ok, bind_ok]
  rw [hp, bind_ok]
  erw [hs, bind_ok]
  simp [counted, ibyte]

/-- An octet the message takes while it is not full: counted, summed, then
the header or option byte. A refusal ends the message with it. -/
theorem byte_spec (s : ndp.Message R) (b : U8) (hnf : s.done = false) (hout : s.out = none)
    (hroom : s.total.val < MAX) :
    ∃ t : Usize, t.val = s.total.val + 1 ∧
      mbyte inst s b = (do
        let (r, u) ← (if s.header_done then ndp.Message.option_byte inst (counted s b t) b
          else ndp.Message.header_byte inst (counted s b t) b)
        match r with
        | .Ok _ => ok u
        | .Err e => ok { u with out := some (.Err e), done := true }) := by
  obtain ⟨t, ht, hadv⟩ := advance_spec inst s b hroom
  refine ⟨t, ht, ?_⟩
  unfold mbyte ndp.Message.Insts.Fictionet_codecParseBytewise.byte
  rw [full_spec]
  simp only [hnf, hout, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    bind_ok, hadv]
  rfl

theorem byte_header (s : ndp.Message R) (b : U8) (rx : Link.Nd.Receiver)
    (hrx : ∀ v, s.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx)
    (hnf : s.done = false) (hout : s.out = none) (hh : s.header_done = false)
    (hroom : s.total.val < MAX)
    (r : core.result.Result (Option ndp.Header) ndp.Error) (f : ndp.fixed.Fixed)
    (hfix : ndp.fixed.Fixed.byte s.fixed b = ok (r, f)) :
    ∃ t : Usize, t.val = s.total.val + 1 ∧
      mbyte inst s b = ok (match LinkNdHeader.headerResult rx (counted s b t) f r with
        | (.Ok _, u) => u
        | (.Err e, u) => { u with out := some (.Err e), done := true }) := by
  obtain ⟨t, ht, hb⟩ := byte_spec inst s b hnf hout hroom
  refine ⟨t, ht, ?_⟩
  rw [hb]
  simp only [hh, Bool.false_eq_true, ↓reduceIte]
  rw [LinkNdHeader.header_byte_step inst rx (counted s b t) b r f hfix hrx, bind_ok]
  rcases LinkNdHeader.headerResult rx (counted s b t) f r with ⟨_ | _, u⟩ <;> rfl

/-- Octets that leave the fixed header open are counted and summed, and
leave the header parser where the byte path's run leaves it. -/
theorem feed_open (rx : Link.Nd.Receiver) (s : ndp.Message R) (l : List U8)
    (f : ndp.fixed.Fixed)
    (hrx : ∀ v, s.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx)
    (hnf : s.done = false) (hout : s.out = none) (hh : s.header_done = false)
    (hroom : s.total.val + l.length ≤ MAX)
    (hrun : LinkNdFixed.fixedRun s.fixed l = ok (.Ok none, f)) :
    ∃ t : Usize, t.val = s.total.val + l.length ∧
      feed inst s l = ok { s with sum := l.foldl ibyte s.sum, total := t, fixed := f } := by
  induction l generalizing s with
  | nil =>
    simp only [LinkNdFixed.fixedRun, ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl⟩ := hrun
    exact ⟨s.total, by simp, rfl⟩
  | cons b l ih =>
    simp only [LinkNdFixed.fixedRun] at hrun
    cases hc : ndp.fixed.Fixed.byte s.fixed b with
    | ret pair =>
      obtain ⟨r0, n0⟩ := pair
      rw [hc, bind_ok] at hrun
      cases r0 with
      | Ok v =>
        cases v with
        | none =>
          obtain ⟨t1, ht1, hb1⟩ := byte_header inst s b rx hrx hnf hout hh
            (by simp at hroom; omega) (.Ok none) n0 hc
          simp only [LinkNdHeader.headerResult] at hb1
          obtain ⟨t, ht, hfeed⟩ := ih { counted s b t1 with fixed := n0 } hrx hnf hout hh
            (by simp only [counted] at *; simp at hroom; omega) hrun
          refine ⟨t, by simp only [counted] at ht; simp; omega, ?_⟩
          rw [feed_cons, hb1, bind_ok, hfeed]
          rfl
        | some h => simp at hrun
      | Err e => simp at hrun
    | vis e k => rw [hc] at hrun; simp at hrun
    | div => rw [hc] at hrun; simp at hrun

/-- A fixed header that completes on its last octet, and that the checks
accept, ends in the accepted state with every octet counted and summed. -/
theorem feed_complete (rx : Link.Nd.Receiver) (s : ndp.Message R) (pre : List U8) (b : U8)
    (f0 f : ndp.fixed.Fixed) (header : ndp.Header)
    (hrx : ∀ v, s.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx)
    (hnf : s.done = false) (hout : s.out = none) (hh : s.header_done = false)
    (hroom : s.total.val + pre.length + 1 ≤ MAX)
    (hrun : LinkNdFixed.fixedRun s.fixed pre = ok (.Ok none, f0))
    (hb : ndp.fixed.Fixed.byte f0 b = ok (.Ok (some header), f))
    (hcheck : LinkNdHeader.checkResult rx s header = .Ok ()) :
    ∃ t : Usize, t.val = s.total.val + pre.length + 1 ∧
      feed inst s (pre ++ [b]) =
        ok (LinkNdHeader.accept { s with sum := (pre ++ [b]).foldl ibyte s.sum, total := t }
          header) := by
  obtain ⟨t0, ht0, hfeed⟩ := feed_open inst rx s pre f0 hrx hnf hout hh (by omega) hrun
  let s1 : ndp.Message R := { s with sum := pre.foldl ibyte s.sum, total := t0, fixed := f0 }
  obtain ⟨t, ht, hbyte⟩ := byte_header inst s1 b rx hrx hnf hout hh (by simp [s1]; omega)
    (.Ok (some header)) f hb
  have hc1 : LinkNdHeader.checkResult rx (counted s1 b t) header = .Ok () := by
    rw [LinkNdHeader.checkResult_with rx s (counted s1 b t) header rfl rfl]
    exact hcheck
  simp only [LinkNdHeader.headerResult, hc1] at hbyte
  refine ⟨t, by simp [s1] at ht; omega, ?_⟩
  rw [feed_append, hfeed, bind_ok, feed_cons, hbyte, bind_ok, feed_nil]
  simp [LinkNdHeader.accept, counted, s1, List.foldl_append]

theorem checked_add_some (a b c : Usize) (h : Usize.checked_add a b = some c) :
    c.val = a.val + b.val := by
  have hc := Usize.checked_add_bv_spec a b
  rw [h] at hc
  simpa using hc.2.1

/-- `run_header` takes nothing, or exactly the octets the byte path takes
to read and accept the fixed header, and leaves the same state. -/
theorem run_header_spec (rx : Link.Nd.Receiver) (s : ndp.Message R) (bytes : Slice U8)
    (hrx : ∀ v, s.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx)
    (hnf : s.done = false) (hout : s.out = none) (hh : s.header_done = false)
    (hstart : s.fixed = .Start) :
    ∃ o u, ndp.Message.run_header inst s bytes = ok (o, u) ∧ (o = none → u = s) ∧
      ∀ n, o = some n → 0 < n.val ∧ n.val ≤ bytes.val.length ∧
        feed inst s (bytes.val.take n.val) = ok u ∧ u.out.isSome = true := by
  obtain ⟨o0, ho0, hag⟩ := whole_spec bytes
  rcases o0 with _ | ⟨(_ | header) | e, size⟩
  · exact ⟨none, s, by simp [ndp.Message.run_header, ho0], fun _ => rfl, by simp⟩
  · exact ⟨none, s, by simp [ndp.Message.run_header, ho0], fun _ => rfl, by simp⟩
  · obtain ⟨hpos, hlen, f0, f, hopen, hlast⟩ := hag _ size rfl
    have hchk := LinkNdHeader.check_header_spec inst rx s header hrx
    cases hcheck : LinkNdHeader.checkResult rx s header with
    | Err e =>
      exact ⟨none, s, by simp [ndp.Message.run_header, ho0, hchk, hcheck], fun _ => rfl,
        by simp⟩
    | Ok marker =>
      cases hadd : Usize.checked_add s.total size with
      | none =>
        exact ⟨none, s, by simp [ndp.Message.run_header, ho0, hchk, hcheck, lift, hadd],
          fun _ => rfl, by simp⟩
      | some total =>
        have htotal := checked_add_some _ _ _ hadd
        have hm := max_message_val
        have hr : U32.rMax = MAX := rfl
        by_cases hbig : MAX < total.val
        · exact ⟨none, s, by simp [ndp.Message.run_header, ho0, hchk, hcheck, lift, hadd,
            max_message, hr, hbig], fun _ => rfl, by simp⟩
        · have hsmall : total.val ≤ MAX := by omega
          let whole : Slice U8 := Slice.from (bytes.val.take size.val) (by simp)
          have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
              { «end» := size } = ok (some whole) := by
            simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
              show size ≤ bytes.length by scalar_tac, List.slice, whole]
          obtain ⟨k, hrun⟩ := LinkNdChecksum.run_ok s.sum whole
          have hwv : whole.val = bytes.val.take size.val := by simp [whole]
          rw [hwv] at hrun
          let s1 : ndp.Message R :=
            { s with sum := (bytes.val.take size.val).foldl ibyte s.sum, total := total }
          refine ⟨some size, LinkNdHeader.accept s1 header, ?_, by simp, ?_⟩
          · simp [ndp.Message.run_header, ho0, hchk, hcheck, lift, hadd, max_message, hr,
              hsmall, hget, hrun, LinkNdHeader.accept, s1]
          rintro n ⟨⟩
          refine ⟨hpos, hlen, ?_, by simp [LinkNdHeader.accept]⟩
          have hsplit := take_snoc bytes.val (size.val - 1) (by omega)
          rw [show size.val - 1 + 1 = size.val by omega] at hsplit
          obtain ⟨t, ht, hfeed⟩ := feed_complete inst rx s (bytes.val.take (size.val - 1))
            (bytes.val.getD (size.val - 1) 0#u8) f0 f header hrx hnf hout hh
            (by simp; omega) (by rw [hstart]; exact hopen) hlast hcheck
          rw [hsplit, hfeed, ← hsplit]
          have htt : t = total := by
            apply UScalar.eq_of_val_eq
            simp at ht
            omega
          rw [htt]
  · exact ⟨none, s, by simp [ndp.Message.run_header, ho0], fun _ => rfl, by simp⟩

#print axioms run_header_spec

/-! ## Options -/

theorem checked_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    Usize.checked_add a b = some c := by
  obtain ⟨d, hd, hdv⟩ := checked_add_ok a b (by have := c.hBounds; scalar_tac)
  rw [hd]
  congr 1
  apply UScalar.eq_of_val_eq
  omega

/-- The state after an option's type octet. -/
noncomputable def afterKind (s : ndp.Message R) (k : U8) (t : Usize) (started : ndp.NdOption) :
    ndp.Message R :=
  { counted s k t with
    option := started
    option_start := s.total
    option_fields := .Kind k
    option_have := 1#usize }

theorem byte_kind (s : ndp.Message R) (k : U8) (started : ndp.NdOption)
    (hnf : s.done = false) (hout : s.out = none) (hhd : s.header_done = true)
    (hhave : s.option_have = 0#usize) (hroom : s.total.val < MAX)
    (hstart : ndp.option_started s.envelope.source s.header k = ok (.Ok started)) :
    ∃ t : Usize, t.val = s.total.val + 1 ∧ mbyte inst s k = ok (afterKind s k t started) := by
  obtain ⟨t, ht, hb⟩ := byte_spec inst s k hnf hout hroom
  refine ⟨t, ht, ?_⟩
  rw [hb]
  simp only [hhd, ↓reduceIte]
  have hsub : Usize.checked_sub t 1#usize = some s.total := by
    have hc := Usize.checked_sub_bv_spec t 1#usize
    cases h : Usize.checked_sub t 1#usize with
    | none => rw [h] at hc; simp at hc; omega
    | some c =>
      rw [h] at hc
      congr 1
      apply UScalar.eq_of_val_eq
      have := hc.2.1
      simp at this
      omega
  unfold ndp.Message.option_byte
  simp only [counted, hhave]
  unfold ndp.Message.option_kind
  simp only [ndp.option_fixed.Fields.start, bind_ok, lift, hsub, core.option.Option.ok_or,
    Library.result_branch_ok]
  simp only [ndp.Message.option_started, hstart, bind_ok, Library.result_branch_ok]
  simp [afterKind, counted, checked_add_eq 0#usize 1#usize 1#usize rfl]

#print axioms byte_kind

/-- The state after an option's length octet. -/
noncomputable def afterLength (u : ndp.Message R) (b : U8) (t : Usize) (sized : ndp.NdOption)
    (size : Usize) (f : ndp.option_fixed.Fields) : ndp.Message R :=
  { counted u b t with
    option := sized
    option_size := size
    option_fields := f
    option_have := 2#usize }

theorem byte_length (u : ndp.Message R) (b k : U8) (sized : ndp.NdOption) (size : Usize)
    (f : ndp.option_fixed.Fields)
    (hnf : u.done = false) (hout : u.out = none) (hhd : u.header_done = true)
    (hhave : u.option_have = 1#usize) (hfields : u.option_fields = .Kind k)
    (hroom : u.total.val < MAX)
    (hsized : ndp.option_sized u.sending u.header u.option u.option_start k b =
      ok (.Ok (sized, size)))
    (hbig : 8 ≤ size.val) (hbody : ndp.option_fixed.Fields.body sized = ok f) :
    ∃ t : Usize, t.val = u.total.val + 1 ∧
      mbyte inst u b = ok (afterLength u b t sized size f) := by
  obtain ⟨t, ht, hb⟩ := byte_spec inst u b hnf hout hroom
  refine ⟨t, ht, ?_⟩
  rw [hb]
  simp only [hhd, ↓reduceIte]
  have hne : ¬ ((2#usize : Usize) = size) := by
    intro h
    have := congrArg UScalar.val h
    simp at this
    omega
  unfold ndp.Message.option_byte
  simp only [counted, hhave]
  unfold ndp.Message.option_length
  simp only [hfields, ndp.option_fixed.Fields.header, bind_ok, Library.result_branch_ok,
    ndp.Message.option_sized]
  simp [afterLength, counted, checked_add_eq 1#usize 1#usize 2#usize rfl, hne, hsized, hbody,
    lift, core.option.Option.ok_or]

#print axioms byte_length

/-- The state after a body octet, before the option ends. -/
noncomputable def afterBody (v : ndp.Message R) (b : U8) (t c : Usize) (o : ndp.NdOption)
    (f : ndp.option_fixed.Fields) : ndp.Message R :=
  { counted v b t with
    option := o
    option_fields := f
    option_have := c }

/-- The end of an option: the receiver's checks, then its event if the
message delivers it. -/
theorem finish_spec (w : ndp.Message R) (o o2 : ndp.NdOption) (deliver : Bool)
    (hd : ndp.delivered inst w.receiver w.header o = ok (.Ok (o2, deliver))) :
    ndp.Message.finish_option inst w o = ok (.Ok (),
      { w with
        option := o2
        option_have := 0#usize
        option_fields := .Ignore
        out := if deliver then some (.Ok (.More (.Option o2))) else w.out }) := by
  unfold ndp.Message.finish_option
  cases deliver <;> simp [ndp.Message.delivered, hd]

#print axioms finish_spec

/-- A body octet before the last: the fixed fields take it. -/
theorem byte_body_mid (v : ndp.Message R) (b : U8)
    (r : Option ndp.NdOption) (f : ndp.option_fixed.Fields)
    (hnf : v.done = false) (hout : v.out = none) (hhd : v.header_done = true)
    (hh2 : 2 ≤ v.option_have.val) (hlt : v.option_have.val + 1 < v.option_size.val)
    (hroom : v.total.val < MAX)
    (hF : ndp.option_fixed.Fields.byte v.option_fields v.option b v.sending = ok (.Ok r, f)) :
    ∃ t c : Usize, t.val = v.total.val + 1 ∧ c.val = v.option_have.val + 1 ∧
      mbyte inst v b = ok (afterBody v b t c (r.getD v.option) f) := by
  obtain ⟨t, ht, hb⟩ := byte_spec inst v b hnf hout hroom
  obtain ⟨c, hc, hcv⟩ := checked_add_ok v.option_have 1#usize (by
    have := v.option_size.hBounds; scalar_tac)
  refine ⟨t, c, ht, by simpa using hcv, ?_⟩
  have hne : ¬ (c = v.option_size) := by
    intro h; have := congrArg UScalar.val h; simp at hcv; omega
  rw [hb]
  simp only [hhd, ↓reduceIte]
  unfold ndp.Message.option_byte
  simp only [counted]
  split
  · omega
  · omega
  unfold ndp.Message.option_body
  cases r <;> simp [hF, lift, hc, core.option.Option.ok_or, afterBody, counted, hne]

#print axioms byte_body_mid

/-- The last body octet: the fixed fields take it, and the option ends. -/
theorem byte_body_last (v : ndp.Message R) (b : U8)
    (r : Option ndp.NdOption) (f : ndp.option_fixed.Fields) (o2 : ndp.NdOption) (deliver : Bool)
    (hnf : v.done = false) (hout : v.out = none) (hhd : v.header_done = true)
    (hh2 : 2 ≤ v.option_have.val) (hlast : v.option_have.val + 1 = v.option_size.val)
    (hroom : v.total.val < MAX)
    (hF : ndp.option_fixed.Fields.byte v.option_fields v.option b v.sending = ok (.Ok r, f))
    (hd : ndp.delivered inst v.receiver v.header (r.getD v.option) = ok (.Ok (o2, deliver))) :
    ∃ t : Usize, t.val = v.total.val + 1 ∧
      mbyte inst v b = ok { counted v b t with
        option := o2
        option_have := 0#usize
        option_fields := .Ignore
        out := if deliver then some (.Ok (.More (.Option o2))) else v.out } := by
  obtain ⟨t, ht, hb⟩ := byte_spec inst v b hnf hout hroom
  have hc : Usize.checked_add v.option_have 1#usize = some v.option_size :=
    checked_add_eq _ _ _ (by simpa using hlast)
  refine ⟨t, ht, ?_⟩
  rw [hb]
  simp only [hhd, ↓reduceIte]
  unfold ndp.Message.option_byte
  simp only [counted]
  split
  · omega
  · omega
  have hs2 : 2 ≤ v.option_size.val := by omega
  unfold ndp.Message.option_body
  cases r <;> cases deliver <;>
    simp [hF, lift, hc, core.option.Option.ok_or, hs2, ndp.Message.finish_option,
      ndp.Message.delivered, hout] <;> simp_all

#print axioms byte_body_last

end

end LinkNdRun
