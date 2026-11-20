import LinkNdHeader
import LinkNdChecksum
import LinkNdOptions
import LinkNdPrefix
import LinkNdSender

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
    obtain ⟨p0, hp0⟩ := LinkNdSolicitation.solicitation_shape.new_total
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
    obtain ⟨p0, hp0⟩ := LinkNdAdvertisement.advertisement_shape.new_total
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
    obtain ⟨p0, hp0⟩ := LinkNdNeighbor.neighbor_shape.new_total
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
    obtain ⟨p0, hp0⟩ := LinkNdRedirect.redirect_shape.new_total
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
        feed inst s (bytes.val.take n.val) = ok u ∧ u.out.isSome = true ∧
        u.receiver = s.receiver := by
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
          refine ⟨hpos, hlen, ?_, by simp [LinkNdHeader.accept], rfl⟩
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

/-! ### The fixed fields of a body -/

/-- The fixed fields, octet by octet through `Fields::byte`, with the option
each octet leaves. A refusal ends the run with it. -/
def frun (snd : Bool) : ndp.option_fixed.Fields → ndp.NdOption → List U8 →
    Result (core.result.Result (ndp.option_fixed.Fields × ndp.NdOption) ndp.Error)
  | f, o, [] => ok (.Ok (f, o))
  | f, o, b :: l => do
    let (r, f1) ← ndp.option_fixed.Fields.byte f o b snd
    match r with
    | .Ok r1 => frun snd f1 (r1.getD o) l
    | .Err e => ok (.Err e)

theorem fixed_max : ndp.option_fixed.FIXED_MAX = 30#usize := by
  unfold ndp.option_fixed.FIXED_MAX; rfl

theorem ignore_byte (o : ndp.NdOption) (b : U8) (snd : Bool) :
    ndp.option_fixed.Fields.byte .Ignore o b snd = ok (.Ok none, .Ignore) := by
  simp [ndp.option_fixed.Fields.byte]

theorem ignore_run (snd : Bool) (o : ndp.NdOption) (l : List U8) :
    frun snd .Ignore o l = ok (.Ok (.Ignore, o)) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [frun, ignore_byte, ih]

theorem take_set_succ (l : List U8) (a : Nat) (b : U8) (h : a < l.length) :
    (l.set a b).take (a + 1) = l.take a ++ [b] := by
  rw [List.take_add_one]
  simp [h, List.take_set_of_le]

theorem take_set_le (l : List U8) (a k : Nat) (b : U8) (h : k ≤ a) :
    (l.set a b).take k = l.take k := by
  simp [List.take_set_of_le, h]

/-- One octet into the fixed fields before the last of them. -/
theorem gather_byte (o : ndp.NdOption) (b : U8) (snd : Bool) (a fl : Usize)
    (arr : Array U8 30#usize) (hfl : ndp.option_fixed.fixed_len o = ok fl)
    (hlt : a.val + 1 < fl.val) (h30 : fl.val ≤ 30) :
    ∃ c : Usize, c.val = a.val + 1 ∧
      ndp.option_fixed.Fields.byte (.Body a arr) o b snd =
        ok (.Ok none, .Body c (arr.set a b)) := by
  obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize)
    (by have := fl.hBounds; scalar_tac))
  refine ⟨c, by simpa using hcv, ?_⟩
  have hna : ¬ (a ≥ 30#usize) := by intro h; have : 30 ≤ a.val := h; omega
  have hlt2 : c < fl := by show c.val < fl.val; simp at hcv; omega
  simp only [ndp.option_fixed.Fields.byte, fixed_max, hna, ↓reduceIte,
    Array.index_mut_usize, bind_ok, hc, hfl, hlt2]
  have hidx : Array.index_usize arr a = ok (arr.val[a.val]!) := by
    simp [Array.index_usize, show a.val < 30 by omega]
  simp [hidx]

#print axioms gather_byte

/-- The last octet of the fixed fields: `whole` reads them all. -/
theorem gather_last (o : ndp.NdOption) (b : U8) (snd : Bool) (a fl : Usize)
    (arr : Array U8 30#usize) (hfl : ndp.option_fixed.fixed_len o = ok fl)
    (hlast : a.val + 1 = fl.val) (h30 : fl.val ≤ 30) :
    ∃ sl : Slice U8, sl.val = (arr.val.set a.val b).take (a.val + 1) ∧
      ndp.option_fixed.Fields.byte (.Body a arr) o b snd = (do
        let found ← ndp.option_fixed.whole o sl snd
        ok (match found with
          | none => (.Err .Cut, .Ignore)
          | some (.Ok o1) => (.Ok (some o1), .Ignore)
          | some (.Err e) => (.Err e, .Ignore))) := by
  obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize)
    (by have := fl.hBounds; scalar_tac))
  have hcf : c = fl := UScalar.eq_of_val_eq (by simp at hcv; omega)
  subst hcf
  have hna : ¬ (a ≥ 30#usize) := by intro h; have : 30 ≤ a.val := h; omega
  have ha30 : a.val < 30 := by omega
  have hsl : ((arr.val.set a.val b).take (a.val + 1)).length ≤ Usize.max := by
    have h1 := List.length_take_le (a.val + 1) (arr.val.set a.val b)
    have h2 : (arr.val.set a.val b).length = 30 := by simp
    scalar_tac
  refine ⟨Slice.from ((arr.val.set a.val b).take (a.val + 1)) hsl, Slice.from_val _ _, ?_⟩
  have hidx : Array.index_usize arr a = ok (arr.val[a.val]!) := by
    simp [Array.index_usize, ha30]
  have hslice : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := c }
      (arr.set a b).to_slice =
      ok (Slice.from ((arr.val.set a.val b).take (a.val + 1)) hsl) := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, List.slice, hcv, ha30]
  simp [ndp.option_fixed.Fields.byte, fixed_max, hna, Array.index_mut_usize, hc, hfl,
    hidx, hslice]
  try (apply congrArg (Std.bind _); funext found; rcases found with _ | (_ | _) <;> rfl)

#print axioms gather_last

/-- Octets into the fixed fields that leave them open. -/
theorem gather_run (o : ndp.NdOption) (snd : Bool) (fl : Usize)
    (hfl : ndp.option_fixed.fixed_len o = ok fl) (h30 : fl.val ≤ 30) :
    ∀ (l : List U8) (a : Usize) (arr : Array U8 30#usize), a.val + l.length < fl.val →
      ∃ (a1 : Usize) (arr1 : Array U8 30#usize), a1.val = a.val + l.length ∧
        arr1.val.take a1.val = arr.val.take a.val ++ l ∧
        frun snd (.Body a arr) o l = ok (.Ok (.Body a1 arr1, o)) := by
  intro l
  induction l with
  | nil => intro a arr _; exact ⟨a, arr, by simp, by simp, rfl⟩
  | cons b l ih =>
    intro a arr hlt
    obtain ⟨c, hcv, hb⟩ := gather_byte o b snd a fl arr hfl (by simp at hlt; omega) h30
    obtain ⟨a1, arr1, ha1, harr1, hrun⟩ := ih c (arr.set a b) (by simp at hlt; omega)
    refine ⟨a1, arr1, by simp; omega, ?_, ?_⟩
    · rw [harr1, hcv]
      have hl : a.val < arr.val.length := by simp; simp at hlt; omega
      simp only [Array.set_val_eq]
      rw [take_set_succ _ _ _ hl]
      simp
    · simp [frun, hb, hrun]

#print axioms gather_run

theorem frun_append (snd : Bool) (f : ndp.option_fixed.Fields) (o : ndp.NdOption)
    (a c : List U8) :
    frun snd f o (a ++ c) = (do
      let r ← frun snd f o a
      match r with
      | .Ok (f1, o1) => frun snd f1 o1 c
      | .Err e => ok (.Err e)) := by
  induction a generalizing f o with
  | nil => simp [frun]
  | cons b a ih =>
    simp only [List.cons_append, frun, Std.bind_assoc]
    apply congrArg (Std.bind _)
    funext x
    obtain ⟨r, f1⟩ := x
    cases r with
    | Ok r1 => exact ih f1 (r1.getD o)
    | Err e => simp

theorem fixed_len_spec (o : ndp.NdOption) :
    ∃ fl : Usize, ndp.option_fixed.fixed_len o = ok fl ∧ fl.val ≤ 30 ∧
      (fl.val = 0 → ∃ k sp, o = .Unknown k sp) := by
  cases o <;> simp [ndp.option_fixed.fixed_len, fixed_max]

theorem whole_unknown (k : U8) (sp : parse.Span) (body : Slice U8) (snd : Bool) :
    ndp.option_fixed.whole (.Unknown k sp) body snd = ok (some (.Ok (.Unknown k sp))) := by
  simp [ndp.option_fixed.whole]

/-- The fixed fields of a body of `L` (at least one octet, and at least the
fixed fields): taken through `Fields::byte`, all but the last octet leave
the run going, and the last leaves the option `whole` reads from them. -/
theorem fields_whole (snd : Bool) (sized found : ndp.NdOption) (fl : Usize)
    (f0 : ndp.option_fixed.Fields) (init : List U8) (last : U8)
    (hfl : ndp.option_fixed.fixed_len sized = ok fl) (h30 : fl.val ≤ 30)
    (hbody : ndp.option_fixed.Fields.body sized = ok f0)
    (hle : fl.val ≤ init.length + 1)
    (fields : Slice U8) (hfields : fields.val = (init ++ [last]).take fl.val)
    (hwhole : ndp.option_fixed.whole sized fields snd = ok (some (.Ok found))) :
    ∃ f1 o1 r f2, frun snd f0 sized init = ok (.Ok (f1, o1)) ∧
      ndp.option_fixed.Fields.byte f1 o1 last snd = ok (.Ok r, f2) ∧ r.getD o1 = found := by
  by_cases hz : fl.val = 0
  · obtain ⟨_, hfl2, -, hunk⟩ := fixed_len_spec sized
    rw [hfl] at hfl2
    simp only [ok.injEq] at hfl2
    subst hfl2
    obtain ⟨k, sp, rfl⟩ := hunk hz
    have hf0 : f0 = .Ignore := by
      have hz2 : fl = 0#usize := UScalar.eq_of_val_eq (by simpa using hz)
      simp [ndp.option_fixed.Fields.body, hfl, hz2] at hbody
      exact hbody.symm
    subst hf0
    rw [whole_unknown] at hwhole
    simp only [ok.injEq, Option.some.injEq, core.result.Result.Ok.injEq] at hwhole
    exact ⟨.Ignore, _, none, .Ignore, ignore_run snd _ init, ignore_byte _ _ _, by simp [hwhole]⟩
  · have hf0 : f0 = .Body 0#usize (Array.repeat 30#usize 0#u8) := by
      have hz2 : ¬ (fl = 0#usize) := fun h => hz (by simp [h])
      simp [ndp.option_fixed.Fields.body, hfl, hz2] at hbody
      exact hbody.symm
    subst hf0
    by_cases hend : fl.val = init.length + 1
    · obtain ⟨a1, arr1, ha1, harr1, hrun⟩ :=
        gather_run sized snd fl hfl h30 init 0#usize _ (by simp; omega)
      obtain ⟨sl, hsl, hlast⟩ := gather_last sized last snd a1 fl arr1 hfl (by simp at ha1; omega) h30
      have hsl2 : sl = fields := by
        apply Slice.ext
        rw [hsl, hfields, take_set_succ _ _ _ (by simp at ha1 ⊢; omega), harr1]
        simp [← hend]
      subst hsl2
      refine ⟨_, _, some found, .Ignore, hrun, ?_, rfl⟩
      rw [hlast, hwhole]
      simp
    · -- the fixed fields end before the last octet
      have hlt : fl.val < init.length + 1 := by omega
      have hsplit : init = init.take (fl.val - 1) ++ [init.getD (fl.val - 1) 0#u8] ++ init.drop fl.val := by
        rw [List.append_assoc]
        have h1 := take_snoc init (fl.val - 1) (by omega)
        rw [show fl.val - 1 + 1 = fl.val by omega] at h1
        rw [← List.append_assoc, ← h1, List.take_append_drop]
      obtain ⟨a1, arr1, ha1, harr1, hrun⟩ :=
        gather_run sized snd fl hfl h30 (init.take (fl.val - 1)) 0#usize _ (by simp; omega)
      obtain ⟨sl, hsl, hlast⟩ := gather_last sized (init.getD (fl.val - 1) 0#u8) snd a1 fl arr1 hfl
        (by simp at ha1; omega) h30
      have hsl2 : sl = fields := by
        apply Slice.ext
        have h1 := take_snoc init (fl.val - 1) (by omega)
        rw [show fl.val - 1 + 1 = fl.val by omega] at h1
        rw [hsl, hfields, take_set_succ _ _ _ (by simp at ha1 ⊢; omega), harr1,
          List.take_append_of_le_length (by omega), h1]
        simp
      subst hsl2
      refine ⟨.Ignore, found, none, .Ignore, ?_, ignore_byte _ _ _, rfl⟩
      rw [hsplit, frun_append, frun_append, hrun]
      simp only [bind_ok]
      simp only [frun, hlast, hwhole, bind_ok]
      simp [ignore_run]

#print axioms fields_whole

/-- Body octets before the last: counted, summed, and through the fixed
fields as `frun` takes them. -/
theorem feed_mid (l : List U8) : ∀ (v : ndp.Message R) (f1 : ndp.option_fixed.Fields)
    (o1 : ndp.NdOption),
    v.done = false → v.out = none → v.header_done = true → 2 ≤ v.option_have.val →
    v.option_have.val + l.length < v.option_size.val → v.total.val + l.length ≤ MAX →
    frun v.sending v.option_fields v.option l = ok (.Ok (f1, o1)) →
    ∃ t c : Usize, t.val = v.total.val + l.length ∧ c.val = v.option_have.val + l.length ∧
      feed inst v l = ok { v with
        sum := l.foldl ibyte v.sum
        total := t
        option_have := c
        option := o1
        option_fields := f1 } := by
  induction l with
  | nil =>
    intro v f1 o1 _ _ _ _ _ _ hrun
    simp only [frun, ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨v.total, v.option_have, by simp, by simp, rfl⟩
  | cons b l ih =>
    intro v f1 o1 hnf hout hhd hh2 hlt hroom hrun
    simp only [frun] at hrun
    cases hb : ndp.option_fixed.Fields.byte v.option_fields v.option b v.sending with
    | ret pair =>
      obtain ⟨r, f⟩ := pair
      rw [hb, bind_ok] at hrun
      cases r with
      | Err e => simp at hrun
      | Ok r1 =>
        obtain ⟨t, c, ht, hc, hbyte⟩ := byte_body_mid inst v b r1 f hnf hout hhd hh2
          (by simp at hlt; omega) (by simp at hroom; omega) hb
        obtain ⟨t2, c2, ht2, hc2, hfeed⟩ := ih (afterBody v b t c (r1.getD v.option) f) f1 o1
          hnf hout hhd (by simp [afterBody, counted]; omega)
          (by simp [afterBody, counted] at *; omega) (by simp [afterBody, counted] at *; omega)
          hrun
        refine ⟨t2, c2, by simp [afterBody, counted] at ht2; simp; omega,
          by simp [afterBody, counted] at hc2; simp; omega, ?_⟩
        rw [feed_cons, hbyte, bind_ok, hfeed]
        rfl
    | vis e k => rw [hb] at hrun; simp at hrun
    | div => rw [hb] at hrun; simp at hrun

#print axioms feed_mid

theorem body_spec (o : ndp.NdOption) : ∃ f, ndp.option_fixed.Fields.body o = ok f := by
  obtain ⟨fl, hfl, -, -⟩ := fixed_len_spec o
  unfold ndp.option_fixed.Fields.body
  rw [hfl, bind_ok]
  split <;> exact ⟨_, rfl⟩

/-- A whole option through the byte path, when its octets are all there and
the checks take it: the state `run_option` leaves. -/
theorem feed_option (s : ndp.Message R) (k u last : U8) (init : List U8)
    (started sized found o2 : ndp.NdOption) (size fl : Usize) (deliver : Bool)
    (fields : Slice U8)
    (hnf : s.done = false) (hout : s.out = none) (hhd : s.header_done = true)
    (hhave : s.option_have = 0#usize) (hroom : s.total.val + size.val ≤ MAX)
    (hstart : ndp.option_started s.envelope.source s.header k = ok (.Ok started))
    (hsized : ndp.option_sized s.sending s.header started s.total k u = ok (.Ok (sized, size)))
    (hbig : 8 ≤ size.val) (hlen : init.length + 3 = size.val)
    (hfl : ndp.option_fixed.fixed_len sized = ok fl) (hle : fl.val ≤ init.length + 1)
    (hfields : fields.val = (init ++ [last]).take fl.val)
    (hwhole : ndp.option_fixed.whole sized fields s.sending = ok (some (.Ok found)))
    (hdel : ndp.delivered inst s.receiver s.header found = ok (.Ok (o2, deliver))) :
    ∃ t : Usize, t.val = s.total.val + size.val ∧
      feed inst s (k :: u :: (init ++ [last])) = ok { s with
        sum := (k :: u :: (init ++ [last])).foldl ibyte s.sum
        total := t
        option := o2
        option_have := 0#usize
        option_size := size
        option_start := s.total
        option_fields := .Ignore
        out := if deliver then some (.Ok (.More (.Option o2))) else s.out } := by
  obtain ⟨fl2, hfl2, h30, -⟩ := fixed_len_spec sized
  rw [hfl] at hfl2
  simp only [ok.injEq] at hfl2
  subst hfl2
  have two : (2#usize : Usize).val = 2 := rfl
  obtain ⟨t1, ht1, hk⟩ := byte_kind inst s k started hnf hout hhd hhave (by omega) hstart
  obtain ⟨f0, hbody⟩ := body_spec sized
  obtain ⟨t2, ht2, hu⟩ := byte_length inst (afterKind s k t1 started) u k sized size f0
    hnf hout hhd rfl rfl (by show t1.val < MAX; omega)
    (by simpa [afterKind, counted] using hsized) hbig hbody
  have e2 : t2.val = t1.val + 1 := ht2
  obtain ⟨f1, o1, r, f2, hrun, hlastb, hr⟩ :=
    fields_whole s.sending sized found fl f0 init last hfl h30 hbody hle fields hfields hwhole
  obtain ⟨t3, c3, ht3, hc3, hmid⟩ := feed_mid inst init
    (afterLength (afterKind s k t1 started) u t2 sized size f0) f1 o1 hnf hout hhd
    (by show 2 ≤ (2#usize : Usize).val; omega)
    (by show (2#usize : Usize).val + init.length < size.val; omega)
    (by show t2.val + init.length ≤ MAX; omega)
    (by simpa [afterLength, afterKind, counted] using hrun)
  have e3 : t3.val = t2.val + init.length := ht3
  have f3 : c3.val = 2 + init.length := by rw [hc3]; rfl
  obtain ⟨t4, ht4, hl⟩ := byte_body_last inst
    { afterLength (afterKind s k t1 started) u t2 sized size f0 with
      sum := init.foldl ibyte (afterLength (afterKind s k t1 started) u t2 sized size f0).sum
      total := t3
      option_have := c3
      option := o1
      option_fields := f1 }
    last r f2 o2 deliver hnf hout hhd
    (by show 2 ≤ c3.val; omega) (by show c3.val + 1 = size.val; omega)
    (by show t3.val < MAX; omega)
    (by simpa [afterLength, afterKind, counted] using hlastb)
    (by simpa [afterLength, afterKind, counted, hr] using hdel)
  have e4 : t4.val = t3.val + 1 := ht4
  refine ⟨t4, by omega, ?_⟩
  rw [feed_cons, hk, bind_ok, feed_cons, hu, bind_ok, feed_append, hmid, bind_ok, feed_cons,
    hl, bind_ok, feed_nil]
  simp [afterLength, afterKind, counted, List.foldl_append]

#print axioms feed_option

/-- What `deliver_option` needs from the receiver: its role and MTU
answer. -/
def Answers (receiver : Option R) : Prop :=
  ∀ v, receiver = some v → (∃ r, inst.role v = ok r) ∧ ∃ m, inst.configured_mtu v = ok m

theorem deliver_option_total (header : ndp.Header) (option : ndp.NdOption) (role : ndp.Role)
    (mtu : Option U32) : ∃ b, ndp.deliver_option header option role mtu = ok b := by
  obtain ⟨t, ht, -⟩ := LinkNdOptions.option_type_spec option
  unfold ndp.deliver_option
  rw [ht, bind_ok, LinkNdOptions.uses_option_spec, bind_ok]
  split
  · cases option with
    | PrefixInformation info =>
      obtain ⟨e, he⟩ := LinkNdDerived.role_eq role .Host |>.imp fun _ h => h.1
      obtain ⟨v, hv, -⟩ := Library.ok_of_spec (U128.ShiftRight_IScalar_spec info.prefix
        (118#i32 : I32) (by decide) (by decide))
      simp only [he, hv, bind_ok]
      split <;> exact ⟨_, rfl⟩
    | Mtu m =>
      obtain ⟨e, he⟩ := LinkNdDerived.role_eq role .Host |>.imp fun _ h => h.1
      simp only [he, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · cases mtu with
        | none => exact ⟨_, rfl⟩
        | some limit => simp only; split <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem delivered_total (receiver : Option R) (hans : Answers inst receiver)
    (header : ndp.Header) (o : ndp.NdOption) :
    ∃ r, ndp.delivered inst receiver header o = ok r := by
  unfold ndp.delivered
  cases hr : receiver with
  | none => exact ⟨_, rfl⟩
  | some v =>
    obtain ⟨⟨role, hrole⟩, ⟨m, hm⟩⟩ := hans v hr
    obtain ⟨res, hres⟩ := LinkNdPrefix.received_option_total header o
    simp only [hres, bind_ok]
    cases res with
    | Err e => exact ⟨.Err e, by simp⟩
    | Ok o1 =>
      obtain ⟨b, hb⟩ := deliver_option_total header o1 role m
      exact ⟨.Ok (o1, b), by simp [hrole, hm, hb]⟩

#print axioms delivered_total

theorem option_started_total (src : U128) (h : ndp.Header) (k : U8) :
    ∃ r, ndp.option_started src h k = ok r := by
  unfold ndp.option_started
  split
  · cases h <;> simp only [bind_ok] <;> split <;> exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

set_option linter.unusedSimpArgs false in
theorem option_sized_total (snd : Bool) (h : ndp.Header) (o : ndp.NdOption) (start : Usize)
    (k u : U8) : ∃ r, ndp.option_sized snd h o start k u = ok r := by
  unfold ndp.option_sized
  cases hm : Usize.checked_mul (core.convert.num.FromUsizeU8.from u) 8#usize with
  | none =>
    cases snd <;> simp [hm, LinkNdOptions.option_shape_spec, LinkNdOptions.receive_option_spec,
      lift, core.option.Option.ok_or] <;> split_ifs <;> simp
  | some m =>
    cases ha : Usize.checked_add start m <;>
    cases ha8 : Usize.checked_add start 8#usize <;>
    cases ha2 : Usize.checked_add start 2#usize <;>
    cases snd <;> cases o <;>
    simp [hm, ha, ha8, ha2, LinkNdOptions.option_shape_spec, LinkNdOptions.receive_option_spec,
      lift, core.option.Option.ok_or] <;> split_ifs <;> simp

#print axioms option_sized_total

/-! ### The fixed-field reads of the option bodies return -/

local notation "LinkRead" =>
  ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw
local notation "LinkWires" =>
  ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutWritesPairArrayU86TupleFlawSeenPartsPairArrayU86Tuple
local notation "PrefixRead" =>
  ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw
local notation "PrefixWires" =>
  ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU32BePairIntU32BePairIntU32BePairArrayU816TupleFlawSeenPartsPairU8PairU8PairU32PairU32PairU32PairArrayU816Tuple
local notation "MtuRead" =>
  ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw
local notation "MtuWires" =>
  ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU32BeTupleFlawSeenPartsPairU16PairU32Tuple
local notation "RedirectRead" =>
  ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw
local notation "RedirectWires" =>
  ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU32BeTupleFlawSeenPartsPairU16PairU32Tuple

theorem link_read_returns (bytes : Slice U8) : ∃ o, ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw.read bytes = ok o := by
  have hg : Gives (ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw.read bytes) (fun _ => True) := by
    show Gives (ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw.read bytes) _
    unfold ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw.read
    have hopens : ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutWritesPairArrayU86TupleFlawSeenPartsPairArrayU86Tuple.OPENS = ok 0#u64 := by
      simp [ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutWritesPairArrayU86TupleFlawSeenPartsPairArrayU86Tuple.OPENS,
        lift, zero_shl_u32]
    rw [hopens, bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hsz := record_size_of LinkWires ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw.EMPTY (ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw.EMPTY.address, ()) _ rfl
      (wires_pair_size _ _ _ _ _ _ (array_size ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw.EMPTY.address).1 wires_unit_size)
    rw [show ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw.size ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw.EMPTY = layout.record_size LinkWires ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutLayoutALinkBodyFlawRecordLinkBodyFlawSeenPartsPutArray6Flaw.EMPTY
      from rfl, hsz, bind_ok]
    split
    · exact gives_none _
    refine gives_bind
      (pair_read_gives _ _ (array_read_sound 6#usize) (fun _ _ => rfl) bytes 0#usize _ fun n1 =>
        tuple_read_gives bytes n1)
      (gives_none _) ?_
    rintro ⟨⟨v0, ⟨⟩⟩, e⟩ -
    change Gives (Std.bind (ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutWritesPairArrayU86TupleFlawSeenPartsPairArrayU86Tuple.from_values (v0, ())) fun _ => _) _
    rw [show ndp.option_fixed.LinkBody.Insts.Fictionet_codecLayoutWritesPairArrayU86TupleFlawSeenPartsPairArrayU86Tuple.from_values (v0, ()) = ok ({ address := v0 } : ndp.option_fixed.LinkBody) from rfl, bind_ok]
    exact ⟨_, rfl, fun _ _ => trivial⟩
  obtain ⟨o, ho, -⟩ := hg
  exact ⟨o, ho⟩

theorem prefix_read_returns (bytes : Slice U8) : ∃ o, ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.read bytes = ok o := by
  have hg : Gives (ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.read bytes) (fun _ => True) := by
    show Gives (ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.read bytes) _
    unfold ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.read
    have hopens : ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU32BePairIntU32BePairIntU32BePairArrayU816TupleFlawSeenPartsPairU8PairU8PairU32PairU32PairU32PairArrayU816Tuple.OPENS = ok 0#u64 := by
      simp [ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU32BePairIntU32BePairIntU32BePairArrayU816TupleFlawSeenPartsPairU8PairU8PairU32PairU32PairU32PairArrayU816Tuple.OPENS,
        lift, zero_shl_u32]
    rw [hopens, bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hsz := record_size_of PrefixWires ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY
      (ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY.prefix_len, (ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY.flags,
        (ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY.valid_lifetime, (ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY.preferred_lifetime,
          (ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY.reserved, (ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY.prefix, ())))))) _ rfl
      (wires_pair_size _ _ _ _ _ _ (u8_size ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY.prefix_len).1
        (wires_pair_size _ _ _ _ _ _ (u8_size ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY.flags).1
          (wires_pair_size _ _ _ _ _ _ (int32_size _ _)
            (wires_pair_size _ _ _ _ _ _ (int32_size _ _)
              (wires_pair_size _ _ _ _ _ _ (int32_size _ _)
                (wires_pair_size _ _ _ _ _ _ (array_size ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY.prefix).1
                  wires_unit_size))))))
    rw [show ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.size ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY = layout.record_size PrefixWires ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutLayoutAPrefixBodyFlawRecordPrefixBodyFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe4SeqPutUintBe4SeqPutUintBe4PutArray16Flaw.EMPTY
      from rfl, hsz, bind_ok]
    split
    · exact gives_none _
    refine gives_bind
      (pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes 0#usize _ fun n1 =>
        pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes n1 _ fun n2 =>
        pair_read_gives _ _ u32_be_read_sound (fun _ _ => rfl) bytes n2 _ fun n3 =>
        pair_read_gives _ _ u32_be_read_sound (fun _ _ => rfl) bytes n3 _ fun n4 =>
        pair_read_gives _ _ u32_be_read_sound (fun _ _ => rfl) bytes n4 _ fun n5 =>
        pair_read_gives _ _ (array_read_sound 16#usize) (fun _ _ => rfl) bytes n5 _ fun n6 =>
          tuple_read_gives bytes n6)
      (gives_none _) ?_
    rintro ⟨⟨v0, v1, v2, v3, v4, v5, ⟨⟩⟩, e⟩ -
    change Gives (Std.bind (ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU32BePairIntU32BePairIntU32BePairArrayU816TupleFlawSeenPartsPairU8PairU8PairU32PairU32PairU32PairArrayU816Tuple.from_values (v0, (v1, (v2, (v3, (v4, (v5, ()))))))) fun _ => _) _
    rw [show ndp.option_fixed.PrefixBody.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU32BePairIntU32BePairIntU32BePairArrayU816TupleFlawSeenPartsPairU8PairU8PairU32PairU32PairU32PairArrayU816Tuple.from_values (v0, (v1, (v2, (v3, (v4, (v5, ())))))) = ok ({ prefix_len := v0, flags := v1, valid_lifetime := v2, preferred_lifetime := v3, reserved := v4, «prefix» := v5 } : ndp.option_fixed.PrefixBody) from rfl, bind_ok]
    exact ⟨_, rfl, fun _ _ => trivial⟩
  obtain ⟨o, ho, -⟩ := hg
  exact ⟨o, ho⟩

theorem mtu_read_returns (bytes : Slice U8) : ∃ o, ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.read bytes = ok o := by
  have hg : Gives (ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.read bytes) (fun _ => True) := by
    show Gives (ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.read bytes) _
    unfold ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.read
    have hopens : ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU32BeTupleFlawSeenPartsPairU16PairU32Tuple.OPENS = ok 0#u64 := by
      simp [ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU32BeTupleFlawSeenPartsPairU16PairU32Tuple.OPENS,
        lift, zero_shl_u32]
    rw [hopens, bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hsz := record_size_of MtuWires ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.EMPTY
      (ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.EMPTY.reserved, (ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.EMPTY.mtu, ())) _ rfl
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
        (wires_pair_size _ _ _ _ _ _ (int32_size _ _) wires_unit_size))
    rw [show ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.size ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.EMPTY = layout.record_size MtuWires ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutLayoutAMtuBodyFlawRecordMtuBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.EMPTY
      from rfl, hsz, bind_ok]
    split
    · exact gives_none _
    refine gives_bind
      (pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes 0#usize _ fun n1 =>
        pair_read_gives _ _ u32_be_read_sound (fun _ _ => rfl) bytes n1 _ fun n2 =>
          tuple_read_gives bytes n2)
      (gives_none _) ?_
    rintro ⟨⟨v0, v1, ⟨⟩⟩, e⟩ -
    change Gives (Std.bind (ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU32BeTupleFlawSeenPartsPairU16PairU32Tuple.from_values (v0, (v1, ()))) fun _ => _) _
    rw [show ndp.option_fixed.MtuBody.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU32BeTupleFlawSeenPartsPairU16PairU32Tuple.from_values (v0, (v1, ())) = ok ({ reserved := v0, mtu := v1 } : ndp.option_fixed.MtuBody) from rfl, bind_ok]
    exact ⟨_, rfl, fun _ _ => trivial⟩
  obtain ⟨o, ho, -⟩ := hg
  exact ⟨o, ho⟩

theorem redirect_read_returns (bytes : Slice U8) : ∃ o, ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.read bytes = ok o := by
  have hg : Gives (ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.read bytes) (fun _ => True) := by
    show Gives (ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.read bytes) _
    unfold ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.read
    have hopens : ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU32BeTupleFlawSeenPartsPairU16PairU32Tuple.OPENS = ok 0#u64 := by
      simp [ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU32BeTupleFlawSeenPartsPairU16PairU32Tuple.OPENS,
        lift, zero_shl_u32]
    rw [hopens, bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hsz := record_size_of RedirectWires ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.EMPTY
      (ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.EMPTY.reserved, (ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.EMPTY.reserved_more, ())) _ rfl
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
        (wires_pair_size _ _ _ _ _ _ (int32_size _ _) wires_unit_size))
    rw [show ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.size ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.EMPTY = layout.record_size RedirectWires
      ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutLayoutARedirectBodyFlawRecordRedirectBodyFlawSeenPartsSeqPutUintBe2PutUintBe4Flaw.EMPTY from rfl, hsz, bind_ok]
    split
    · exact gives_none _
    refine gives_bind
      (pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes 0#usize _ fun n1 =>
        pair_read_gives _ _ u32_be_read_sound (fun _ _ => rfl) bytes n1 _ fun n2 =>
          tuple_read_gives bytes n2)
      (gives_none _) ?_
    rintro ⟨⟨v0, v1, ⟨⟩⟩, e⟩ -
    change Gives (Std.bind (ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU32BeTupleFlawSeenPartsPairU16PairU32Tuple.from_values (v0, (v1, ()))) fun _ => _) _
    rw [show ndp.option_fixed.RedirectBody.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU32BeTupleFlawSeenPartsPairU16PairU32Tuple.from_values (v0, (v1, ())) = ok ({ reserved := v0, reserved_more := v1 } : ndp.option_fixed.RedirectBody) from rfl, bind_ok]
    exact ⟨_, rfl, fun _ _ => trivial⟩
  obtain ⟨o, ho, -⟩ := hg
  exact ⟨o, ho⟩

theorem sent_prefix_total (wire : ndp.option_fixed.PrefixBody) :
    ∃ r, ndp.option_fixed.sent_prefix wire = ok r := by
  unfold ndp.option_fixed.sent_prefix
  simp only [lift, bind_ok]
  by_cases h4 : wire.prefix_len < 128#u8
  · obtain ⟨v, hv, -⟩ := LinkNdSender.host_bits_spec wire h4
    simp only [h4, ↓reduceIte, hv, bind_ok]
    split_ifs <;> exact ⟨_, rfl⟩
  · simp only [h4, ↓reduceIte]
    split_ifs <;> exact ⟨_, rfl⟩


theorem prefix_total (wire : ndp.option_fixed.PrefixBody) (snd : Bool) :
    ∃ r, ndp.option_fixed.prefix wire snd = ok r := by
  unfold ndp.option_fixed.prefix
  obtain ⟨r, hr⟩ := sent_prefix_total wire
  cases snd
  · simp [lift]
  · cases r <;> simp [hr, lift]

/-- `whole` returns on every body. -/
theorem option_whole_returns (o : ndp.NdOption) (body : Slice U8) (snd : Bool) :
    ∃ r, ndp.option_fixed.whole o body snd = ok r := by
  unfold ndp.option_fixed.whole
  cases o with
  | SourceLinkLayer a =>
    obtain ⟨r, hr⟩ := link_read_returns body
    rcases r with _ | ⟨w, n⟩ <;> simp [hr, ndp.option_fixed.link]
  | TargetLinkLayer a =>
    obtain ⟨r, hr⟩ := link_read_returns body
    rcases r with _ | ⟨w, n⟩ <;> simp [hr, ndp.option_fixed.link]
  | PrefixInformation p =>
    obtain ⟨r, hr⟩ := prefix_read_returns body
    rcases r with _ | ⟨w, n⟩
    · simp [hr]
    · obtain ⟨r2, hr2⟩ := prefix_total w snd
      simp [hr, hr2]
  | RedirectedHeader sp =>
    obtain ⟨r, hr⟩ := redirect_read_returns body
    rcases r with _ | ⟨w, n⟩
    · simp [hr]
    · cases hred : ndp.option_fixed.redirect w snd with
      | ret x => rcases x with _ | _ <;> simp [hr, hred]
      | vis e k => exfalso; revert hred; unfold ndp.option_fixed.redirect; split <;> simp; split_ifs <;> simp
      | div => exfalso; revert hred; unfold ndp.option_fixed.redirect; split <;> simp; split_ifs <;> simp
  | Mtu m =>
    obtain ⟨r, hr⟩ := mtu_read_returns body
    rcases r with _ | ⟨w, n⟩
    · simp [hr]
    · cases hm : ndp.option_fixed.mtu w snd with
      | ret x => simp [hr, hm]
      | vis e k => exfalso; revert hm; unfold ndp.option_fixed.mtu; split <;> simp; split_ifs <;> simp
      | div => exfalso; revert hm; unfold ndp.option_fixed.mtu; split <;> simp; split_ifs <;> simp
  | Unknown k sp => exact ⟨_, rfl⟩

#print axioms option_whole_returns

/-- What the run loop needs of the state a step leaves. -/
def Continues (s u : ndp.Message R) : Prop :=
  u.done = false ∧ u.receiver = s.receiver ∧
    (u.out.isSome = true ∨
      (u.out = none ∧ u.header_done = true ∧ u.option_have = 0#usize))

set_option linter.unusedSimpArgs false in
/-- `run_option` takes nothing, or exactly the octets of one option that the
byte path takes to read it and that the checks accept, and leaves the same
state. -/
theorem run_option_spec (s : ndp.Message R) (bytes : Slice U8)
    (hans : Answers inst s.receiver)
    (hnf : s.done = false) (hout : s.out = none) (hhd : s.header_done = true)
    (hhave : s.option_have = 0#usize) :
    ∃ o u, ndp.Message.run_option inst s bytes = ok (o, u) ∧ (o = none → u = s) ∧
      ∀ n, o = some n → 0 < n.val ∧ n.val ≤ bytes.val.length ∧
        feed inst s (bytes.val.take n.val) = ok u ∧ Continues s u := by
  have none_case : ndp.Message.run_option inst s bytes = ok (none, s) →
      ∃ o u, ndp.Message.run_option inst s bytes = ok (o, u) ∧ (o = none → u = s) ∧
      ∀ n, o = some n → 0 < n.val ∧ n.val ≤ bytes.val.length ∧
        feed inst s (bytes.val.take n.val) = ok u ∧ Continues s u :=
    fun h => ⟨none, s, h, fun _ => rfl, by simp⟩
  by_cases hshort : bytes.val.length < 2
  · apply none_case
    have : Slice.len bytes < 2#usize := by scalar_tac
    simp [ndp.Message.run_option, this]
  have hlong : ¬ (Slice.len bytes < 2#usize) := by scalar_tac
  obtain ⟨k, u, rest, hb⟩ : ∃ k u rest, bytes.val = k :: u :: rest := by
    match h : bytes.val with
    | [] => simp [h] at hshort
    | [_] => simp [h] at hshort
    | k :: u :: rest => exact ⟨k, u, rest, rfl⟩
  have hk : Slice.index_usize bytes 0#usize = ok k := by simp [Slice.index_usize, hb]
  have hu : Slice.index_usize bytes 1#usize = ok u := by simp [Slice.index_usize, hb]
  obtain ⟨rs, hst⟩ := option_started_total s.envelope.source s.header k
  rcases rs with started | e
  swap
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst]
  obtain ⟨rz, hsz⟩ := option_sized_total s.sending s.header started s.total k u
  rcases rz with ⟨sized, size⟩ | e
  swap
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz]
  by_cases hsmall : size.val < 8
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hsmall]
  have hbig : 8 ≤ size.val := by omega
  cases hadd : Usize.checked_add s.total size with
  | none =>
    apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hsmall, lift, hadd]
  | some total =>
  have htotal := checked_add_some _ _ _ hadd
  have hr : U32.rMax = MAX := rfl
  by_cases hmax : MAX < total.val
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hsmall, lift, hadd, max_message, hr, hmax]
  have hfits : total.val ≤ MAX := by omega
  by_cases hlen : bytes.val.length < size.val
  · apply none_case
    have : ¬ (size ≤ bytes.length) := by scalar_tac
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hsmall, lift, hadd, max_message, hr, hfits,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, this]
  have hlen' : size.val ≤ bytes.val.length := by omega
  obtain ⟨whole, hwv⟩ : ∃ w : Slice U8, w.val = bytes.val.take size.val :=
    ⟨Slice.from (bytes.val.take size.val) (by have := bytes.property; simp),
      Slice.from_val _ _⟩
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
      { «end» := size } = ok (some whole) := by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      show size ≤ bytes.length by scalar_tac, ↓reduceIte]
    congr 2
    apply Slice.ext
    simp [hwv, List.slice]
  have hb2 : bytes.val.take size.val = k :: u :: (rest.take (size.val - 2)) := by
    rw [hb]
    obtain ⟨m, hm⟩ : ∃ m, size.val = m + 2 := ⟨size.val - 2, by omega⟩
    rw [hm]
    simp
  obtain ⟨body, hbv⟩ : ∃ b : Slice U8, b.val = rest.take (size.val - 2) :=
    ⟨Slice.from (rest.take (size.val - 2)) (by
      have := bytes.property; simp [Slice.length, hb] at this ⊢; omega), Slice.from_val _ _⟩
  have hbl : body.val.length = size.val - 2 := by
    rw [hbv]
    have : rest.length + 2 = bytes.val.length := by simp [hb]
    simp; omega
  have hget2 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) whole
      { start := 2#usize } = ok (some body) := by
    have h2 : (2#usize : Usize) ≤ whole.length := by
      show 2 ≤ whole.val.length
      rw [hwv]; simp; omega
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, h2,
      ↓reduceIte]
    congr 2
    apply Slice.ext
    simp [Slice.drop, hwv, hbv, hb2]
  obtain ⟨fl, hfl, h30, -⟩ := fixed_len_spec sized
  by_cases hfit : size.val - 2 < fl.val
  · apply none_case
    have hnone : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) body
        { «end» := fl } = ok none := by
      have : ¬ (fl ≤ body.length) := by
        intro h; have : fl.val ≤ body.val.length := h; omega
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, this]
    have hbigv : ¬ (size.val < 8) := by omega
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hfits, hget, hget2,
      hfl, hnone]
  have hfit' : fl.val ≤ size.val - 2 := by omega
  obtain ⟨fields, hfv⟩ : ∃ f : Slice U8, f.val = body.val.take fl.val :=
    ⟨Slice.from (body.val.take fl.val) (by simp), Slice.from_val _ _⟩
  have hget3 : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) body
      { «end» := fl } = ok (some fields) := by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      show fl ≤ body.length by (show fl.val ≤ body.val.length; omega), ↓reduceIte]
    congr 2
    apply Slice.ext
    simp [hfv, List.slice]
  have hbigv : ¬ (size.val < 8) := by omega
  obtain ⟨ow, how⟩ := option_whole_returns sized fields s.sending
  rcases ow with _ | (found | e)
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hfits, hget, hget2,
      hfl, hget3, how]
  swap
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hfits, hget, hget2,
      hfl, hget3, how]
  obtain ⟨rd, hrd⟩ := delivered_total inst s.receiver hans s.header found
  rcases rd with ⟨o2, deliver⟩ | e
  swap
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hfits, hget, hget2,
      hfl, hget3, how, ndp.Message.delivered, hrd]
  obtain ⟨cnt, hrun⟩ := LinkNdChecksum.run_ok s.sum whole
  rw [hwv] at hrun
  let final : ndp.Message R := { s with
    sum := (bytes.val.take size.val).foldl ibyte s.sum
    total := total
    option := o2
    option_have := 0#usize
    option_size := size
    option_start := s.total
    option_fields := .Ignore
    out := if deliver then some (.Ok (.More (.Option o2))) else s.out }
  refine ⟨some size, final, ?_, by simp, ?_⟩
  · cases deliver <;>
      simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hfits, hget, hget2,
        hfl, hget3, how, ndp.Message.delivered, hrd, hrun, final, hout]
  rintro n ⟨⟩
  refine ⟨by omega, hlen', ?_, ?_⟩
  · -- the octets of the option, as the byte path takes them
    have h1 := take_snoc body.val (size.val - 3) (by omega)
    rw [show size.val - 3 + 1 = size.val - 2 by omega, List.take_of_length_le (by omega)] at h1
    have hsplit : bytes.val.take size.val =
        k :: u :: ((body.val.take (size.val - 3)) ++ [body.val.getD (size.val - 3) 0#u8]) := by
      rw [hb2, ← h1, hbv]
    have hinit : (body.val.take (size.val - 3)).length + 3 = size.val := by
      simp; omega
    have hfields : fields.val =
        ((body.val.take (size.val - 3)) ++ [body.val.getD (size.val - 3) 0#u8]).take fl.val := by
      rw [← h1, hfv]
    obtain ⟨t, ht, hfeed⟩ := feed_option inst s k u (body.val.getD (size.val - 3) 0#u8)
      (body.val.take (size.val - 3)) started sized found o2 size fl deliver fields
      hnf hout hhd hhave (by omega) hst hsz hbig hinit hfl (by simp; omega) hfields how hrd
    rw [hsplit, hfeed]
    have htt : t = total := UScalar.eq_of_val_eq (by omega)
    subst htt
    rw [← hsplit]
  · refine ⟨hnf, rfl, ?_⟩
    cases deliver
    · exact Or.inr ⟨by simp [final, hout], by simp [final, hhd], rfl⟩
    · exact Or.inl (by simp [final])

#print axioms run_option_spec

/-! ## The run loop -/

theorem take_add_drop (l : List U8) (a n : Nat) :
    l.take (a + n) = l.take a ++ (l.drop a).take n := by
  rw [List.take_add]

set_option linter.unusedSimpArgs false in
/-- The loop of `run`: from any state the byte path reaches on a prefix of
`bytes`, it stops after a longer prefix, and leaves the state the byte
path reaches on it. -/
theorem loop_spec (rx : Link.Nd.Receiver) (s : ndp.Message R) (bytes : Slice U8)
    (hrx : ∀ v, s.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx)
    (hans : Answers inst s.receiver) :
    ∀ (m : Nat) (u : ndp.Message R) (taken : Usize), bytes.val.length - taken.val = m →
      taken.val ≤ bytes.val.length → feed inst s (bytes.val.take taken.val) = ok u →
      u.receiver = s.receiver →
      ∃ n t, ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop inst u bytes taken =
        ok (n, t) ∧ taken.val ≤ n.val ∧ n.val ≤ bytes.val.length ∧
        feed inst s (bytes.val.take n.val) = ok t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro u taken hm hle hfeed hrec
  rw [ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop]
  rw [full_spec]
  cases hfull : (u.done || u.out.isSome)
  swap
  · exact ⟨taken, u, by simp, le_refl _, hle, hfeed⟩
  have hnf : u.done = false := by simp at hfull; exact hfull.1
  have hout : u.out = none := by
    simp at hfull
    cases h : u.out with
    | none => rfl
    | some x => simp [h] at hfull
  have hrest : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
      { start := taken } =
      ok (some (bytes.drop taken)) := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      show taken ≤ bytes.length by (show taken.val ≤ bytes.val.length; exact hle)]
  have hdrop : (bytes.drop taken).val = bytes.val.drop taken.val := by simp [Slice.drop]
  -- after a step that takes `size` octets
  have next : ∀ (size : Usize) (u' : ndp.Message R), 0 < size.val →
      size.val ≤ (bytes.drop taken).val.length →
      feed inst u ((bytes.drop taken).val.take size.val) = ok u' → u'.receiver = s.receiver →
      ∃ t1 : Usize, taken + size = ok t1 ∧ ∃ n t,
        ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop inst u' bytes t1 = ok (n, t) ∧
        taken.val ≤ n.val ∧ n.val ≤ bytes.val.length ∧
        feed inst s (bytes.val.take n.val) = ok t := by
    intro size u' hpos hlen hf hr
    rw [hdrop] at hlen hf
    simp at hlen
    obtain ⟨t1, ht1, hv⟩ := Library.ok_of_spec (UScalar.add_spec (x := taken) (y := size)
      (by have := bytes.property; scalar_tac))
    have hfeed1 : feed inst s (bytes.val.take t1.val) = ok u' := by
      rw [hv, take_add_drop, feed_append, hfeed, bind_ok, hf]
    obtain ⟨n, t, hrun, hn1, hn2, hn3⟩ := ih (bytes.val.length - t1.val) (by omega) u' t1 rfl
      (by omega) hfeed1 hr
    exact ⟨t1, ht1, n, t, hrun, by omega, hn2, hn3⟩
  by_cases hhd : u.header_done
  · by_cases hhave : u.option_have = 0#usize
    · obtain ⟨o, u', hro, hnone, hsome⟩ :=
        run_option_spec inst u (bytes.drop taken) (hrec ▸ hans) hnf hout hhd hhave
      cases o with
      | none =>
        have hu := hnone rfl
        subst hu
        exact ⟨taken, u', by simp [hrest, hhd, hhave, hro], le_refl _, hle, hfeed⟩
      | some size =>
        obtain ⟨hpos, hlen, hf, ⟨-, hr, -⟩⟩ := hsome size rfl
        obtain ⟨t1, ht1, n, t, hrun, h1, h2, h3⟩ := next size u' hpos hlen hf (hr.trans hrec)
        exact ⟨n, t, by simp [hrest, hhd, hhave, hro, ht1, hrun], h1, h2, h3⟩
    · exact ⟨taken, u, by simp [hrest, hhd, hhave], le_refl _, hle, hfeed⟩
  · have hhd' : u.header_done = false := by simpa using hhd
    cases hfix : u.fixed with
    | Start =>
      obtain ⟨o, u', hro, hnone, hsome⟩ := run_header_spec inst rx u (bytes.drop taken)
        (hrec ▸ hrx) hnf hout hhd' hfix
      cases o with
      | none =>
        have hu' := hnone rfl
        subst hu'
        exact ⟨taken, u', by simp [hrest, hhd', hfix, hro, ndp.fixed.Fixed.is_start], le_refl _, hle, hfeed⟩
      | some size =>
        obtain ⟨hpos, hlen, hf, -, hr⟩ := hsome size rfl
        obtain ⟨t1, ht1, n, t, hrun, h1, h2, h3⟩ := next size u' hpos hlen hf (hr.trans hrec)
        exact ⟨n, t, by simp [hrest, hhd', hfix, hro, ht1, hrun, ndp.fixed.Fixed.is_start], h1, h2, h3⟩
    | Solicitation p =>
      exact ⟨taken, u, by simp [hrest, hhd', hfix, ndp.fixed.Fixed.is_start], le_refl _, hle, hfeed⟩
    | Advertisement p =>
      exact ⟨taken, u, by simp [hrest, hhd', hfix, ndp.fixed.Fixed.is_start], le_refl _, hle, hfeed⟩
    | Neighbor p =>
      exact ⟨taken, u, by simp [hrest, hhd', hfix, ndp.fixed.Fixed.is_start], le_refl _, hle, hfeed⟩
    | Redirect p =>
      exact ⟨taken, u, by simp [hrest, hhd', hfix, ndp.fixed.Fixed.is_start], le_refl _, hle, hfeed⟩

#print axioms loop_spec

/-- `Message::run` is the byte path: it takes a prefix of `bytes`, and the
state it leaves is the state `Bytewise::byte` leaves taking that prefix one
octet at a time, for a receiver whose methods answer (`ReceiverCalls`, and
its configured MTU). -/
theorem run_spec (rx : Link.Nd.Receiver) (s : ndp.Message R) (bytes : Slice U8)
    (hrx : ∀ v, s.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx)
    (hans : Answers inst s.receiver) :
    ∃ n t, ndp.Message.Insts.Fictionet_codecParseBytewise.run inst s bytes = ok (n, t) ∧
      n.val ≤ bytes.val.length ∧ feed inst s (bytes.val.take n.val) = ok t := by
  obtain ⟨n, t, h, -, h2, h3⟩ := loop_spec inst rx s bytes hrx hans _ s 0#usize rfl
    (by simp) (by simp [feed]) rfl
  exact ⟨n, t, h, h2, h3⟩

#print axioms run_spec

end

end LinkNdRun
