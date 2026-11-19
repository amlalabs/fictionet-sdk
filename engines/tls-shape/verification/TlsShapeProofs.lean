module

public import FictionetEngineTlsShape
public import BuffersProofs

@[expose] public section

/-! # First proofs over the translated TLS record and reassembly paths

One theorem per translated function, over the Aeneas translation of
`engines/tls-shape/src/lib.rs`. A caller's theorem uses its callees'
theorems. The AEAD, transcript hash and handshake handler are parameters.
The only facts used about them are `SealKeepsLength`, `OpenKeepsLength`,
`AbsorbOk` and `MessageOk`: they do not panic and keep buffer lengths. The
`testing` stand-ins meet them (`Stand`), so no theorem rests on a
hypothesis nothing satisfies. Nothing here is about cryptographic strength.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tls_shape

namespace TlsShapeProofs

/-! ## Layout helpers -/

theorem numBits_gt : 8 < System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> simp [*]

theorem zero_loop_spec (record : Slice U8) (stop pos : Usize) (h : stop.val ≤ record.length) :
    zero_loop record stop pos ⦃ r => r.length = record.length ⦄ := by
  generalize hk : stop.val - pos.val = k
  induction k using Nat.strong_induction_on generalizing record pos with
  | _ k ih =>
    unfold zero_loop
    split
    · step as ⟨s, hs⟩
      step as ⟨a1, ha1⟩
      have hl : s.length = record.length := by simp [hs]
      have rest := ih (stop.val - a1.val) (by scalar_tac) s a1 (by omega) rfl
      apply WP.spec_mono rest
      intro r hr
      omega
    · simp

theorem write_header_spec (record : Slice U8) (length : Usize) (h : 5 ≤ record.length) :
    write_header record length ⦃ r => r.length = record.length ⦄ := by
  unfold write_header
  step* <;> simp_all [numBits_gt] <;> omega

theorem nonce_spec (iv : Array U8 12#usize) (sequence : U64) :
    nonce iv sequence ⦃ _ => True ⦄ := by
  unfold nonce
  step*

attribute [step] zero_loop_spec write_header_spec nonce_spec

/-! ## Sealing one record -/

/-- The AEAD contract used here: given a buffer that holds the header, the
inner plaintext and the tag, sealing does not panic and changes no length. -/
def SealKeepsLength {A : Type} (inst : Aead A) : Prop :=
  ∀ aead nonce record inner, inner.val + 21 ≤ record.length →
    inst.seal aead nonce record inner ⦃ r => r.length = record.length ⦄

/-- `seal_record`, for every input: it keeps the buffer's length; any
record it reports is `5 + content + 1 + padding + 16` octets long; and it
reports one whenever the content, padding and buffer are within limits. -/
theorem seal_record_spec {A : Type} (inst : Aead A) (sealOk : SealKeepsLength inst)
    (aead : A) (iv : Array U8 12#usize) (sequence : U64) (kind : U8) (record : Slice U8)
    (content padding : Usize) :
    seal_record inst aead iv sequence kind record content padding ⦃ r =>
      r.2.length = record.length ∧
      (∀ total, r.1 = .Ok total → total.val = content.val + padding.val + 22) ∧
      (content.val ≤ 16384 → padding.val ≤ 16384 - content.val →
        content.val + padding.val + 22 ≤ record.length → ∃ total, r.1 = .Ok total) ⦄ := by
  unfold seal_record
  simp only [PLAINTEXT_LIMIT, INNER_LIMIT, HEADER, TAG]
  have hsl := sealOk
  split
  · simp
    scalar_tac
  · step*
    step with sealOk aead n record3 inner (by simp_all; scalar_tac) as ⟨record4, h4⟩
    refine ⟨by simp_all, ?_, fun _ _ _ => ⟨total, rfl⟩⟩
    intro t ht
    simp only [core.result.Result.Ok.injEq] at ht
    subst ht
    omega


attribute [step] seal_record_spec

/-- RFC 8446 section 5.5: at the record limit, `seal` refuses and changes
neither the key nor the buffer. -/
theorem Traffic.seal_refuses {A : Type} (inst : Aead A) (self : Traffic A) (kind : U8)
    (record : Slice U8) (content padding : Usize) (h : self.limit.val ≤ self.sequence.val) :
    Traffic.seal inst self kind record content padding =
      ok (.Err .SequenceLimit, self, record) := by
  unfold Traffic.seal
  have : self.sequence >= self.limit := by scalar_tac
  simp [this]

/-- `seal`, for every input: the key's epoch, AEAD, IV and limit stay; a
sealed record has its exact length and advances the sequence number by one;
a refusal leaves the sequence number. A keyed direction below its limit
seals whenever content, padding and buffer are within limits. -/
theorem Traffic.seal_spec {A : Type} (inst : Aead A) (sealOk : SealKeepsLength inst)
    (self : Traffic A) (kind : U8) (record : Slice U8) (content padding : Usize) :
    Traffic.seal inst self kind record content padding ⦃ r =>
      r.2.2.length = record.length ∧ r.2.1.epoch = self.epoch ∧ r.2.1.aead = self.aead ∧
      r.2.1.iv = self.iv ∧ r.2.1.limit = self.limit ∧ r.2.1.secret = self.secret ∧
      (∀ total, r.1 = .Ok total →
        total.val = content.val + padding.val + 22 ∧ r.2.1.sequence.val = self.sequence.val + 1) ∧
      (∀ e, r.1 = .Err e → r.2.1.sequence = self.sequence) ∧
      (self.aead.isSome → self.sequence.val < self.limit.val → content.val ≤ 16384 →
        padding.val ≤ 16384 - content.val → content.val + padding.val + 22 ≤ record.length →
        ∃ total, r.1 = .Ok total) ⦄ := by
  unfold Traffic.seal
  split
  · simp
    intro _ hs
    scalar_tac
  · rename_i hlimit
    cases ha : self.aead with
    | none => simp
    | some a =>
      step with seal_record_spec inst sealOk a self.iv self.sequence kind record content
        padding as ⟨res, hlen, htotal, hok⟩
      obtain ⟨sealed, record2⟩ := res
      cases sealed with
      | Ok total =>
        have hs : self.sequence.val + 1 ≤ U64.max := by scalar_tac
        step as ⟨i, hi⟩
        have ht := htotal total rfl
        simp_all
      | Err e =>
        simp_all

/-! ## Opening one record -/

/-- The AEAD contract used here: given a buffer that holds the header, the
inner plaintext and the tag, opening does not panic and changes no length. -/
def OpenKeepsLength {A : Type} (inst : Aead A) : Prop :=
  ∀ aead nonce record inner, inner.val + 21 ≤ record.length →
    inst.open aead nonce record inner ⦃ r => r.2.length = record.length ⦄

/-- RFC 8446 sections 5.1, 5.2 and 5.4: a header `check_header` accepts
describes a record of `len ≤ 16645` octets inside the buffer, with an inner
plaintext of at most 2^14 + 1 octets after the five header octets and
before the sixteen tag octets. -/
theorem check_header_spec (record : Slice U8) (len : Usize) :
    check_header record len ⦃ r => ∀ inner, r = .Ok inner →
      inner.val + 21 = len.val ∧ len.val ≤ record.length ∧ 1 ≤ inner.val ∧
      inner.val ≤ 16385 ⦄ := by
  unfold check_header
  simp only [HEADER, TAG, RECORD_LIMIT, INNER_LIMIT]
  step*


attribute [step] check_header_spec

/-- RFC 8446 section 5.4: the scan for the content type stays inside the
decrypted octets: it never goes below `low` and starts at `pos`. -/
theorem content_end_loop_spec (record : Slice U8) (low pos : Usize)
    (h : pos.val ≤ record.length) :
    content_end_loop record low pos ⦃ e => e.val ≤ pos.val ∧ (low.val ≤ pos.val → low.val ≤ e.val) ∧
      (low.val < e.val → record.val[e.val - 1]! ≠ 0#u8) ⦄ := by
  have h' : pos.val ≤ record.val.length := h
  generalize hk : pos.val = k
  induction k using Nat.strong_induction_on generalizing pos with
  | _ k ih =>
    unfold content_end_loop
    split
    · rename_i hgt
      have hgt' : low.val < pos.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨b, hb⟩
      split
      · simp only [WP.spec_ok]
        rename_i hne
        refine ⟨by omega, fun _ => by omega, fun _ => ?_⟩
        have : pos.val - 1 = i.val := by omega
        rw [this, getElem!_pos record.val i.val (by omega)]
        simp_all
      · apply WP.spec_mono (ih i.val (by omega) i (by simp only [Slice.length]; omega)
          (by omega) rfl)
        intro e ⟨he1, he2, he3⟩
        exact ⟨by omega, fun _ => he2 (by omega), he3⟩
    · rename_i hle
      have hle' : pos.val ≤ low.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨by omega, fun _ => by omega, fun hlt => ?_⟩
      omega

attribute [step] content_end_loop_spec

/-- `open_record`, for every input: it keeps the buffer's length, and any
content it reports lies inside the record's inner plaintext, before the
content type octet. -/
theorem open_record_spec {A : Type} (inst : Aead A) (openOk : OpenKeepsLength inst)
    (aead : A) (iv : Array U8 12#usize) (sequence : U64) (record : Slice U8) (len : Usize) :
    open_record inst aead iv sequence record len ⦃ r =>
      r.2.length = record.length ∧
      ∀ o, r.1 = .Ok o → o.content.val + 22 ≤ len.val ∧ o.content.val ≤ 16384 ⦄ := by
  unfold open_record
  simp only [HEADER]
  step as ⟨checked, hc⟩
  cases checked with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok inner =>
    obtain ⟨h1, h2, h3, h4⟩ := hc inner rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨n⟩
    step with openOk aead n record inner (by omega) as ⟨b, record1, hres⟩
    cases b with
    | false => simp_all
    | true =>
      simp only [↓reduceIte, content_end]
      step as ⟨i, hi⟩
      step with content_end_loop_spec record1 5#usize i (by simp only [Slice.length] at *; omega)
        as ⟨e, he1, he2, _⟩
      split
      · simp_all
      · step as ⟨i1, hi1⟩
        step as ⟨k, _⟩
        step as ⟨i3, hi3⟩
        refine ⟨by simp_all, fun o ho => ?_⟩
        simp only [core.result.Result.Ok.injEq] at ho
        subst ho
        simp only []
        scalar_tac
attribute [step] open_record_spec

/-- RFC 8446 section 5.5: at the record limit, `open` refuses and changes
neither the key nor the buffer. -/
theorem Traffic.open_refuses {A : Type} (inst : Aead A) (self : Traffic A)
    (record : Slice U8) (len : Usize) (h : self.limit.val ≤ self.sequence.val) :
    Traffic.open inst self record len = ok (.Err .SequenceLimit, self, record) := by
  unfold Traffic.open
  have : self.sequence >= self.limit := by scalar_tac
  simp [this]

/-- `open`, for every input: the key's epoch, AEAD, IV, secret and limit
stay; an opened record advances the sequence number by exactly one and its
content lies within the record; a refusal leaves the sequence number. -/
theorem Traffic.open_spec {A : Type} (inst : Aead A) (openOk : OpenKeepsLength inst)
    (self : Traffic A) (record : Slice U8) (len : Usize) :
    Traffic.open inst self record len ⦃ r =>
      r.2.2.length = record.length ∧ r.2.1.epoch = self.epoch ∧ r.2.1.aead = self.aead ∧
      r.2.1.iv = self.iv ∧ r.2.1.limit = self.limit ∧ r.2.1.secret = self.secret ∧
      (∀ o, r.1 = .Ok o →
        o.content.val + 22 ≤ len.val ∧ r.2.1.sequence.val = self.sequence.val + 1) ∧
      (∀ e, r.1 = .Err e → r.2.1.sequence = self.sequence) ⦄ := by
  unfold Traffic.open
  split
  · simp
  · rename_i hlimit
    cases ha : self.aead with
    | none => simp
    | some a =>
      step with open_record_spec inst openOk a self.iv self.sequence record len
        as ⟨res, hlen, hcontent⟩
      obtain ⟨opened, record2⟩ := res
      cases opened with
      | Ok o =>
        have hs : self.sequence.val + 1 ≤ U64.max := by scalar_tac
        step as ⟨i, hi⟩
        have hc := hcontent o rfl
        simp_all
      | Err e =>
        simp_all

/-! ## Constructors -/

theorem Secret.empty_spec : Secret.empty ⦃ s => s.len = 0#u8 ⦄ := by
  unfold Secret.empty
  simp

attribute [step] Secret.empty_spec

theorem Schedule.new_spec : Schedule.new ⦃ _ => True ⦄ := by
  unfold Schedule.new
  step*

attribute [step] Schedule.new_spec

/-- RFC 8446 section 5.3: a plaintext direction holds no key and starts
at sequence zero. -/
theorem Traffic.plaintext_spec {A : Type} (inst : Aead A) :
    Traffic.plaintext inst ⦃ t =>
      t.epoch = .Plaintext ∧ t.aead = none ∧ t.sequence = 0#u64 ∧ t.limit = 0#u64 ⦄ := by
  unfold Traffic.plaintext
  step*

attribute [step] Traffic.plaintext_spec

/-- RFC 8446 section 5.3: every new traffic key starts at sequence zero. -/
theorem Traffic.keyed_spec {A : Type} (inst : Aead A) (epoch : Epoch) (aead : A)
    (iv : Array U8 12#usize) (secret : Secret) (limit : U64) :
    Traffic.keyed inst epoch aead iv secret limit ⦃ t =>
      t.epoch = epoch ∧ t.aead = some aead ∧ t.iv = iv ∧ t.secret = secret ∧
      t.sequence = 0#u64 ∧ t.limit = limit ⦄ := by
  unfold Traffic.keyed
  simp

/-- The body length the four held header octets declare. -/
def declared (r : Reassembly) : Nat :=
  r.header.val[1]!.val * 65536 + r.header.val[2]!.val * 256 + r.header.val[3]!.val

/-- What the reassembly keeps between records: at most the four header
octets, a body only once the header is whole, a body shorter than the
length that header declares, and that length within the limit. -/
def Held (r : Reassembly) : Prop :=
  r.header_len.val ≤ 4 ∧ r.need.val ≤ r.limit.val ∧ r.limit.val ≤ 16777215 ∧
  (r.header_len.val < 4 → r.body.length = 0) ∧
  (r.header_len.val = 4 → r.body.length < r.need.val ∧ r.need.val = declared r)

/-- The octets one held message can occupy: its header and its body. -/
theorem held_bound {r : Reassembly} (h : Held r) :
    r.header_len.val + r.body.length ≤ 4 + r.limit.val := by
  obtain ⟨h1, h2, _, h4, h5⟩ := h
  by_cases hh : r.header_len.val < 4
  · rw [h4 hh]; omega
  · have := (h5 (by omega)).1; omega

/-- A new reassembly holds nothing, and its limit is at most 2^24 - 1. -/
theorem Reassembly.new_spec (limit : Usize) :
    Reassembly.new limit ⦃ r =>
      Held r ∧ r.header_len = 0#usize ∧ r.body.length = 0 ∧
      r.limit.val = min limit.val 16777215 ⦄ := by
  unfold Reassembly.new
  simp only [MESSAGE_LIMIT]
  split <;> simp [Held] <;> scalar_tac

attribute [step] Reassembly.new_spec

/-- The connection before its first message: both directions and the early
ones are plaintext at sequence zero, the reassembly holds nothing, and the
owned send queue is empty with its fixed limits. -/
theorem Connection.new_spec {A T B : Type} (aeadInst : Aead A) (hashInst : TranscriptHash T)
    (asRef : core.convert.AsRef B (Slice U8)) (view : B → Slice U8) (side : Side)
    (transcript : T) (limit : Usize) :
    Connection.new aeadInst hashInst asRef side transcript limit ⦃ c =>
      c.phase = .Start ∧ c.transcript = transcript ∧
      c.read.sequence = 0#u64 ∧ c.write.sequence = 0#u64 ∧
      c.early_read.sequence = 0#u64 ∧ c.early_write.sequence = 0#u64 ∧
      c.read.epoch = .Plaintext ∧ c.write.epoch = .Plaintext ∧
      Held c.incoming ∧ c.incoming.header_len = 0#usize ∧ c.incoming.body.length = 0 ∧
      BuffersProofs.Represents view c.send [] ∧
      c.failed = false ∧ c.read_closed = false ∧ c.write_closed = false ⦄ := by
  unfold Connection.new
  simp only [SEND_SLOTS, RECORD_LIMIT]
  step as ⟨i, hi⟩
  obtain ⟨send, madeSend, sendFacts⟩ :=
    BuffersProofs.new_spec (N := 32#usize) asRef view i 16645#usize 16645#usize
  rw [madeSend]
  simp only [bind_ok]
  cases send with
  | none =>
    exact absurd (by unfold ByteStream.Ownership.Limits.Valid; simp only [hi]; decide) sendFacts
  | some q =>
    step as ⟨t, ht1, ht2, ht3, ht4⟩
    step as ⟨s⟩
    step as ⟨r, hr1, hr2, hr3, _⟩
    simp_all


/-! ## Handshake reassembly -/

/-- The bound on octets held after any result, refusals included. -/
def HeldBound (r : Reassembly) : Prop :=
  r.header_len.val ≤ 4 ∧ r.body.length ≤ r.limit.val

theorem Held.heldBound {r : Reassembly} (h : Held r) : HeldBound r := by
  obtain ⟨h1, h2, _, h4, h5⟩ := h
  refine ⟨h1, ?_⟩
  by_cases hh : r.header_len.val < 4
  · rw [h4 hh]; omega
  · have := (h5 (by omega)).1; omega

/-- The handler and transcript contracts used here: neither call panics. -/
def AbsorbOk {T : Type} (inst : TranscriptHash T) : Prop :=
  ∀ t bytes, inst.absorb t bytes ⦃ _ => True ⦄

def MessageOk {H : Type} (inst : Handshake H) : Prop :=
  ∀ h kind body, inst.message h kind body ⦃ _ => True ⦄

theorem ends_record_spec (kind : U8) : ends_record kind ⦃ _ => True ⦄ := by
  unfold ends_record
  split <;> simp

attribute [step] ends_record_spec

/-- RFC 8446 section 5.1: a key-changing message must end its record;
otherwise the message is taken and processing continues at `at`. -/
theorem finish_spec (taken : core.result.Result Unit U8) (kind : U8) (pos stop : Usize) :
    finish taken kind pos stop ⦃ r => ∀ next, r = .Ok next → next = pos ⦄ := by
  unfold finish
  split
  · step as ⟨b⟩
    split
    · split <;> simp
    · simp
  · simp

attribute [step] finish_spec

/-- RFC 8446 section 4: the 24-bit body length, in network order. -/
theorem body_length_spec (a b c : U8) :
    body_length a b c ⦃ n => n.val = a.val * 65536 + b.val * 256 + c.val ∧ n.val ≤ 16777215 ⦄ := by
  unfold body_length
  step*

attribute [step] body_length_spec

/-- Appending a slice of octets to a vector that stays within `Usize`. -/
theorem extend_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ w => w.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [h, ↓reduceDIte]
  apply WP.spec_bind (List.clone_spec (l := s.val) (fun x _ => rfl))
  intro l hl
  simp [hl.1]

/-- Collecting body octets copies each one exactly once, in order, in one
copy, and stops at the declared length or at the end of the input. -/
theorem Reassembly.collect_spec (self : Reassembly) (bytes : Slice U8) (pos stop : Usize)
    (hs : stop.val ≤ bytes.length) (hp : pos.val ≤ stop.val)
    (hb : self.body.length ≤ self.need.val) (hn : self.need.val ≤ 16777215) :
    Reassembly.collect self bytes pos stop ⦃ r =>
      r.2.header = self.header ∧ r.2.header_len = self.header_len ∧ r.2.need = self.need ∧
      r.2.limit = self.limit ∧ r.2.body.length ≤ self.need.val ∧
      pos.val ≤ r.1.val ∧ r.1.val ≤ stop.val ∧
      r.2.body.length + pos.val = self.body.length + r.1.val ∧
      (r.2.body.length < self.need.val → r.1.val = stop.val) ⦄ := by
  unfold Reassembly.collect
  step as ⟨wanted, hw⟩
  step as ⟨available, ha⟩
  have htake : ∃ take : Usize, (if wanted < available then ok wanted else ok available) =
      (ok take : Result Usize) ∧ take.val = min wanted.val available.val := by
    split
    · exact ⟨wanted, rfl, by scalar_tac⟩
    · exact ⟨available, rfl, by scalar_tac⟩
  obtain ⟨take, htk, htv⟩ := htake
  rw [htk]
  simp only [bind_ok]
  step as ⟨i1, hi1⟩
  step as ⟨s, hsv, hsl⟩
  have hmax : self.body.length + s.length ≤ Usize.max := by scalar_tac
  step with extend_spec self.body s hmax as ⟨v, hv⟩
  have hvl : v.length = self.body.length + take.val := by
    have : v.length = self.body.length + s.length := by
      simp only [alloc.vec.Vec.length, hv, List.length_append]
    omega
  simp only [alloc.vec.Vec.len_val] at hw
  refine ⟨by omega, by omega, by omega, by omega, fun h => by omega⟩

attribute [step] Reassembly.collect_spec

/-- Handing over a collected message empties the reassembly. -/
theorem Reassembly.complete_spec {T H : Type} (hashInst : TranscriptHash T)
    (absorbOk : AbsorbOk hashInst) (handInst : Handshake H) (messageOk : MessageOk handInst)
    (self : Reassembly) (transcript : T) (handler : H) (pos stop : Usize) :
    Reassembly.complete hashInst handInst self transcript handler pos stop ⦃ r =>
      r.2.1.header_len = 0#usize ∧ r.2.1.body.length = 0 ∧ r.2.1.need = 0#usize ∧
      r.2.1.limit = self.limit ∧ ∀ next, r.1 = .Ok next → next = pos ⦄ := by
  unfold Reassembly.complete
  step as ⟨s⟩
  step with absorbOk transcript s as ⟨t1⟩
  step with absorbOk t1 (alloc.vec.Vec.deref self.body) as ⟨t2⟩
  step as ⟨kind⟩
  step with messageOk handler kind (alloc.vec.Vec.deref self.body) as ⟨taken, h1⟩
  step as ⟨res, hres⟩
  simp_all

attribute [step] Reassembly.complete_spec


/-- The fragment loop's invariant: `Held`, except that a header completed
in this call may not yet have its body length checked. -/
def Filling (r : Reassembly) : Prop :=
  r.header_len.val ≤ 4 ∧ r.need.val ≤ r.limit.val ∧ r.limit.val ≤ 16777215 ∧
  (r.header_len.val < 4 → r.body.length = 0) ∧
  (r.header_len.val = 4 → r.body.length = 0 ∨
    (r.body.length < r.need.val ∧ r.need.val = declared r))

theorem Held.filling {r : Reassembly} (h : Held r) : Filling r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, fun e => Or.inr (h5 e)⟩

theorem Filling.heldBound {r : Reassembly} (h : Filling r) : HeldBound r := by
  obtain ⟨h1, h2, _, h4, h5⟩ := h
  refine ⟨h1, ?_⟩
  by_cases hh : r.header_len.val < 4
  · rw [h4 hh]; omega
  · rcases h5 (by omega) with e | ⟨e, _⟩ <;> omega

/-- A message spanning records. Header octets are copied one at a time,
then the declared body length is checked against the limit before any body
octet is kept, then body octets are copied once each. Every result keeps the
limit and the held bound; a taken fragment leaves `Held`, and from a `Held`
state any nonempty input is consumed in part. -/
theorem Reassembly.fragment_loop_spec {T H : Type} (hashInst : TranscriptHash T)
    (absorbOk : AbsorbOk hashInst) (handInst : Handshake H) (messageOk : MessageOk handInst)
    (self : Reassembly) (transcript : T) (handler : H) (bytes : Slice U8) (stop pos : Usize)
    (hs : stop.val ≤ bytes.length) (hp : pos.val ≤ stop.val) (hf : Filling self) :
    Reassembly.fragment_loop hashInst handInst self transcript handler bytes stop pos ⦃ r =>
      r.2.1.limit = self.limit ∧ HeldBound r.2.1 ∧
      ∀ next, r.1 = .Ok next → Held r.2.1 ∧ pos.val ≤ next.val ∧ next.val ≤ stop.val ∧
        (pos.val < stop.val → Held self → pos.val < next.val) ⦄ := by
  generalize hk : stop.val - pos.val = k
  induction k using Nat.strong_induction_on generalizing self pos with
  | _ k ih =>
    unfold Reassembly.fragment_loop
    split
    · rename_i hshort
      have hshort' : self.header_len.val < 4 := by scalar_tac
      split
      · rename_i hend
        have : stop.val ≤ pos.val := by scalar_tac
        have hb := hf.heldBound
        rw [WP.spec_ok]
        dsimp only
        obtain ⟨f1, f2, f3, f4, _⟩ := hf
        refine ⟨rfl, hb, fun next hn => ?_⟩
        simp only [core.result.Result.Ok.injEq] at hn
        subst hn
        exact ⟨⟨f1, f2, f3, f4, fun e => by omega⟩, le_refl _, hp, fun h => by omega⟩
      · rename_i hmore
        have hmore' : pos.val < stop.val := by scalar_tac
        step as ⟨x, hx⟩
        have hidx : self.header_len.val < self.header.length := by simp; omega
        step with Array.update_spec self.header self.header_len x hidx as ⟨a, ha⟩
        step as ⟨i1, hi1⟩
        step as ⟨a1, ha1⟩
        obtain ⟨f1, f2, f3, f4, _⟩ := hf
        have hf' : Filling { self with header := a, header_len := i1 } := by
          refine ⟨by simp only []; omega, f2, f3, fun _ => f4 hshort', fun _ => Or.inl (f4 hshort')⟩
        apply WP.spec_mono (ih (stop.val - a1.val) (by omega) _ a1 (by omega) hf' rfl)
        intro r ⟨e1, e2, e3⟩
        refine ⟨e1, e2, fun next hn => ?_⟩
        obtain ⟨g1, g2, g3, _⟩ := e3 next hn
        exact ⟨g1, by omega, g3, fun _ _ => by omega⟩
    · rename_i hwhole
      have hwhole' : self.header_len.val = 4 := by obtain ⟨f1, _⟩ := hf; scalar_tac
      step as ⟨b1, hb1⟩
      step as ⟨b2, hb2⟩
      step as ⟨b3, hb3⟩
      step as ⟨need, hneed, _⟩
      have hdecl : need.val = declared self := by
        unfold declared
        rw [hneed, hb1, hb2, hb3]
        simp only [getElem!_pos self.header.val 1 (by simp),
          getElem!_pos self.header.val 2 (by simp), getElem!_pos self.header.val 3 (by simp)]
      obtain ⟨f1, f2, f3, f4, f5⟩ := hf
      have hbody : self.body.length ≤ need.val := by
        rcases f5 hwhole' with e | ⟨e1, e2⟩ <;> omega
      split
      · rename_i hlong
        rw [WP.spec_ok]
        dsimp only
        refine ⟨rfl, ⟨f1, ?_⟩, fun _ hn => by simp at hn⟩
        rcases f5 hwhole' with e | ⟨e1, e2⟩ <;> omega
      · rename_i hfits
        have hfits' : need.val ≤ self.limit.val := by scalar_tac
        step as ⟨b, hbe⟩
        obtain ⟨v, hvv, hvl⟩ : ∃ v, (if b then ok (alloc.vec.Vec.with_capacity U8 need)
            else ok self.body) = (ok v : Result (alloc.vec.Vec U8)) ∧
            v.length = self.body.length := by
          split
          · rename_i hb
            refine ⟨_, rfl, ?_⟩
            simp only [alloc.vec.Vec.with_capacity]
            simp_all
          · exact ⟨_, rfl, rfl⟩
        rw [hvv]
        simp only [bind_ok]
        step with Reassembly.collect_spec { self with body := v, need } bytes pos stop hs hp
          (by simp only []; omega) (by simp only []; scalar_tac)
          as ⟨at1, self1, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
        split
        · rename_i hpart
          have hpart' : self1.body.length < self1.need.val := by scalar_tac
          rw [WP.spec_ok]
          have e2 : self1.header_len.val = 4 := by rw [c2]; exact hwhole'
          have hheld : Held self1 := by
            refine ⟨by omega, by rw [c3, c4]; exact hfits', by rw [c4]; exact f3,
              fun h => by omega, fun _ => ⟨hpart', ?_⟩⟩
            rw [c3]
            unfold declared at hdecl ⊢
            rw [c1]
            exact hdecl
          refine ⟨c4, hheld.heldBound, fun next hn => ?_⟩
          simp only [core.result.Result.Ok.injEq] at hn
          subst hn
          exact ⟨hheld, c6, c7, fun _ _ => by rw [c3] at hpart'; omega⟩
        · rename_i hdone
          have hdone' : self1.need.val ≤ self1.body.length := by scalar_tac
          step with Reassembly.complete_spec hashInst absorbOk handInst messageOk self1 transcript
            handler at1 stop as ⟨res2, d1, d2, d3, d4, d5⟩
          refine ⟨by rw [d4, c4], ⟨by rw [d1]; simp, by omega⟩, fun next hn => ?_⟩
          have := d5 next hn
          subst this
          refine ⟨⟨by rw [d1]; simp, by rw [d3, d4, c4]; simp, by rw [d4, c4]; exact f3,
            fun _ => d2, fun h => by rw [d1] at h; simp at h⟩, c6, c7, fun hlt hheld => ?_⟩
          obtain ⟨_, _, _, _, h5⟩ := hheld
          have := (h5 hwhole').1
          rw [c3] at hdone'
          omega

attribute [step] Reassembly.fragment_loop_spec

/-- A message wholly inside the record is handed over in place, and the
reassembly continues right after it. -/
theorem whole_spec {T H : Type} (hashInst : TranscriptHash T)
    (absorbOk : AbsorbOk hashInst) (handInst : Handshake H) (messageOk : MessageOk handInst)
    (transcript : T) (handler : H) (bytes : Slice U8) (pos stop fin : Usize)
    (h1 : pos.val + 4 ≤ stop.val) (h2 : stop.val ≤ bytes.length) :
    whole hashInst handInst transcript handler bytes pos stop fin ⦃ r =>
      ∀ next, r.1 = .Ok next → next = stop ⦄ := by
  unfold whole
  step as ⟨s, _, _⟩
  step with absorbOk transcript s as ⟨t1⟩
  step as ⟨kind, _⟩
  step as ⟨i, hi⟩
  step as ⟨s1, _, _⟩
  step with messageOk handler kind s1 as ⟨taken, h1'⟩
  step as ⟨res, hres⟩
  exact hres

attribute [step] whole_spec

/-- One step of reassembly from a `Held` state over a nonempty input:
every result keeps the limit and the held bound, and a taken message or
fragment leaves `Held` and consumes at least one octet. -/
theorem Reassembly.one_spec {T H : Type} (hashInst : TranscriptHash T)
    (absorbOk : AbsorbOk hashInst) (handInst : Handshake H) (messageOk : MessageOk handInst)
    (self : Reassembly) (transcript : T) (handler : H) (bytes : Slice U8) (pos stop : Usize)
    (hs : stop.val ≤ bytes.length) (hp : pos.val < stop.val) (hh : Held self) :
    Reassembly.one hashInst handInst self transcript handler bytes pos stop ⦃ r =>
      r.2.1.limit = self.limit ∧ HeldBound r.2.1 ∧
      ∀ next, r.1 = .Ok next → Held r.2.1 ∧ pos.val < next.val ∧ next.val ≤ stop.val ⦄ := by
  have viaFragment := Reassembly.fragment_loop_spec hashInst absorbOk handInst messageOk self
    transcript handler bytes stop pos hs (by omega) hh.filling
  have fragmentGood : Reassembly.fragment hashInst handInst self transcript handler bytes pos stop
      ⦃ r => r.2.1.limit = self.limit ∧ HeldBound r.2.1 ∧
        ∀ next, r.1 = .Ok next → Held r.2.1 ∧ pos.val < next.val ∧ next.val ≤ stop.val ⦄ := by
    apply WP.spec_mono viaFragment
    intro r ⟨e1, e2, e3⟩
    refine ⟨e1, e2, fun next hn => ?_⟩
    obtain ⟨g1, _, g3, g4⟩ := e3 next hn
    exact ⟨g1, g4 hp hh, g3⟩
  unfold Reassembly.one
  split
  · step as ⟨i, hi⟩
    split
    · rename_i hfour
      have hfour' : 4 ≤ i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨b1, _⟩
      step as ⟨i3, hi3⟩
      step as ⟨b2, _⟩
      step as ⟨i5, hi5⟩
      step as ⟨b3, _⟩
      step as ⟨need, hneed, hmax⟩
      split
      · rw [WP.spec_ok]
        exact ⟨rfl, hh.heldBound, fun _ hn => by simp at hn⟩
      · step as ⟨i7, hi7⟩
        split
        · rename_i henough
          have henough' : need.val ≤ i7.val := by scalar_tac
          step as ⟨i8, hi8⟩
          step as ⟨i9, hi9⟩
          step with whole_spec hashInst absorbOk handInst messageOk transcript handler bytes pos
            i9 stop (by omega) (by omega) as ⟨res, t1, h1, hres⟩
          refine ⟨hh.heldBound, fun next hn => ?_⟩
          rw [hres next hn]
          exact ⟨hh, by omega, by omega⟩
        · exact fragmentGood
    · exact fragmentGood
  · exact fragmentGood

attribute [step] Reassembly.one_spec

/-- Delivering the handshake octets of a record, for every input from a
`Held` state: the limit stays, at most `4 + limit` octets are held whatever
happens, and a record taken without error leaves the reassembly `Held`. -/
theorem Reassembly.deliver_loop_spec {T H : Type} (hashInst : TranscriptHash T)
    (absorbOk : AbsorbOk hashInst) (handInst : Handshake H) (messageOk : MessageOk handInst)
    (self : Reassembly) (transcript : T) (handler : H) (bytes : Slice U8) (stop pos : Usize)
    (hs : stop.val ≤ bytes.length) (hh : Held self) :
    Reassembly.deliver_loop hashInst handInst self transcript handler bytes stop pos ⦃ r =>
      r.2.1.limit = self.limit ∧ HeldBound r.2.1 ∧ (r.1 = .Ok () → Held r.2.1) ⦄ := by
  generalize hk : stop.val - pos.val = k
  induction k using Nat.strong_induction_on generalizing self pos transcript handler with
  | _ k ih =>
    unfold Reassembly.deliver_loop
    split
    · rename_i hlt
      have hlt' : pos.val < stop.val := by scalar_tac
      step with Reassembly.one_spec hashInst absorbOk handInst messageOk self transcript handler
        bytes pos stop hs hlt' hh as ⟨outcome, self1, t1, h1, e1, e2, e3⟩
      cases outcome with
      | Ok next =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨g1, g2, g3⟩ := e3 next rfl
        apply WP.spec_mono (ih (stop.val - next.val) (by omega) self1 t1 h1 next g1 rfl)
        intro r ⟨d1, d2, d3⟩
        exact ⟨by rw [d1, e1], d2, d3⟩
      | Err e =>
        have residual :
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame HandshakeError) (.Err e) = ok (.Err e) := by
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual]
        rw [WP.spec_ok]
        exact ⟨e1, e2, fun hn => by simp at hn⟩
    · rw [WP.spec_ok]
      exact ⟨rfl, hh.heldBound, fun _ => hh⟩


/-! ## The contracts are met

The stand-ins in `testing` are not cryptography, but their translations meet
every contract the theorems above assume, so none of those hypotheses is
vacuous. The handler contract is met by a handler that accepts everything. -/

namespace Stand

open testing

theorem pad_spec (m : Mask) (n : Array U8 12#usize) (i : Usize) :
    Mask.pad m n i ⦃ _ => True ⦄ := by
  unfold Mask.pad
  simp only [NONCE]
  step*

attribute [step] pad_spec

theorem xor_loop_spec (m : Mask) (n : Array U8 12#usize) (record : Slice U8) (inner i : Usize)
    (h : inner.val + 5 ≤ record.length) :
    Mask.Insts.Fictionet_engine_tls_shapeAead.seal_loop0 m n record inner i ⦃ r =>
      r.length = record.length ⦄ := by
  generalize hk : inner.val - i.val = k
  induction k using Nat.strong_induction_on generalizing record i with
  | _ k ih =>
    unfold Mask.Insts.Fictionet_engine_tls_shapeAead.seal_loop0
    simp only [HEADER]
    split
    · rename_i hlt
      have hlt' : i.val < inner.val := by scalar_tac
      step as ⟨p⟩
      step as ⟨i2, hi2⟩
      step as ⟨b, _⟩
      step as ⟨x, _⟩
      step as ⟨s, hs⟩
      step as ⟨i5, hi5⟩
      have hl : s.length = record.length := by simp [hs]
      apply WP.spec_mono (ih (inner.val - i5.val) (by omega) s i5 (by omega) rfl)
      intro r hr
      omega
    · simp

theorem unxor_loop_spec (m : Mask) (n : Array U8 12#usize) (record : Slice U8) (inner i : Usize)
    (h : inner.val + 5 ≤ record.length) :
    Mask.Insts.Fictionet_engine_tls_shapeAead.open_loop1 m n record inner i ⦃ r =>
      r.length = record.length ⦄ := by
  generalize hk : inner.val - i.val = k
  induction k using Nat.strong_induction_on generalizing record i with
  | _ k ih =>
    unfold Mask.Insts.Fictionet_engine_tls_shapeAead.open_loop1
    simp only [HEADER]
    split
    · rename_i hlt
      have hlt' : i.val < inner.val := by scalar_tac
      step as ⟨p⟩
      step as ⟨i2, hi2⟩
      step as ⟨b, _⟩
      step as ⟨x, _⟩
      step as ⟨s, hs⟩
      step as ⟨i5, hi5⟩
      have hl : s.length = record.length := by simp [hs]
      apply WP.spec_mono (ih (inner.val - i5.val) (by omega) s i5 (by omega) rfl)
      intro r hr
      omega
    · simp

theorem tag_loop0_spec (n : Array U8 12#usize) (tag : Array U8 16#usize) (k : Usize) :
    Mask.tag_loop0 n tag k ⦃ _ => True ⦄ := by
  generalize hk : 12 - k.val = d
  induction d using Nat.strong_induction_on generalizing tag k with
  | _ d ih =>
    unfold Mask.tag_loop0
    simp only [NONCE]
    split
    · rename_i hlt
      have hlt' : k.val < 12 := by scalar_tac
      step as ⟨x, _⟩
      step as ⟨y, _⟩
      step as ⟨z, _⟩
      step as ⟨a, _⟩
      step as ⟨k1, hk1⟩
      exact ih (12 - k1.val) (by omega) a k1 rfl
    · simp

theorem tag_loop1_spec (record : Slice U8) (inner : Usize) (tag : Array U8 16#usize) (i : Usize)
    (h : inner.val + 5 ≤ record.length) :
    Mask.tag_loop1 record inner tag i ⦃ _ => True ⦄ := by
  generalize hk : inner.val + 5 - i.val = d
  induction d using Nat.strong_induction_on generalizing tag i with
  | _ d ih =>
    unfold Mask.tag_loop1
    simp only [HEADER, TAG]
    step as ⟨i1, hi1⟩
    split
    · rename_i hlt
      have hlt' : i.val < inner.val + 5 := by scalar_tac
      step as ⟨slot, hslot⟩
      step as ⟨x, _⟩
      step as ⟨y⟩
      step as ⟨b, _⟩
      step as ⟨z⟩
      step as ⟨a, _⟩
      step as ⟨i6, hi6⟩
      exact ih (inner.val + 5 - i6.val) (by omega) a i6 rfl
    · simp

theorem tag_spec (m : Mask) (n : Array U8 12#usize) (record : Slice U8) (inner : Usize)
    (h : inner.val + 5 ≤ record.length) :
    Mask.tag m n record inner ⦃ _ => True ⦄ := by
  unfold Mask.tag
  step with tag_loop0_spec n m.key 0#usize as ⟨t⟩
  exact tag_loop1_spec record inner t 0#usize h

theorem write_tag_loop_spec (record : Slice U8) (inner : Usize) (tag : Array U8 16#usize)
    (j : Usize) (h : inner.val + 21 ≤ record.length) :
    Mask.Insts.Fictionet_engine_tls_shapeAead.seal_loop1 record inner tag j ⦃ r =>
      r.length = record.length ⦄ := by
  generalize hk : 16 - j.val = d
  induction d using Nat.strong_induction_on generalizing record j with
  | _ d ih =>
    unfold Mask.Insts.Fictionet_engine_tls_shapeAead.seal_loop1
    simp only [HEADER, TAG]
    split
    · rename_i hlt
      have hlt' : j.val < 16 := by scalar_tac
      step as ⟨x, _⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨s, hs⟩
      step as ⟨j1, hj1⟩
      have hl : s.length = record.length := by simp [hs]
      apply WP.spec_mono (ih (16 - j1.val) (by omega) s j1 (by omega) rfl)
      intro r hr
      omega
    · simp

theorem compare_loop_spec (record : Slice U8) (inner : Usize) (tag : Array U8 16#usize)
    (same : Bool) (j : Usize) (h : inner.val + 21 ≤ record.length) :
    Mask.Insts.Fictionet_engine_tls_shapeAead.open_loop0 record inner tag same j ⦃ _ => True ⦄ := by
  generalize hk : 16 - j.val = d
  induction d using Nat.strong_induction_on generalizing same j with
  | _ d ih =>
    unfold Mask.Insts.Fictionet_engine_tls_shapeAead.open_loop0
    simp only [HEADER, TAG]
    split
    · rename_i hlt
      have hlt' : j.val < 16 := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨x, _⟩
      step as ⟨y, _⟩
      step as ⟨j1, hj1⟩
      exact ih (16 - j1.val) (by omega) _ j1 rfl
    · simp

/-- The stand-in AEAD meets the sealing contract. -/
theorem mask_seal_keeps_length : SealKeepsLength Mask.Insts.Fictionet_engine_tls_shapeAead := by
  intro m n record inner h
  simp only [fictionet_engine_tls_shape.testing.Mask.Insts.Fictionet_engine_tls_shapeAead.seal]
  step with xor_loop_spec m n record inner 0#usize (by omega) as ⟨r1, h1⟩
  step with tag_spec m n r1 inner (by omega) as ⟨t⟩
  apply WP.spec_mono (write_tag_loop_spec r1 inner t 0#usize (by omega))
  intro r hr
  omega

/-- The stand-in AEAD meets the opening contract. -/
theorem mask_open_keeps_length : OpenKeepsLength Mask.Insts.Fictionet_engine_tls_shapeAead := by
  intro m n record inner h
  simp only [fictionet_engine_tls_shape.testing.Mask.Insts.Fictionet_engine_tls_shapeAead.open]
  step with tag_spec m n record inner (by omega) as ⟨t⟩
  step with compare_loop_spec record inner t true 0#usize h as ⟨same⟩
  split
  · step with unxor_loop_spec m n record inner 0#usize (by omega) as ⟨r1, h1⟩
    simpa using h1
  · simp

theorem absorb_loop_spec (c : Checksum) (bytes : Slice U8) (i : Usize) :
    Checksum.Insts.Fictionet_engine_tls_shapeTranscriptHash.absorb_loop c bytes i ⦃ _ => True ⦄ := by
  generalize hk : bytes.length - i.val = d
  induction d using Nat.strong_induction_on generalizing c i with
  | _ d ih =>
    unfold Checksum.Insts.Fictionet_engine_tls_shapeTranscriptHash.absorb_loop
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < bytes.length := by scalar_tac
      step as ⟨x⟩
      step as ⟨y, _⟩
      simp only [lift, bind_ok]
      step as ⟨i6, hi6⟩
      exact ih (bytes.length - i6.val) (by omega) _ i6 rfl
    · simp

/-- The stand-in transcript hash meets the absorbing contract. -/
theorem checksum_absorb_ok : AbsorbOk Checksum.Insts.Fictionet_engine_tls_shapeTranscriptHash := by
  intro c bytes
  simp only [fictionet_engine_tls_shape.testing.Checksum.Insts.Fictionet_engine_tls_shapeTranscriptHash.absorb]
  step with absorb_loop_spec c bytes 0#usize as ⟨c1⟩
  step*

/-- A handler that takes every message. -/
def acceptAll : Handshake Unit := ⟨fun h _ _ => ok (.Ok (), h)⟩

theorem acceptAll_ok : MessageOk acceptAll := by
  intro h kind body
  simp [acceptAll]

end Stand

#print axioms seal_record_spec
#print axioms Traffic.seal_refuses
#print axioms Traffic.seal_spec
#print axioms check_header_spec
#print axioms content_end_loop_spec
#print axioms open_record_spec
#print axioms Traffic.open_refuses
#print axioms Traffic.open_spec
#print axioms Traffic.plaintext_spec
#print axioms Traffic.keyed_spec
#print axioms Reassembly.new_spec
#print axioms Connection.new_spec
#print axioms held_bound
#print axioms extend_spec
#print axioms Reassembly.collect_spec
#print axioms Reassembly.complete_spec
#print axioms Reassembly.fragment_loop_spec
#print axioms whole_spec
#print axioms Reassembly.one_spec
#print axioms Reassembly.deliver_loop_spec
#print axioms Stand.mask_seal_keeps_length
#print axioms Stand.mask_open_keeps_length
#print axioms Stand.checksum_absorb_ok
#print axioms Stand.acceptAll_ok

end TlsShapeProofs
