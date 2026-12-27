import DnsEngine.Effect.Responder.Store.SameOctets

/-! # `Server::encodable`, the one place proofs read it

`encodable` checks that a record the store is adding is one the encoder
writes back as it is held. It hands the emitter a message with the record
as its one answer (owner at `owner`, TYPE `kind`, CLASS `cls`, TTL 0, RDATA
at `data`), writes it into the stage, and answers false when the emitter
refuses the message, when the writer does not finish, or when the length
written is not the 12-octet header, the owner, 10 octets and the RDATA;
else it compares the RDATA octets written with the octets arena's. Only the
stage and the encoder's scratch change. `encodable_effect` states it as
`Encodable.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The one record `encodable` hands the emitter: its owner the octets from
`owner` to `ownerEnd`, TYPE `kind`, CLASS `cls`, TTL 0, its RDATA the
octets from `data` to `dataEnd`. -/
structure Encodable.Row (owner ownerEnd : Usize) (kind cls : U16) (data dataEnd : Usize)
    (r : fictionet_proto_dns.dns_message.Record) : Prop where
  nameStart : r.name.wire.start = owner
  nameEnd : r.name.wire.end = ownerEnd
  kind : r.kind = kind
  klass : r.class = cls
  ttl : r.ttl = 0#u32
  dataStart : r.data.start = data
  dataEnd : r.data.end = dataEnd

/-- The message `encodable` hands the emitter: ID 0, the QR flag, no
question, the one record as its answer, no other records. -/
structure Encodable.Message (owner ownerEnd : Usize) (kind cls : U16) (data dataEnd : Usize)
    (m : fictionet_proto_dns.dns_message.Message) : Prop where
  id : m.id = 0#u16
  flags : m.flags = 32768#u16
  questions : m.questions.val = []
  answers : ∃ r, m.answers.val = [r] ∧ Encodable.Row owner ownerEnd kind cls data dataEnd r
  authorities : m.authorities.val = []
  additionals : m.additionals.val = []

/-- What `encodable` reads before the emitter: the owner's end `oend` and
the RDATA's end `dend`, the octets arena, the stage to write into, and the
message. -/
structure Encodable.Setup (s : responder.Server M Z R B O S X) (owner ownerLen : Usize)
    (kind cls : U16) (data dataLen : Usize) (oend dend : Usize) (bytes out : Slice U8)
    (back : Slice U8 → S) (m : fictionet_proto_dns.dns_message.Message) : Prop where
  ownerEnd : owner + ownerLen = ok oend
  dataEnd : data + dataLen = ok dend
  message : Encodable.Message owner oend kind cls data dend m
  octets : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s.arenas.octets = ok bytes
  stage : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (out, back)

/-- The writer's output and where the RDATA sits in it: `len` octets,
`done` when it finished, the RDATA at `at_`, and `fin` past it. -/
structure Encodable.Written (ownerLen dataLen : Usize) (wm : fictionet_proto_dns.dns_message.WriteMessage)
    (out : Slice U8) (len : Usize) (done : Bool) (out1 : Slice U8) (at_ fin : Usize) : Prop where
  emit : ∃ wm', fictionet_proto_dns.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit
    wm out = ok ((len, done), wm', out1)
  rdata : ∃ i2, 12#usize + ownerLen = ok i2 ∧ i2 + 10#usize = ok at_
  past : at_ + dataLen = ok fin

/-- A run of `encodable`. -/
inductive Encodable.Run (s : responder.Server M Z R B O S X) (owner ownerLen : Usize)
    (kind cls : U16) (data dataLen : Usize) : Bool × responder.Server M Z R B O S X → Prop
  /-- The emitter refuses the message: false, the stage written back as it was. -/
  | refused {oend dend : Usize} {bytes out : Slice U8} {back : Slice U8 → S}
      {m : fictionet_proto_dns.dns_message.Message} {e : fictionet_proto_dns.dns_message.Error} {sc : fictionet_proto_dns.dns_message.Scratch}
      (setup : Encodable.Setup MI s owner ownerLen kind cls data dataLen oend dend bytes out back m)
      (emitter : fictionet_proto_dns.dns_message.Message.emitter m bytes s.scratch =
        ok (.Err e, sc)) :
      Encodable.Run s owner ownerLen kind cls data dataLen
        (false, { s with arenas := { s.arenas with stage := back out }, scratch := sc })
  /-- The writer did not finish, or wrote another length: false. -/
  | unequal {oend dend : Usize} {bytes out out1 : Slice U8} {back : Slice U8 → S}
      {m : fictionet_proto_dns.dns_message.Message} {wm : fictionet_proto_dns.dns_message.WriteMessage}
      {sc : fictionet_proto_dns.dns_message.Scratch} {len at_ fin : Usize} {done : Bool}
      (setup : Encodable.Setup MI s owner ownerLen kind cls data dataLen oend dend bytes out back m)
      (emitter : fictionet_proto_dns.dns_message.Message.emitter m bytes s.scratch =
        ok (.Ok wm, sc))
      (written : Encodable.Written ownerLen dataLen wm out len done out1 at_ fin)
      (differ : ((¬ done) || (len != fin)) = true) :
      Encodable.Run s owner ownerLen kind cls data dataLen
        (false, { s with arenas := { s.arenas with stage := back out1 }, scratch := sc })
  /-- The whole record was written: the answer of comparing its RDATA octets
  with the octets arena's. -/
  | compared {oend dend : Usize} {bytes out out1 : Slice U8} {back : Slice U8 → S}
      {m : fictionet_proto_dns.dns_message.Message} {wm : fictionet_proto_dns.dns_message.WriteMessage}
      {sc : fictionet_proto_dns.dns_message.Scratch} {len at_ fin : Usize} {done b : Bool}
      (setup : Encodable.Setup MI s owner ownerLen kind cls data dataLen oend dend bytes out back m)
      (emitter : fictionet_proto_dns.dns_message.Message.emitter m bytes s.scratch =
        ok (.Ok wm, sc))
      (written : Encodable.Written ownerLen dataLen wm out len done out1 at_ fin)
      (whole : ((¬ done) || (len != fin)) ≠ true)
      (compare : responder.store.same_octets out1 at_ dataLen bytes data dataLen = ok b) :
      Encodable.Run s owner ownerLen kind cls data dataLen
        (b, { s with arenas := { s.arenas with stage := back out1 }, scratch := sc })

private theorem encodable_bind {α β : Type} {x : Result α} {f : α → Result β} {y : β} :
    (do let a ← x; f a) = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp

attribute [local ext] fictionet_codec.parse.Span fictionet_proto_dns.dns_message.Name
  fictionet_proto_dns.dns_message.Record fictionet_proto_dns.dns_message.Message

/-- Two records `Encodable.Row` names are the same record. -/
private theorem Encodable.Row.unique {owner ownerEnd : Usize} {kind cls : U16} {data dataEnd : Usize}
    {r r' : fictionet_proto_dns.dns_message.Record}
    (h : Encodable.Row owner ownerEnd kind cls data dataEnd r)
    (h' : Encodable.Row owner ownerEnd kind cls data dataEnd r') : r = r' := by
  ext
  · rw [h.nameStart, h'.nameStart]
  · rw [h.nameEnd, h'.nameEnd]
  · rw [h.kind, h'.kind]
  · rw [h.klass, h'.klass]
  · rw [h.ttl, h'.ttl]
  · rw [h.dataStart, h'.dataStart]
  · rw [h.dataEnd, h'.dataEnd]

/-- Two messages `Encodable.Message` names are the same message. -/
private theorem Encodable.Message.unique {owner ownerEnd : Usize} {kind cls : U16} {data dataEnd : Usize}
    {m m' : fictionet_proto_dns.dns_message.Message}
    (h : Encodable.Message owner ownerEnd kind cls data dataEnd m)
    (h' : Encodable.Message owner ownerEnd kind cls data dataEnd m') : m = m' := by
  obtain ⟨r, hr, row⟩ := h.answers
  obtain ⟨r', hr', row'⟩ := h'.answers
  have e := row.unique row'
  subst e
  ext1
  · rw [h.id, h'.id]
  · rw [h.flags, h'.flags]
  · exact Slice.ext _ _ (h.questions.trans h'.questions.symm)
  · exact Slice.ext _ _ (hr.trans hr'.symm)
  · exact Slice.ext _ _ (h.authorities.trans h'.authorities.symm)
  · exact Slice.ext _ _ (h.additionals.trans h'.additionals.symm)

/-- The emitter's answer on one message `Encodable.Message` names is its
answer on any other. -/
private theorem Encodable.Message.emitter {owner ownerEnd : Usize} {kind cls : U16} {data dataEnd : Usize}
    {m m' : fictionet_proto_dns.dns_message.Message} {bytes : Slice U8}
    {sc : fictionet_proto_dns.dns_message.Scratch}
    {res : core.result.Result fictionet_proto_dns.dns_message.WriteMessage
      fictionet_proto_dns.dns_message.Error × fictionet_proto_dns.dns_message.Scratch}
    (h : Encodable.Message owner ownerEnd kind cls data dataEnd m)
    (he : fictionet_proto_dns.dns_message.Message.emitter m bytes sc = ok res)
    (h' : Encodable.Message owner ownerEnd kind cls data dataEnd m') :
    fictionet_proto_dns.dns_message.Message.emitter m' bytes sc = ok res := by
  rw [← h.unique h']; exact he

/-- The message `encodable` builds is one `Encodable.Message` names: each
field read off the code's message. -/
local macro "encodable_built" : tactic =>
  `(tactic| exact
    { id := rfl, flags := rfl,
      questions := by first | rfl | simp [Array.to_slice, Std.Array.empty],
      answers := ⟨_, rfl,
        { nameStart := rfl, nameEnd := rfl, kind := rfl, klass := rfl, ttl := rfl,
          dataStart := rfl, dataEnd := rfl }⟩,
      authorities := by first | rfl | simp [Array.to_slice, Std.Array.empty],
      additionals := by first | rfl | simp [Array.to_slice, Std.Array.empty] })

/-- The effect of `Server::encodable`. -/
theorem encodable_effect (s : responder.Server M Z R B O S X) (owner ownerLen : Usize)
    (kind cls : U16) (data dataLen : Usize) (res : Bool × responder.Server M Z R B O S X) :
    responder.store.Server.encodable MI s owner ownerLen kind cls data dataLen = ok res ↔
      Encodable.Run MI s owner ownerLen kind cls data dataLen res := by
  unfold responder.store.Server.encodable
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := encodable_bind.mp h
    obtain ⟨d, hd, h⟩ := encodable_bind.mp h
    simp only [lift, bind_ok] at h
    obtain ⟨bytes, hbytes, h⟩ := encodable_bind.mp h
    obtain ⟨⟨out, back⟩, hout, h⟩ := encodable_bind.mp h
    obtain ⟨⟨r, sc⟩, hem0, h⟩ := encodable_bind.mp h
    obtain ⟨m, hem, hmsg⟩ : ∃ m, fictionet_proto_dns.dns_message.Message.emitter m bytes s.scratch =
        ok (r, sc) ∧ Encodable.Message owner e kind cls data d m := ⟨_, hem0, by encodable_built⟩
    have setup : Encodable.Setup MI s owner ownerLen kind cls data dataLen e d bytes out back m :=
      { ownerEnd := he, dataEnd := hd, message := hmsg, octets := hbytes, stage := hout }
    cases r with
    | Err err =>
      simp only [uncurry_apply_pair] at h
      rw [← DnsEffect.Lib.ok_inj h]
      exact .refused setup hem
    | Ok wm =>
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨⟨len, done⟩, wm', out1⟩, hemit, h⟩ := encodable_bind.mp h
      obtain ⟨i2, hi2, h⟩ := encodable_bind.mp h
      obtain ⟨at_, hat, h⟩ := encodable_bind.mp h
      obtain ⟨fin, hfin, h⟩ := encodable_bind.mp h
      have written : Encodable.Written ownerLen dataLen wm out len done out1 at_ fin :=
        { emit := ⟨wm', hemit⟩, rdata := ⟨i2, hi2, hat⟩, past := hfin }
      by_cases hc : ((¬ done) || (len != fin)) = true
      · simp only [hc, ↓reduceIte] at h
        rw [← DnsEffect.Lib.ok_inj h]
        exact .unequal setup hem written hc
      · simp only [hc] at h
        obtain ⟨b, hb, h⟩ := encodable_bind.mp h
        rw [← DnsEffect.Lib.ok_inj h]
        exact .compared setup hem written hc hb
  · intro run
    cases run with
    | refused setup emitter =>
      simp only [setup.ownerEnd, setup.dataEnd, lift, bind_ok, setup.octets, setup.stage]
      rw [setup.message.emitter emitter ?built]
      case built => encodable_built
      simp only [bind_ok, uncurry_apply_pair]
    | unequal setup emitter written differ =>
      obtain ⟨wm', hemit⟩ := written.emit
      obtain ⟨i2, hi2, hat⟩ := written.rdata
      simp only [setup.ownerEnd, setup.dataEnd, lift, bind_ok, setup.octets, setup.stage]
      rw [setup.message.emitter emitter ?built]
      case built => encodable_built
      simp only [bind_ok, uncurry_apply_pair, hemit, hi2, hat, written.past, differ, ↓reduceIte]
    | compared setup emitter written whole compare =>
      obtain ⟨wm', hemit⟩ := written.emit
      obtain ⟨i2, hi2, hat⟩ := written.rdata
      simp only [setup.ownerEnd, setup.dataEnd, lift, bind_ok, setup.octets, setup.stage]
      rw [setup.message.emitter emitter ?built]
      case built => encodable_built
      simp only [bind_ok, uncurry_apply_pair, hemit, hi2, hat, written.past, whole, Bool.false_eq_true, ↓reduceIte, compare]

end DnsEffect.Responder.Store
