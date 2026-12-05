import FictionetEngineDns

/-! # `Server::finish`, the one place proofs read it

`finish` writes a reply out. With OPT, it first stages the OPT record
(`stage_opt`) and puts it after the answer and authority sections (row
`answers + authorities`); a reply whose OPT cannot be staged or placed is
dropped. Then (`Sized`) it measures the reply against the transport's limit:
the whole reply when it fits, else the reply without the extra additional
records when that fits, else the truncated reply (`emit_truncated`).
`finish_effect` states each outcome as `FinishRun`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

private theorem sub_iff (a b r : Std.Usize) : a - b = ok r ↔ r.val + b.val = a.val := by
  constructor
  · intro e
    have h := UScalar.sub_equiv a b
    rw [e] at h
    simp at h
    omega
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- What `finish` measures of the reply `rp` on server `s` before it picks
how much to emit: the transport's limit `room`, the header size `head`, the
record count `count` and the size `size` of all `count` records. -/
structure Measured (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (room head count size : Std.Usize) :
    Prop where
  limit : responder.write.limit on query s.config.udp_payload = ok room
  head : responder.write.Server.head_size mem s rp = ok head
  records : responder.write.Reply.records rp = ok count
  size : responder.write.Server.section_size mem s rp 0#usize count = ok size

/-- The tail of `finish`: the whole reply when header and records fit
`room`; else the reply without its `extra` additional records (`required`
of them) when that fits; else `emit_truncated`. -/
inductive Sized (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (out : Slice Std.U8) :
    responder.Outcome → responder.Server M Z R B O S X → Slice Std.U8 → Prop
  | whole {room head count size : Std.Usize} {res : responder.Outcome}
      {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (measured : Measured mem s query rp on room head count size)
      (fits : core.num.Usize.saturating_add head size ≤ room)
      (emit : responder.write.Server.emit mem s query rp false count out = ok (res, s', out')) :
      Sized s query rp on out res s' out'
  | required {room head count size required part : Std.Usize} {res : responder.Outcome}
      {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (measured : Measured mem s query rp on room head count size)
      (over : ¬ core.num.Usize.saturating_add head size ≤ room)
      (drop : required.val + rp.extra.val = count.val)
      (partSize : responder.write.Server.section_size mem s rp 0#usize required = ok part)
      (fits : core.num.Usize.saturating_add head part ≤ room)
      (emit : responder.write.Server.emit mem s query rp false required out = ok (res, s', out')) :
      Sized s query rp on out res s' out'
  | truncated {room head count size required part : Std.Usize} {res : responder.Outcome}
      {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (measured : Measured mem s query rp on room head count size)
      (over : ¬ core.num.Usize.saturating_add head size ≤ room)
      (drop : required.val + rp.extra.val = count.val)
      (partSize : responder.write.Server.section_size mem s rp 0#usize required = ok part)
      (partOver : ¬ core.num.Usize.saturating_add head part ≤ room)
      (emit : responder.write.Server.emit_truncated mem s query rp out = ok (res, s', out')) :
      Sized s query rp on out res s' out'

/-- A run of `finish`: without OPT, `Sized` on the reply as it is; with OPT,
dropped when `stage_opt` stages no OPT record or `put` cannot place it at row
`base` (`answers + authorities`), else `Sized` on the server and reply
`stage_opt` and `put` answered. -/
inductive FinishRun (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (out : Slice Std.U8) :
    responder.Outcome → responder.Server M Z R B O S X → Slice Std.U8 → Prop
  | plain {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (noOpt : rp.opt = false) (sized : Sized mem s query rp on out res s' out') :
      FinishRun s query rp on out res s' out'
  | unstaged {base : Std.Usize} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      (withOpt : rp.opt = true) (optAt : base.val = rp.answers.val + rp.authorities.val)
      (stage : responder.write.Server.stage_opt mem s query rp = ok (none, s1, rp1)) :
      FinishRun s query rp on out .Dropped s1 out
  | unplaced {base : Std.Usize} {row : fictionet_proto_dns.dns_message.Record}
      {s1 s2 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      (withOpt : rp.opt = true) (optAt : base.val = rp.answers.val + rp.authorities.val)
      (stage : responder.write.Server.stage_opt mem s query rp = ok (some row, s1, rp1))
      (put : responder.write.Server.put mem s1 base row = ok (false, s2)) :
      FinishRun s query rp on out .Dropped s2 out
  | placed {base : Std.Usize} {row : fictionet_proto_dns.dns_message.Record}
      {s1 s2 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (withOpt : rp.opt = true) (optAt : base.val = rp.answers.val + rp.authorities.val)
      (stage : responder.write.Server.stage_opt mem s query rp = ok (some row, s1, rp1))
      (put : responder.write.Server.put mem s1 base row = ok (true, s2))
      (sized : Sized mem s2 query rp1 on out res s' out') :
      FinishRun s query rp on out res s' out'

private theorem sized_to (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (out : Slice Std.U8)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8)
    (h : (do
      let room ← responder.write.limit on query s.config.udp_payload
      let head ← responder.write.Server.head_size mem s rp
      let i ← responder.write.Reply.records rp
      let i1 ← responder.write.Server.section_size mem s rp 0#usize i
      let full ← lift (core.num.Usize.saturating_add head i1)
      if full <= room
      then responder.write.Server.emit mem s query rp false i out
      else
        let required ← i - rp.extra
        let i2 ← responder.write.Server.section_size mem s rp 0#usize required
        let part ← lift (core.num.Usize.saturating_add head i2)
        if part <= room
        then responder.write.Server.emit mem s query rp false required out
        else responder.write.Server.emit_truncated mem s query rp out) = ok (res, s', out')) :
    Sized mem s query rp on out res s' out' := by
  obtain ⟨room, hroom, h⟩ := bind_eq_ok.mp h
  obtain ⟨head, hhead, h⟩ := bind_eq_ok.mp h
  obtain ⟨count, hcount, h⟩ := bind_eq_ok.mp h
  obtain ⟨size, hsize, h⟩ := bind_eq_ok.mp h
  have measured : Measured mem s query rp on room head count size := ⟨hroom, hhead, hcount, hsize⟩
  simp only [lift, bind_ok] at h
  split at h
  · rename_i fits
    exact .whole measured fits h
  · rename_i over
    obtain ⟨required, hreq, h⟩ := bind_eq_ok.mp h
    obtain ⟨part, hpart, h⟩ := bind_eq_ok.mp h
    split at h
    · rename_i fits
      exact .required measured over ((sub_iff _ _ _).mp hreq) hpart fits h
    · rename_i partOver
      exact .truncated measured over ((sub_iff _ _ _).mp hreq) hpart partOver h

private theorem of_sized {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {rp : responder.write.Reply} {on : responder.Transport} {out : Slice Std.U8}
    {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
    (sized : Sized mem s query rp on out res s' out') :
    (do
      let room ← responder.write.limit on query s.config.udp_payload
      let head ← responder.write.Server.head_size mem s rp
      let i ← responder.write.Reply.records rp
      let i1 ← responder.write.Server.section_size mem s rp 0#usize i
      let full ← lift (core.num.Usize.saturating_add head i1)
      if full <= room
      then responder.write.Server.emit mem s query rp false i out
      else
        let required ← i - rp.extra
        let i2 ← responder.write.Server.section_size mem s rp 0#usize required
        let part ← lift (core.num.Usize.saturating_add head i2)
        if part <= room
        then responder.write.Server.emit mem s query rp false required out
        else responder.write.Server.emit_truncated mem s query rp out) = ok (res, s', out') := by
  cases sized with
  | whole measured fits emit =>
    rw [measured.limit, bind_ok, measured.head, bind_ok, measured.records, bind_ok, measured.size,
      bind_ok]
    simp only [lift, bind_ok, fits, ↓reduceIte, emit]
  | required measured over drop partSize fits emit =>
    rw [measured.limit, bind_ok, measured.head, bind_ok, measured.records, bind_ok, measured.size,
      bind_ok]
    simp only [lift, bind_ok, over, ↓reduceIte, (sub_iff _ _ _).mpr drop, partSize, fits, emit]
  | truncated measured over drop partSize partOver emit =>
    rw [measured.limit, bind_ok, measured.head, bind_ok, measured.records, bind_ok, measured.size,
      bind_ok]
    simp only [lift, bind_ok, over, ↓reduceIte, (sub_iff _ _ _).mpr drop, partSize, partOver, emit]

theorem finish_to_run (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (out : Slice Std.U8)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8)
    (h : responder.write.Server.finish mem s query rp on out = ok (res, s', out')) :
    FinishRun mem s query rp on out res s' out' := by
  unfold responder.write.Server.finish at h
  cases hopt : rp.opt with
  | false =>
    simp only [hopt, Bool.false_eq_true, ↓reduceIte] at h
    exact .plain hopt (sized_to mem s query rp on out res s' out' h)
  | true =>
    simp only [hopt, ↓reduceIte] at h
    obtain ⟨base, hbase, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨o, s1, rp1⟩, hstage, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    cases o with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .unstaged hopt ((add_iff _ _ _).mp hbase) hstage
    | some row =>
      obtain ⟨⟨b, s2⟩, hput, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .unplaced hopt ((add_iff _ _ _).mp hbase) hstage hput
      | true =>
        simp only [↓reduceIte] at h
        exact .placed hopt ((add_iff _ _ _).mp hbase) hstage hput
          (sized_to mem s2 query rp1 on out res s' out' h)

theorem finish_of_run {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {rp : responder.write.Reply} {on : responder.Transport} {out : Slice Std.U8}
    {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
    (run : FinishRun mem s query rp on out res s' out') :
    responder.write.Server.finish mem s query rp on out = ok (res, s', out') := by
  unfold responder.write.Server.finish
  cases run with
  | plain noOpt sized =>
    simp only [noOpt, Bool.false_eq_true, ↓reduceIte]
    exact of_sized mem sized
  | unstaged withOpt optAt stage =>
    simp only [withOpt, ↓reduceIte, (add_iff _ _ _).mpr optAt, bind_ok, stage]
    simp only [uncurry_apply_pair]
  | unplaced withOpt optAt stage put =>
    simp only [withOpt, ↓reduceIte, (add_iff _ _ _).mpr optAt, bind_ok, stage]
    simp only [uncurry_apply_pair]
    rw [put, bind_ok]
    simp only [uncurry_apply_pair]
    simp
  | placed withOpt optAt stage put sized =>
    simp only [withOpt, ↓reduceIte, (add_iff _ _ _).mpr optAt, bind_ok, stage]
    simp only [uncurry_apply_pair]
    rw [put, bind_ok]
    simp only [uncurry_apply_pair]
    simp only [↓reduceIte]
    exact of_sized mem sized

/-- The effect lemma of `Server::finish`. -/
theorem finish_effect (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (out : Slice Std.U8)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8) :
    responder.write.Server.finish mem s query rp on out = ok (res, s', out') ↔
      FinishRun mem s query rp on out res s' out' :=
  ⟨finish_to_run mem s query rp on out res s' out', finish_of_run mem⟩

end DnsEffect.Responder.Write
