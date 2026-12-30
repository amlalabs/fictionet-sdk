import DnsEngine.Effect.Responder.Write.Room

/-! # `Server::finish`, the one place proofs read it

`finish` writes a reply out. It first asks for the reply's room (`room`), which
may take the Blocked error off the reply. With OPT, it stages the OPT record
(`stage_opt`) and puts it after the answer and authority sections (row
`answers + authorities`); a reply whose OPT cannot be staged or placed is
dropped. Then (`Sized`) it measures the reply against the room: the whole reply
when it fits, else the reply without the extra additional records when that
fits, else the truncated reply (`emit_truncated`). `finish_effect` states each
outcome as `FinishRun`. It is the only proof that unfolds
`responder.write.Server.finish`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- What `finish` measures of the reply `rp` on server `s` before it picks
how much to emit: the header size `head`, the record count `count` and the
size `size` of all `count` records. -/
structure Measured (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (head count size : Std.Usize) :
    Prop where
  head : responder.write.Server.head_size mem s rp = ok head
  records : responder.write.Reply.records rp = ok count
  size : responder.write.Server.section_size mem s rp 0#usize count = ok size

/-- The tail of `finish`: the whole reply when header and records fit
`room`; else the reply without its `extra` additional records (`required`
of them) when that fits; else `emit_truncated`. -/
inductive Sized (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (room : Std.Usize) (out : Slice Std.U8) :
    responder.Outcome → responder.Server M Z R B O S X → Slice Std.U8 → Prop
  | whole {head count size : Std.Usize} {res : responder.Outcome}
      {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (measured : Measured mem s rp head count size)
      (fits : core.num.Usize.saturating_add head size ≤ room)
      (emit : responder.write.Server.emit mem s query rp false count
        (core.num.Usize.saturating_add head size) out = ok (res, s', out')) :
      Sized s query rp room out res s' out'
  | required {head count size required part : Std.Usize} {res : responder.Outcome}
      {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (measured : Measured mem s rp head count size)
      (over : ¬ core.num.Usize.saturating_add head size ≤ room)
      (drop : required.val + rp.extra.val = count.val)
      (partSize : responder.write.Server.section_size mem s rp 0#usize required = ok part)
      (fits : core.num.Usize.saturating_add head part ≤ room)
      (emit : responder.write.Server.emit mem s query rp false required
        (core.num.Usize.saturating_add head part) out = ok (res, s', out')) :
      Sized s query rp room out res s' out'
  | truncated {head count size required part : Std.Usize} {res : responder.Outcome}
      {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (measured : Measured mem s rp head count size)
      (over : ¬ core.num.Usize.saturating_add head size ≤ room)
      (drop : required.val + rp.extra.val = count.val)
      (partSize : responder.write.Server.section_size mem s rp 0#usize required = ok part)
      (partOver : ¬ core.num.Usize.saturating_add head part ≤ room)
      (emit : responder.write.Server.emit_truncated mem s query rp out = ok (res, s', out')) :
      Sized s query rp room out res s' out'

/-- A run of `finish` in the room `room`: without OPT, `Sized` on the reply as
it is; with OPT, dropped when `stage_opt` stages no OPT record or `put` cannot
place it at row `base` (`answers + authorities`), else `Sized` on the staged
reply. -/
inductive FinishRun (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (room : Std.Usize) (out : Slice Std.U8) :
    responder.Outcome → responder.Server M Z R B O S X → Slice Std.U8 → Prop
  | plain {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (noOpt : rp.opt = false) (sized : Sized mem s query rp room out res s' out') :
      FinishRun s query rp room out res s' out'
  | unstaged {base : Std.Usize} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      (withOpt : rp.opt = true) (optAt : base.val = rp.answers.val + rp.authorities.val)
      (stage : responder.write.Server.stage_opt mem s query rp = ok (none, s1, rp1)) :
      FinishRun s query rp room out .Dropped s1 out
  | unplaced {base : Std.Usize} {row : fictionet_proto_dns.dns_message.Record}
      {s1 s2 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      (withOpt : rp.opt = true) (optAt : base.val = rp.answers.val + rp.authorities.val)
      (stage : responder.write.Server.stage_opt mem s query rp = ok (some row, s1, rp1))
      (put : responder.write.Server.put mem s1 base row = ok (false, s2)) :
      FinishRun s query rp room out .Dropped s2 out
  | placed {base : Std.Usize} {row : fictionet_proto_dns.dns_message.Record}
      {s1 s2 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (withOpt : rp.opt = true) (optAt : base.val = rp.answers.val + rp.authorities.val)
      (stage : responder.write.Server.stage_opt mem s query rp = ok (some row, s1, rp1))
      (put : responder.write.Server.put mem s1 base row = ok (true, s2))
      (sized : Sized mem s2 query rp1 room out res s' out') :
      FinishRun s query rp room out res s' out'

private theorem sized_to (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (room : Std.Usize) (out : Slice Std.U8)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8)
    (h : (do
      let head ← responder.write.Server.head_size mem s rp
      let i ← responder.write.Reply.records rp
      let i1 ← responder.write.Server.section_size mem s rp 0#usize i
      let full ← lift (core.num.Usize.saturating_add head i1)
      if full <= room
      then responder.write.Server.emit mem s query rp false i full out
      else
        let required ← i - rp.extra
        let i2 ← responder.write.Server.section_size mem s rp 0#usize required
        let part ← lift (core.num.Usize.saturating_add head i2)
        if part <= room
        then responder.write.Server.emit mem s query rp false required part out
        else responder.write.Server.emit_truncated mem s query rp out) = ok (res, s', out')) :
    Sized mem s query rp room out res s' out' := by
  obtain ⟨head, hhead, h⟩ := Library.bind_eq_ok.mp h
  obtain ⟨count, hcount, h⟩ := Library.bind_eq_ok.mp h
  obtain ⟨size, hsize, h⟩ := Library.bind_eq_ok.mp h
  have measured : Measured mem s rp head count size := ⟨hhead, hcount, hsize⟩
  simp only [lift, bind_ok] at h
  split at h
  · rename_i fits
    exact .whole measured fits h
  · rename_i over
    obtain ⟨required, hreq, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨part, hpart, h⟩ := Library.bind_eq_ok.mp h
    split at h
    · rename_i fits
      exact .required measured over ((Library.sub_iff _ _ _).mp hreq).symm hpart fits h
    · rename_i partOver
      exact .truncated measured over ((Library.sub_iff _ _ _).mp hreq).symm hpart partOver h

private theorem of_sized {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {rp : responder.write.Reply} {room : Std.Usize} {out : Slice Std.U8}
    {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
    (sized : Sized mem s query rp room out res s' out') :
    (do
      let head ← responder.write.Server.head_size mem s rp
      let i ← responder.write.Reply.records rp
      let i1 ← responder.write.Server.section_size mem s rp 0#usize i
      let full ← lift (core.num.Usize.saturating_add head i1)
      if full <= room
      then responder.write.Server.emit mem s query rp false i full out
      else
        let required ← i - rp.extra
        let i2 ← responder.write.Server.section_size mem s rp 0#usize required
        let part ← lift (core.num.Usize.saturating_add head i2)
        if part <= room
        then responder.write.Server.emit mem s query rp false required part out
        else responder.write.Server.emit_truncated mem s query rp out) = ok (res, s', out') := by
  cases sized with
  | whole measured fits emit =>
    simp only [measured.head, bind_ok, measured.records, measured.size, lift, fits,
      ↓reduceIte, emit]
  | required measured over drop partSize fits emit =>
    simp only [measured.head, bind_ok, measured.records, measured.size, lift, over,
      ↓reduceIte, (Library.sub_iff _ _ _).mpr drop.symm, partSize, fits, emit]
  | truncated measured over drop partSize partOver emit =>
    simp only [measured.head, bind_ok, measured.records, measured.size, lift, over,
      ↓reduceIte, (Library.sub_iff _ _ _).mpr drop.symm, partSize, partOver, emit]

theorem finish_to_run (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (truncate : responder.Truncate) (out : Slice Std.U8)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8)
    (h : responder.write.Server.finish mem s query rp on truncate out = ok (res, s', out')) :
    ∃ room rp0, responder.write.Server.room mem s query rp on truncate = ok (room, rp0) ∧
      FinishRun mem s query rp0 room out res s' out' := by
  unfold responder.write.Server.finish at h
  obtain ⟨room, rp0, isRoom, h⟩ := Library.bind_pair_ok_inv h
  refine ⟨room, rp0, isRoom, ?_⟩
  cases hopt : rp0.opt with
  | false =>
    simp only [hopt, Bool.false_eq_true, ↓reduceIte] at h
    exact .plain hopt (sized_to mem s query rp0 room out res s' out' h)
  | true =>
    simp only [hopt, ↓reduceIte] at h
    obtain ⟨base, hbase, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨o, s1, rp1, hstage, h⟩ := Library.bind_triple_ok_inv h
    cases o with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .unstaged hopt ((Library.add_iff _ _ _).mp hbase) hstage
    | some row =>
      obtain ⟨b, s2, hput, h⟩ := Library.bind_pair_ok_inv h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .unplaced hopt ((Library.add_iff _ _ _).mp hbase) hstage hput
      | true =>
        simp only [↓reduceIte] at h
        exact .placed hopt ((Library.add_iff _ _ _).mp hbase) hstage hput
          (sized_to mem s2 query rp1 room out res s' out' h)

theorem finish_of_run {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {rp rp0 : responder.write.Reply} {on : responder.Transport} {truncate : responder.Truncate} {room : Std.Usize} {out : Slice Std.U8}
    {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
    (isRoom : responder.write.Server.room mem s query rp on truncate = ok (room, rp0))
    (run : FinishRun mem s query rp0 room out res s' out') :
    responder.write.Server.finish mem s query rp on truncate out = ok (res, s', out') := by
  unfold responder.write.Server.finish
  rw [isRoom, Library.bind_ok_pair]
  cases run with
  | plain noOpt sized =>
    simp only [noOpt, Bool.false_eq_true, ↓reduceIte]
    exact of_sized mem sized
  | unstaged withOpt optAt stage =>
    simp only [withOpt, ↓reduceIte, (Library.add_iff _ _ _).mpr optAt, bind_ok, stage]
    rfl
  | unplaced withOpt optAt stage put =>
    simp only [withOpt, ↓reduceIte, (Library.add_iff _ _ _).mpr optAt, bind_ok, stage,
      uncurry_apply_pair, put, Bool.false_eq_true]
  | placed withOpt optAt stage put sized =>
    simp only [withOpt, ↓reduceIte, (Library.add_iff _ _ _).mpr optAt, bind_ok, stage,
      uncurry_apply_pair, put]
    exact of_sized mem sized

/-- The effect lemma of `Server::finish`. -/
theorem finish_effect (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (truncate : responder.Truncate) (out : Slice Std.U8)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8) :
    responder.write.Server.finish mem s query rp on truncate out = ok (res, s', out') ↔
      ∃ room rp0, responder.write.Server.room mem s query rp on truncate = ok (room, rp0) ∧
        FinishRun mem s query rp0 room out res s' out' :=
  ⟨finish_to_run mem s query rp on truncate out res s' out', fun ⟨_, _, isRoom, run⟩ => finish_of_run mem isRoom run⟩

end DnsEffect.Responder.Write
