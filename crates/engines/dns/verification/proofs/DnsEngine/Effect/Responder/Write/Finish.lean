import FictionetEngineDns
import Library

/-! # `Server::finish`, the one place proofs read it

`finish` writes a reply out. With OPT, it first stages the OPT record
(`stage_opt`) and puts it after the answer and authority sections (row
`answers + authorities`); a reply whose OPT cannot be staged or placed is
dropped. Then (`Sized`) it measures the reply against the reply room
(`FinishRoom`: the transport's limit when `truncate` is `AsNeeded`, or `0`
when `truncate` is `Always`): the whole reply when it fits, else the reply
without the extra additional records when that fits, else the truncated reply
(`emit_truncated`). `finish_effect` states each outcome as `FinishRun`. It is
the only proof that unfolds `responder.write.Server.finish`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- The room `finish` measures the reply against: the transport's limit when
`s.truncate` is `AsNeeded`, or `0` when `s.truncate` is `Always`. -/
inductive FinishRoom (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (on : responder.Transport) : Std.Usize → Prop
  /-- Normal replies: limited by the transport's payload limit. -/
  | asNeeded {room : Std.Usize}
      (mode : s.truncate = .AsNeeded)
      (limit : responder.write.limit on query s.config.udp_payload
        s.config.nocookie_udp_bytes_max = ok room) :
      FinishRoom s query on room
  /-- Forced truncation (`Server::answer_truncated`): room is `0`. -/
  | always (mode : s.truncate = .Always) :
      FinishRoom s query on 0#usize

/-- What `finish` measures of the reply `rp` on server `s` before it picks
how much to emit: the reply room `room` (`FinishRoom`), the header size `head`,
the record count `count` and the size `size` of all `count` records. -/
structure Measured (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (room head count size : Std.Usize) :
    Prop where
  room_of : FinishRoom s query on room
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
      (emit : responder.write.Server.emit mem s query rp false count
        (core.num.Usize.saturating_add head size) out = ok (res, s', out')) :
      Sized s query rp on out res s' out'
  | required {room head count size required part : Std.Usize} {res : responder.Outcome}
      {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
      (measured : Measured mem s query rp on room head count size)
      (over : ¬ core.num.Usize.saturating_add head size ≤ room)
      (drop : required.val + rp.extra.val = count.val)
      (partSize : responder.write.Server.section_size mem s rp 0#usize required = ok part)
      (fits : core.num.Usize.saturating_add head part ≤ room)
      (emit : responder.write.Server.emit mem s query rp false required
        (core.num.Usize.saturating_add head part) out = ok (res, s', out')) :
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
`base` (`answers + authorities`), else `Sized` on the staged reply. -/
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

private theorem room_match_to {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {on : responder.Transport} {c : responder.Config} {t : responder.Truncate} {room : Std.Usize}
    (h : (match s.truncate with
      | responder.Truncate.AsNeeded => do
          let room1 ←
            responder.write.limit on query s.config.udp_payload s.config.nocookie_udp_bytes_max
          ok (s.config, responder.Truncate.AsNeeded, room1)
      | responder.Truncate.Always =>
          ok (s.config, responder.Truncate.Always, 0#usize)) = ok (c, t, room)) :
    c = s.config ∧ t = s.truncate ∧ FinishRoom s query on room := by
  have htr : s.truncate = .AsNeeded ∨ s.truncate = .Always := by
    cases s.truncate <;> simp
  rcases htr with hmode | hmode
  · simp only [hmode] at h
    obtain ⟨r1, hr1, hok⟩ := Library.bind_ok_inv h
    have hEq := Library.ok_inj hok
    rcases Prod.mk.inj hEq with ⟨hc, hEq⟩
    rcases Prod.mk.inj hEq with ⟨ht, hrm⟩
    rw [hrm] at hr1
    exact ⟨hc.symm, ht.symm.trans hmode.symm, .asNeeded hmode hr1⟩
  · simp only [hmode] at h
    have hEq := Library.ok_inj h
    rcases Prod.mk.inj hEq with ⟨hc, hEq⟩
    rcases Prod.mk.inj hEq with ⟨ht, hrm⟩
    rw [← hrm]
    exact ⟨hc.symm, ht.symm.trans hmode.symm, .always hmode⟩

private theorem room_match_of {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {on : responder.Transport} {room : Std.Usize}
    (h : FinishRoom s query on room) :
    (match s.truncate with
      | responder.Truncate.AsNeeded => do
          let room1 ←
            responder.write.limit on query s.config.udp_payload s.config.nocookie_udp_bytes_max
          ok (s.config, responder.Truncate.AsNeeded, room1)
      | responder.Truncate.Always =>
          ok (s.config, responder.Truncate.Always, 0#usize)) = ok (s.config, s.truncate, room) := by
  cases h with
  | asNeeded mode limit =>
    simp only [mode, limit, bind_ok]
  | always mode =>
    simp only [mode]

private theorem sized_to (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (rp : responder.write.Reply) (on : responder.Transport) (out : Slice Std.U8)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8)
    (h : (do
      let (c, t, room) ←
        match s.truncate with
        | responder.Truncate.AsNeeded => do
            let room1 ←
              responder.write.limit on query s.config.udp_payload s.config.nocookie_udp_bytes_max
            ok (s.config, responder.Truncate.AsNeeded, room1)
        | responder.Truncate.Always =>
            ok (s.config, responder.Truncate.Always, 0#usize)
      let head ← responder.write.Server.head_size mem { s with config := c, truncate := t } rp
      let i ← responder.write.Reply.records rp
      let i1 ← responder.write.Server.section_size mem { s with config := c, truncate := t } rp 0#usize i
      let full ← lift (core.num.Usize.saturating_add head i1)
      if full <= room
      then responder.write.Server.emit mem { s with config := c, truncate := t } query rp false i full out
      else
        let required ← i - rp.extra
        let i2 ← responder.write.Server.section_size mem { s with config := c, truncate := t } rp 0#usize required
        let part ← lift (core.num.Usize.saturating_add head i2)
        if part <= room
        then responder.write.Server.emit mem { s with config := c, truncate := t } query rp false required part out
        else responder.write.Server.emit_truncated mem { s with config := c, truncate := t } query rp out) = ok (res, s', out')) :
    Sized mem s query rp on out res s' out' := by
  obtain ⟨c, t, room, hrm, h⟩ := Library.bind_triple_ok_inv h
  obtain ⟨hc, ht, hroom⟩ := room_match_to hrm
  subst hc; subst ht
  obtain ⟨head, hhead, h⟩ := Library.bind_eq_ok.mp h
  obtain ⟨count, hcount, h⟩ := Library.bind_eq_ok.mp h
  obtain ⟨size, hsize, h⟩ := Library.bind_eq_ok.mp h
  have measured : Measured mem s query rp on room head count size := ⟨hroom, hhead, hcount, hsize⟩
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
    {rp : responder.write.Reply} {on : responder.Transport} {out : Slice Std.U8}
    {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
    (sized : Sized mem s query rp on out res s' out') :
    (do
      let (c, t, room) ←
        match s.truncate with
        | responder.Truncate.AsNeeded => do
            let room1 ←
              responder.write.limit on query s.config.udp_payload s.config.nocookie_udp_bytes_max
            ok (s.config, responder.Truncate.AsNeeded, room1)
        | responder.Truncate.Always =>
            ok (s.config, responder.Truncate.Always, 0#usize)
      let head ← responder.write.Server.head_size mem { s with config := c, truncate := t } rp
      let i ← responder.write.Reply.records rp
      let i1 ← responder.write.Server.section_size mem { s with config := c, truncate := t } rp 0#usize i
      let full ← lift (core.num.Usize.saturating_add head i1)
      if full <= room
      then responder.write.Server.emit mem { s with config := c, truncate := t } query rp false i full out
      else
        let required ← i - rp.extra
        let i2 ← responder.write.Server.section_size mem { s with config := c, truncate := t } rp 0#usize required
        let part ← lift (core.num.Usize.saturating_add head i2)
        if part <= room
        then responder.write.Server.emit mem { s with config := c, truncate := t } query rp false required part out
        else responder.write.Server.emit_truncated mem { s with config := c, truncate := t } query rp out) = ok (res, s', out') := by
  cases sized with
  | whole measured fits emit =>
    rw [room_match_of measured.room_of, Library.bind_ok_triple]
    simp only [measured.head, bind_ok, measured.records, measured.size, lift, fits,
      ↓reduceIte, emit]
  | required measured over drop partSize fits emit =>
    rw [room_match_of measured.room_of, Library.bind_ok_triple]
    simp only [measured.head, bind_ok, measured.records, measured.size, lift, over,
      ↓reduceIte, (Library.sub_iff _ _ _).mpr drop.symm, partSize, fits, emit]
  | truncated measured over drop partSize partOver emit =>
    rw [room_match_of measured.room_of, Library.bind_ok_triple]
    simp only [measured.head, bind_ok, measured.records, measured.size, lift, over,
      ↓reduceIte, (Library.sub_iff _ _ _).mpr drop.symm, partSize, partOver, emit]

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
    (rp : responder.write.Reply) (on : responder.Transport) (out : Slice Std.U8)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8) :
    responder.write.Server.finish mem s query rp on out = ok (res, s', out') ↔
      FinishRun mem s query rp on out res s' out' :=
  ⟨finish_to_run mem s query rp on out res s' out', finish_of_run mem⟩

end DnsEffect.Responder.Write
