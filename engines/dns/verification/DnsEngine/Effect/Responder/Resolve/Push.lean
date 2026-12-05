import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::push`, the one place proofs read it

`push` puts a staged record at the end of a section: the answers, the
authorities, the glue or the other additional records (OPT's row sits
between the authorities and the glue). It refuses, with `Full`, when the
records, the new one and OPT's row would not fit the sections arena, or
when `put` does not take the row.

`push_effect` states a run as `Run`: `full`, `refused` or `pushed`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- OPT's row: 1 when the reply carries OPT. -/
def optRow (reply : responder.write.Reply) : Nat := if reply.opt then 1 else 0

/-- The row `push` puts a record of `part` at: the end of that section. -/
def slot (reply : responder.write.Reply) : responder.resolve.Part → Nat
  | .Answer => reply.answers.val
  | .Authority => reply.answers.val + reply.authorities.val
  | .Glue => reply.answers.val + reply.authorities.val + optRow reply + reply.glue.val
  | .Extra => reply.answers.val + reply.authorities.val + optRow reply + reply.glue.val +
      reply.extra.val

/-- The rows of the reply `push` needs room for besides the new one: its
records and, without OPT, OPT's row all the same. -/
def needed (reply : responder.write.Reply) : Nat :=
  reply.answers.val + reply.authorities.val + optRow reply + reply.glue.val + reply.extra.val + 1 +
    (1 - optRow reply)

/-- `reply'` is `reply` with one more record in `part`. -/
inductive Grown (reply : responder.write.Reply) : responder.resolve.Part → responder.write.Reply → Prop
  | answer {n : Usize} (count : n.val = reply.answers.val + 1) :
      Grown reply .Answer { reply with answers := n }
  | authority {n : Usize} (count : n.val = reply.authorities.val + 1) :
      Grown reply .Authority { reply with authorities := n }
  | glue {n : Usize} (count : n.val = reply.glue.val + 1) :
      Grown reply .Glue { reply with glue := n }
  | extra {n : Usize} (count : n.val = reply.extra.val + 1) :
      Grown reply .Extra { reply with extra := n }

/-- The record `push` is handed: owner `nameAt` to `nameEnd` in the stage,
TYPE, CLASS and TTL, RDATA `dataAt` to `dataEnd` in the stage. -/
structure Built (rec : fictionet_proto_dns.dns_message.Record) (nameAt nameEnd : Usize)
    (kind cls : Std.U16) (ttl : Std.U32) (dataAt dataEnd : Usize) : Prop where
  name_start : rec.name.wire.start = nameAt
  name_end : rec.name.wire.end = nameEnd
  kind : rec.kind = kind
  class_ : rec.class = cls
  ttl : rec.ttl = ttl
  data_start : rec.data.start = dataAt
  data_end : rec.data.end = dataEnd

section
variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What a run of `push` answered. -/
inductive Run (s : responder.Server M Z R B O S X) (reply : responder.write.Reply)
    (part : responder.resolve.Part) (record : fictionet_proto_dns.dns_message.Record) :
    core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | full {rows : Slice fictionet_proto_dns.dns_message.Record}
      (view : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
      (fits : needed reply ≤ Usize.max) (over : rows.length < needed reply) :
      Run s reply part record (.Err ()) s reply
  | refused {rows : Slice fictionet_proto_dns.dns_message.Record} {n : Usize}
      {s1 : responder.Server M Z R B O S X}
      (view : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
      (room : needed reply ≤ rows.length) (at_ : n.val = slot reply part)
      (put : responder.write.Server.put MI s n record = ok (false, s1)) :
      Run s reply part record (.Err ()) s1 reply
  | pushed {rows : Slice fictionet_proto_dns.dns_message.Record} {n : Usize}
      {s1 : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (view : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
      (room : needed reply ≤ rows.length) (at_ : n.val = slot reply part)
      (put : responder.write.Server.put MI s n record = ok (true, s1))
      (grown : Grown reply part reply') :
      Run s reply part record (.Ok ()) s1 reply'

private theorem opt_eq (reply : responder.write.Reply) :
    (if reply.opt then ok 1#usize else ok 0#usize : Result Usize) =
      ok (if reply.opt then 1#usize else 0#usize) := by
  split <;> rfl

private theorem opt_val (reply : responder.write.Reply) :
    (if reply.opt then 1#usize else 0#usize).val = optRow reply := by
  unfold optRow; split <;> rfl

theorem optRow_le (reply : responder.write.Reply) : optRow reply ≤ 1 := by
  unfold optRow; split <;> omega

/-- `Reply::records` counts every record and OPT's row, when the count is a word. -/
private theorem records_val {reply : responder.write.Reply} {k : Usize}
    (h : responder.write.Reply.records reply = ok k) :
    k.val = reply.answers.val + reply.authorities.val + optRow reply + reply.glue.val +
      reply.extra.val := by
  unfold responder.write.Reply.records responder.write.Reply.additional at h
  obtain ⟨a, ha, h⟩ := bind_inv h
  obtain ⟨c, hc, h⟩ := bind_inv h
  simp only [opt_eq, bind_ok, bind_tc_ok] at hc
  obtain ⟨b, hb, hc⟩ := bind_inv hc
  have := add_val ha; have := add_val hb; have := add_val hc; have := add_val h
  have := opt_val reply
  omega

private theorem records_of_fits {reply : responder.write.Reply}
    (h : reply.answers.val + reply.authorities.val + optRow reply + reply.glue.val +
      reply.extra.val ≤ Usize.max) :
    ∃ k, responder.write.Reply.records reply = ok k := by
  have ho := opt_val reply
  obtain ⟨a, ha, hav⟩ := add_fits reply.answers reply.authorities (by omega)
  obtain ⟨b, hb, hbv⟩ := add_fits (if reply.opt then 1#usize else 0#usize) reply.glue (by omega)
  obtain ⟨c, hc, hcv⟩ := add_fits b reply.extra (by omega)
  obtain ⟨k, hk, -⟩ := add_fits a c (by omega)
  refine ⟨k, ?_⟩
  unfold responder.write.Reply.records responder.write.Reply.additional
  simp only [ha, opt_eq, hb, hc, hk, bind_ok, bind_tc_ok]

/-- The words `push` computes before the room test: the records, and that
plus the new row and OPT's. -/
private theorem room_ok (reply : responder.write.Reply) (fits : needed reply ≤ Usize.max) :
    ∃ k i1 i3 : Usize, responder.write.Reply.records reply = ok k ∧ k + 1#usize = ok i1 ∧
      i1 + (if reply.opt then 0#usize else 1#usize) = ok i3 ∧ i3.val = needed reply := by
  have ho := opt_val reply
  have hl := optRow_le reply
  have e1 : (1#usize : Usize).val = 1 := rfl
  have hi2v : (if reply.opt then 0#usize else 1#usize).val = 1 - optRow reply := by
    unfold optRow; split <;> rfl
  unfold needed at fits
  obtain ⟨k, hk⟩ := records_of_fits (reply := reply) (by omega)
  have hkv := records_val hk
  obtain ⟨i1, hi1, hi1v⟩ := add_fits k 1#usize (by omega)
  obtain ⟨i3, hi3, hi3v⟩ := add_fits i1 (if reply.opt then 0#usize else 1#usize) (by omega)
  refine ⟨k, i1, i3, ?_⟩
  exact ⟨hk, hi1, hi3, by unfold needed; omega⟩

private theorem sub_opt (reply : responder.write.Reply) :
    1#usize - (if reply.opt then 1#usize else 0#usize) = ok (if reply.opt then 0#usize else 1#usize) := by
  split <;> exact sub_eq_of_val (by simp)

private theorem needed_le_max {reply : responder.write.Reply}
    {rows : Slice fictionet_proto_dns.dns_message.Record} (h : needed reply ≤ rows.length) :
    needed reply ≤ Usize.max := by
  have := rows.property; simp only [Slice.length] at h ⊢; scalar_tac

theorem slot_le (reply : responder.write.Reply) (part : responder.resolve.Part) :
    slot reply part + 1 ≤ needed reply := by
  have := optRow_le reply
  unfold needed
  cases part <;> simp only [slot] <;> omega

variable {MI}

/-- A `Run` is a run of `push`. -/
theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {part : responder.resolve.Part} {record : fictionet_proto_dns.dns_message.Record}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply} (run : Run MI s reply part record r s' reply') :
    responder.resolve.Server.push MI s reply part record = ok (r, s', reply') := by
  have fits : needed reply ≤ Usize.max := by
    cases run with
    | full _ fits _ => exact fits
    | refused _ room _ _ => exact needed_le_max room
    | pushed _ room _ _ _ => exact needed_le_max room
  obtain ⟨k, i1, i3, hroom⟩ := room_ok reply fits
  obtain ⟨hk, hi1, hi3, hi3v⟩ := hroom
  have ho := opt_val reply
  have hl := optRow_le reply
  have hsl := slot_le reply part
  -- the sums the slot is computed with, all below `needed`
  obtain ⟨a, ha, hav⟩ := add_fits reply.answers reply.authorities (by unfold needed at fits; omega)
  obtain ⟨b, hb, hbv⟩ := add_fits a (if reply.opt then 1#usize else 0#usize) (by
    unfold needed at fits; omega)
  obtain ⟨c, hc, hcv⟩ := add_fits b reply.glue (by unfold needed at fits; omega)
  obtain ⟨d, hd, hdv⟩ := add_fits c reply.extra (by unfold needed at fits; omega)
  unfold responder.resolve.Server.push
  simp only [opt_eq, bind_ok, bind_tc_ok, hk, hi1, sub_opt, hi3]
  cases run with
  | @full rows view fits over =>
    have hgt : i3 > Slice.len rows := by scalar_tac
    simp only [view, bind_ok, hgt, ↓reduceIte]
  | @refused rows n s1 view room at_ put =>
    have hgt : ¬ i3 > Slice.len rows := by scalar_tac
    simp only [view, bind_ok, hgt, ↓reduceIte]
    cases part <;> simp only [slot] at at_
    · have : reply.answers = n := UScalar.eq_of_val_eq at_.symm
      subst this; simp only [bind_ok, put, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · have : a = n := UScalar.eq_of_val_eq (by omega)
      subst this; simp only [ha, bind_ok, put, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · have : c = n := UScalar.eq_of_val_eq (by omega)
      subst this; simp only [ha, hb, hc, bind_ok, put, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · have : d = n := UScalar.eq_of_val_eq (by omega)
      subst this; simp only [ha, hb, hc, hd, bind_ok, put, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | @pushed rows n s1 reply' view room at_ put grown =>
    have hgt : ¬ i3 > Slice.len rows := by scalar_tac
    simp only [view, bind_ok, hgt, ↓reduceIte]
    cases grown <;> simp only [slot] at at_
    · have : reply.answers = n := UScalar.eq_of_val_eq at_.symm
      subst this; simp only [bind_ok, put, uncurry_apply_pair, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega)]
      simp only [bind_ok]
    · have : a = n := UScalar.eq_of_val_eq (by omega)
      subst this; simp only [ha, bind_ok, put, uncurry_apply_pair, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega)]
      simp only [bind_ok]
    · have : c = n := UScalar.eq_of_val_eq (by omega)
      subst this; simp only [ha, hb, hc, bind_ok, put, uncurry_apply_pair, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega)]
      simp only [bind_ok]
    · have : d = n := UScalar.eq_of_val_eq (by omega)
      subst this; simp only [ha, hb, hc, hd, bind_ok, put, uncurry_apply_pair, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega)]
      simp only [bind_ok]

/-- A run of `push` is a `Run`. -/
theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {part : responder.resolve.Part} {record : fictionet_proto_dns.dns_message.Record}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply}
    (h : responder.resolve.Server.push MI s reply part record = ok (r, s', reply')) :
    Run MI s reply part record r s' reply' := by
  have ho := opt_val reply
  have hl := optRow_le reply
  unfold responder.resolve.Server.push at h
  obtain ⟨opt, hopt, h⟩ := bind_inv h
  rw [opt_eq] at hopt
  obtain rfl := DnsEffect.Lib.ok_inj hopt
  obtain ⟨rows, view, h⟩ := bind_inv h
  obtain ⟨k, hk, h⟩ := bind_inv h
  have hkv := records_val hk
  obtain ⟨i1, hi1, h⟩ := bind_inv h
  obtain ⟨i2, hi2, h⟩ := bind_inv h
  obtain ⟨i3, hi3, h⟩ := bind_inv h
  have hi1v := add_val hi1
  have hi2v := sub_val hi2
  have hi3v := add_val hi3
  have e1 : (1#usize : Usize).val = 1 := rfl
  have hneed : i3.val = needed reply := by
    unfold needed; omega
  have hsl := slot_le reply part
  split at h
  · obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
    exact .full view (by have := i3.hBounds; scalar_tac) (by scalar_tac)
  · rename_i hle
    have room : needed reply ≤ rows.length := by scalar_tac
    obtain ⟨n, hn, h⟩ := bind_inv h
    have hnv : n.val = slot reply part := by
      cases part <;> simp only [slot, optRow] at hn hsl ⊢
      · rw [DnsEffect.Lib.ok_inj hn]
      · exact add_val hn
      · obtain ⟨a, ha, hn⟩ := bind_inv hn
        obtain ⟨b, hb, hn⟩ := bind_inv hn
        have := add_val ha; have := add_val hb; have := add_val hn
        unfold optRow at ho; omega
      · obtain ⟨a, ha, hn⟩ := bind_inv hn
        obtain ⟨b, hb, hn⟩ := bind_inv hn
        obtain ⟨c, hc, hn⟩ := bind_inv hn
        have := add_val ha; have := add_val hb; have := add_val hc; have := add_val hn
        unfold optRow at ho; omega
    obtain ⟨⟨b, s1⟩, put, h⟩ := bind_inv h
    simp only [uncurry_apply_pair] at h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .refused view room hnv put
    · simp only [↓reduceIte] at h
      cases part
      · obtain ⟨i4, hi4, h⟩ := bind_inv h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .pushed view room hnv put (.answer (by have := add_val hi4; simpa using this))
      · obtain ⟨i4, hi4, h⟩ := bind_inv h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .pushed view room hnv put (.authority (by have := add_val hi4; simpa using this))
      · obtain ⟨i4, hi4, h⟩ := bind_inv h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .pushed view room hnv put (.glue (by have := add_val hi4; simpa using this))
      · obtain ⟨i4, hi4, h⟩ := bind_inv h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .pushed view room hnv put (.extra (by have := add_val hi4; simpa using this))

/-- The effect lemma of `push`. -/
theorem push_effect (s : responder.Server M Z R B O S X) (reply : responder.write.Reply)
    (part : responder.resolve.Part) (record : fictionet_proto_dns.dns_message.Record)
    (r : core.result.Result Unit responder.resolve.Full) (s' : responder.Server M Z R B O S X)
    (reply' : responder.write.Reply) :
    responder.resolve.Server.push MI s reply part record = ok (r, s', reply') ↔
      Run MI s reply part record r s' reply' :=
  ⟨to_run, of_run⟩

end

end DnsEffect.Responder.Resolve
