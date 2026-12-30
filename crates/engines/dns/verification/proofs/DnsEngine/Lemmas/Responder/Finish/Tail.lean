import DnsEngine.Lemmas.Responder.Finish.Emit
import DnsEngine.Lemmas.Responder.Writes.Elsewhere
import DnsEngine.Lemmas.Responder.Writes.Finish

/-! # Which reply `finish` sends, and what it leaves in the buffer

Once OPT is staged, `finish` compares the reply with the octets that the message may have. It chooses the whole reply, the reply without the
other addresses, or the truncated one (`Chosen`), and does not look at the buffer for that. The chosen reply is then written whole, or the
buffer is too short for it and `finish` says how long it is (`WholeOrNoRoom`). `finish_tail` says both of every staged reply. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderWrites DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsResponderFinish

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}

/-- Of the replies `full`, `part` without the other addresses and `mini` without any record, the one that is sent when a message may have
`room` octets (RFC 1035 4.2.1, RFC 2181 9, RFC 6891 7). -/
inductive Chosen (room : Nat) (full part mini : Dns.Message) : Dns.Message → Prop
  | whole (fits : (Dns.Encode.message full).length ≤ room) : Chosen room full part mini full
  | required (over : room < (Dns.Encode.message full).length) (fits : (Dns.Encode.message part).length ≤ room) : Chosen room full part mini part
  | truncated (over : room < (Dns.Encode.message full).length) (partOver : room < (Dns.Encode.message part).length) :
      Chosen room full part mini mini

/-- The chosen reply has no more octets than the message may have, if the truncated one has not. -/
theorem Chosen.length_le {room : Nat} {full part mini sent : Dns.Message} (chosen : Chosen room full part mini sent)
    (few : (Dns.Encode.message mini).length ≤ room) : (Dns.Encode.message sent).length ≤ room := by
  cases chosen <;> assumption

/-- A reply that fits is sent whole. -/
theorem Chosen.eq_whole {room : Nat} {full part mini sent : Dns.Message} (chosen : Chosen room full part mini sent)
    (fits : (Dns.Encode.message full).length ≤ room) : sent = full := by
  cases chosen <;> first | rfl | omega

/-- The octets of `sent` are at the front of `out'`, or `out` is too short for them and the outcome says how many they are. -/
inductive WholeOrNoRoom (sent : Dns.Message) (out out' : Slice U8) : responder.Outcome → Prop
  | whole {length : Usize} (wrote : Wrote length out' sent) : WholeOrNoRoom sent out out' (.Reply length)
  | noRoom {length : Usize} (isLength : length.val = (Dns.Encode.message sent).length) (over : out.length < length.val) :
      WholeOrNoRoom sent out out' (.NoRoom length)

/-- There is a buffer that is as long as `out` and has room for every message. -/
theorem longer_buffer {out : Slice U8} (short : out.length + 65600 ≤ Usize.max) :
    ∃ long : Slice U8, out.length ≤ long.length ∧ 65535 ≤ long.length ∧ long.length + 65600 ≤ Usize.max := by
  by_cases enough : 65535 ≤ out.length
  · exact ⟨out, le_rfl, enough, short⟩
  · have most : 65535 + 65600 ≤ Usize.max := by scalar_tac
    refine ⟨.from (List.replicate 65535 0#u8) (by simp only [List.length_replicate]; omega), ?_⟩
    simp only [Slice.length, Slice.from_val, List.length_replicate] at enough ⊢
    omega

/-- A call that writes `sent` into every buffer that has room for it, does the same in a longer one, and says the length of `sent` when it
finds no room, does one or the other with every buffer. -/
theorem whole_or_noRoom {call : Slice U8 → Result (responder.Outcome × responder.Server M Z R B O S X × Slice U8)} {sent : Dns.Message}
    (writes : ∀ {out}, (Dns.Encode.message sent).length ≤ out.length → out.length + 65600 ≤ Usize.max →
      ∃ n s' out', call out = ok (.Reply n, s', out') ∧ Wrote n out' sent)
    (elsewhere : ∀ {out other outcome s' out'}, (∀ length, outcome ≠ .NoRoom length) → call out = ok (outcome, s', out') →
      Elsewhere (fun out outcome s' out' => call out = ok (outcome, s', out')) out other outcome s' out')
    (keeps : ∀ {out outcome s' out'}, call out = ok (outcome, s', out') → out'.length = out.length)
    (tells : ∀ {out length s' out'}, call out = ok (.NoRoom length, s', out') → length.val = (Dns.Encode.message sent).length)
    (few : (Dns.Encode.message sent).length ≤ 65535) {out : Slice U8} (short : out.length + 65600 ≤ Usize.max) :
    ∃ outcome s' out', call out = ok (outcome, s', out') ∧ WholeOrNoRoom sent out out' outcome := by
  by_cases inOut : (Dns.Encode.message sent).length ≤ out.length
  · obtain ⟨_, _, _, run, wrote⟩ := writes inOut short
    exact ⟨_, _, _, run, .whole wrote⟩
  obtain ⟨long, longer, most, short'⟩ := longer_buffer short
  obtain ⟨n, _, _, inLong, isLength, octets⟩ := writes (few.trans most) short'
  obtain ⟨outcome, s', out', run, -⟩ := elsewhere (other := out) (fun _ is => by cases is) inLong
  refine ⟨_, _, _, run, ?_⟩
  by_cases noRoom : ∃ length, outcome = .NoRoom length
  · obtain ⟨length, rfl⟩ := noRoom
    exact .noRoom (tells run) (by rw [tells run]; omega)
  -- A reply in `out` would be the one in the longer buffer, which is too long for `out`.
  · obtain ⟨_, _, _, again, same⟩ := elsewhere (other := long) (fun length is => noRoom ⟨length, is⟩) run
    obtain ⟨rfl, rfl, sent⟩ := same longer
    rw [inLong, ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at again
    obtain ⟨rfl, -, rfl⟩ := again
    have all := congrArg List.length ((sent n rfl).symm.trans octets)
    have := keeps run
    simp only [wireOf, List.length_take, List.length_map, Slice.length] at all inOut this
    omega

theorem replyHeader_tc (Q : responder.read.Query) (rp : responder.write.Reply) (tc : Bool) :
    replyHeader Q rp tc = { replyHeader Q rp false with tc } := by
  have isId : Q.id.val < 2 ^ 16 := by scalar_tac
  cases tc with
  | true => exact header_tc _ _ _ _ isId
  | false =>
    have clear := (DnsResponderError.header_of _ _ isId (flagsAT_lt Q.flags.val rp.rcode.val rp.aa false)).tc
    rw [fa_tc] at clear
    exact congrArg (fun tc => { replyHeader Q rp false with tc }) clear

/-- With the octets `room` for a message, the reply that is chosen from a staged one goes into any buffer, or the buffer is too short. -/
theorem finish_tail (hlaw : DnsResponderArena.MemoryLawful MI) {Q : responder.read.Query} {rp : responder.write.Reply}
    {qs : List Dns.Question} {an ns glue extra : List Dns.RR} {oo : Option Dns.Opt} {full part mini : Dns.Message}
    (staged : Staged MI s rp qs an ns oo (glue ++ extra)) (isGlue : glue.length = rp.glue.val) (isExtra : extra.length = rp.extra.val)
    (pos : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows → 1 ≤ rows.length)
    (isFull : full = DnsResponderTrunc.reply (replyHeader Q rp false) qs an ns oo (glue ++ extra))
    (isPart : part = DnsResponderTrunc.reply (replyHeader Q rp false) qs an ns oo glue)
    (isMini : mini = DnsResponderTrunc.reply (replyHeader Q rp true) qs [] [] oo []) (few : (Dns.Encode.message mini).length ≤ 512)
    {room : Usize} (small : room.val ≤ 65535)
    (rules : ∀ sent, Chosen room.val full part mini sent → Dns.Wire.MessageFits sent ∧ Dns.SenderRules sent) :
    ∃ sent, Chosen room.val full part mini sent ∧ ∀ {out}, out.length + 65600 ≤ Usize.max →
      ∃ outcome s' out', Sized MI s Q rp room out outcome s' out' ∧ WholeOrNoRoom sent out out' outcome := by
  obtain ⟨size⟩ := tail_sizes MI s rp (replyHeader Q rp false) qs an ns oo glue extra staged isGlue isExtra
  have measured : Measured MI s rp size.head_len size.total_recs size.full_sec := ⟨size.head_ok, size.recs_ok, size.full_sec_ok⟩
  have fullSize := size.full_len_eq
  have partSize := size.part_len_eq
  have drop : size.req_recs.val + rp.extra.val = size.total_recs.val := by rw [size.req_val, size.total_val]
  rw [← sat_val, ← isFull] at fullSize
  rw [← sat_val, ← isPart] at partSize
  have most : room.val < Usize.max := by scalar_tac
  have emits {count total : Usize} {ar : List Dns.RR} {sent : Dns.Message} (front : ar <+: glue ++ extra)
      (isSent : sent = DnsResponderTrunc.reply (replyHeader Q rp false) qs an ns oo ar)
      (isCount : count.val = rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + ar.length)
      (isTotal : total.val = min Usize.max (Dns.Encode.message sent).length) (inRoom : total ≤ room)
      (chosen : Chosen room.val full part mini sent) {out : Slice U8} (short : out.length + 65600 ≤ Usize.max) :
      ∃ outcome s' out', responder.write.Server.emit MI s Q rp false count total out = ok (outcome, s', out') ∧
        WholeOrNoRoom sent out out' outcome := by
    subst isSent
    have inRoom := (UScalar.le_equiv _ _).mp inRoom
    exact whole_or_noRoom
      (fun inOut short => emit_staged MI s Q rp false qs an ns oo _ ar count total staged front isCount (rules _ chosen) _ inOut short)
      emit_elsewhere (fun run => (emit_writes run).length) (fun run => by rw [emit_noRoom run]; omega) (by omega) short
  by_cases whole : core.num.Usize.saturating_add size.head_len size.full_sec ≤ room
  · have chosen : Chosen room.val full part mini full := .whole (by have := (UScalar.le_equiv _ _).mp whole; omega)
    refine ⟨_, chosen, fun short => ?_⟩
    obtain ⟨_, _, _, emit, said⟩ :=
      emits (List.prefix_refl _) isFull (by rw [size.total_val, List.length_append]; omega) fullSize whole chosen short
    exact ⟨_, _, _, .whole measured whole emit, said⟩
  have over : room.val < (Dns.Encode.message full).length := by have := mt (UScalar.le_equiv _ _).mpr whole; omega
  by_cases required : core.num.Usize.saturating_add size.head_len size.part_sec ≤ room
  · have chosen : Chosen room.val full part mini part := .required over (by have := (UScalar.le_equiv _ _).mp required; omega)
    refine ⟨_, chosen, fun short => ?_⟩
    obtain ⟨_, _, _, emit, said⟩ := emits (List.prefix_append _ _) isPart (by rw [size.req_val]; omega) partSize required chosen short
    exact ⟨_, _, _, .required measured whole drop size.part_sec_ok required emit, said⟩
  · have chosen : Chosen room.val full part mini mini := .truncated over (by have := mt (UScalar.le_equiv _ _).mpr required; omega)
    refine ⟨_, chosen, fun short => ?_⟩
    obtain ⟨writes, tells⟩ := emit_trunc hlaw.sections staged isMini pos (rules _ chosen).1 (rules _ chosen).2 few
    obtain ⟨_, _, _, emit, said⟩ := whole_or_noRoom writes emit_truncated_elsewhere (fun run => (emit_truncated_writes hlaw run).length) tells
      (by omega) short
    exact ⟨_, _, _, .truncated measured whole drop size.part_sec_ok required emit, said⟩

end DnsResponderFinish
