import DnsEngine.Lemmas.Responder.Finish.Opt
import DnsEngine.Lemmas.Responder.Lookup.Full.Push
import DnsEngine.Lemmas.Responder.Writes.Finish
import DnsWork.Reply.Octets
import DnsWork.Top.InTime
import DnsWork.Write.Truncated
import FictionetEngineDnsCounted.responder_write_Server_finish
import FictionetEngineDnsCounted.responder_write_Server_stage_opt

/-! # The work to send a reply that the server holds

The OPT record is staged, the reply is measured at most twice, and then it is sent. The rows pay for measuring, and the octets that go out for the
rest, or the octets that would go out if the buffer had room for them. -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderError (limit_range)
open DnsResponderFinish DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {Q : responder.read.Query}
  {rp : responder.write.Reply}

theorem stage_opt_work (s : responder.Server M Z R B O S X) (Q : responder.read.Query) (rp : responder.write.Reply) :
    Bounded (Counted.responder.write.Server.stage_opt MI s Q rp) 50 := by
  have code := EDE_BLOCKED_len
  refine Gives.bounded ?_
  unfold Counted.responder.write.Server.stage_opt
  gives_walk <;> grind [Std.lift, Counted.responder.read.Opt.dnssec_ok.cost]

theorem placed_frame (law : DnsResponderArena.MemoryLawful MI) {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (placed : OptPlaced MI s Q rp s1 rp1) : DnsResponderBare.Frame MI s s1 := by
  cases placed with
  | none => exact .refl MI s
  | placed _ _ stage put =>
    exact (DnsResponderWrites.stage_opt_frame law stage).trans (DnsResponderLookupFrame.put_keeps MI law _ _ _ 0 put).frame

/-- The octets of the reply that goes out. -/
theorem octets_sent {sent : Dns.Message} {out out' : Slice U8} {outcome : responder.Outcome} (said : WholeOrNoRoom sent out out' outcome) :
    DnsLoaded.replyOctets outcome = (Dns.Encode.message sent).length := by
  cases said with
  | whole wrote => exact wrote.1
  | noRoom isLength => exact isLength

theorem finish_work (law : DnsResponderArena.MemoryLawful MI) {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {qs : List Dns.Question} {an ns glue extra : List Dns.RR} {most : Nat} (ready : OptStaged MI s Q rp qs an ns (glue ++ extra) s1 rp1)
    (isGlue : glue.length = rp1.glue.val) (isExtra : extra.length = rp1.extra.val) (seats : DnsResponderFull.Seats MI s most)
    {on : responder.Transport} {room : Usize} (isRoom : responder.write.Server.room MI s Q rp on .AsNeeded = ok (room, rp)) (small : room.val ≤ 65535)
    {full part mini sent : Dns.Message}
    (isFull : full = DnsResponderTrunc.reply (replyHeader Q rp1 false) qs an ns (optFor s.config.udp_payload Q rp) (glue ++ extra))
    (isPart : part = DnsResponderTrunc.reply (replyHeader Q rp1 false) qs an ns (optFor s.config.udp_payload Q rp) glue)
    (isMini : mini = DnsResponderTrunc.reply (replyHeader Q rp1 true) qs [] [] (optFor s.config.udp_payload Q rp) [])
    (chosen : Chosen room.val full part mini sent) (allowed : Dns.Wire.MessageFits sent ∧ Dns.SenderRules sent) (out : Slice U8) :
    Bounded (Counted.responder.write.Server.finish MI s Q rp on .AsNeeded out) (20 * (most + 1) + 118 * (Dns.Encode.message sent).length + 400) := by
  obtain ⟨size⟩ := tail_sizes MI s1 rp1 (replyHeader Q rp1 false) qs an ns _ glue extra ready.staged isGlue isExtra
  have rows : size.total_recs.val ≤ most + 1 := by
    obtain ⟨_, view, isLength⟩ := seats
    obtain ⟨_, _, _, frame⟩ := placed_frame law ready.placed
    obtain ⟨_, view, same⟩ := frame.sections _ view
    obtain ⟨_, _, held⟩ := ready.staged
    have inRows := held.sections_fit
    have view' := held.sections_ref
    rw [frame.eq] at view'
    rw [view, ok.injEq] at view'
    subst view'
    rw [size.total_val]
    omega
  have fewer : size.req_recs.val ≤ size.total_recs.val := by rw [size.req_val, size.total_val]; omega
  have fullSize := size.full_len_eq
  have partSize := size.part_len_eq
  rw [← sat_val, ← isFull] at fullSize
  rw [← sat_val, ← isPart] at partSize
  have last : room.val < Usize.max := by scalar_tac
  -- what the steps before the last one answer
  have room' := (Counted.responder.write.Server.room.bounded MI s Q rp on .AsNeeded).gives.known
    (Counted.responder.write.Server.room.erase MI s Q rp on .AsNeeded) isRoom
  have head := (Counted.responder.write.Server.head_size.bounded MI s1 rp1).gives.known
    (Counted.responder.write.Server.head_size.erase MI s1 rp1) size.head_ok
  have records := (Counted.responder.write.Reply.records.bounded rp1).gives.known
    (Counted.responder.write.Reply.records.erase rp1) size.recs_ok
  have whole := (section_size_work s1 rp1 size.total_recs).gives.known
    (Counted.responder.write.Server.section_size.erase MI s1 rp1 0#usize size.total_recs) size.full_sec_ok
  have required := (section_size_work s1 rp1 size.req_recs).gives.known
    (Counted.responder.write.Server.section_size.erase MI s1 rp1 0#usize size.req_recs) size.part_sec_ok
  have few : Counted.responder.write.Server.room.cost + Counted.responder.write.Server.put.cost + Counted.responder.write.Server.head_size.cost +
      Counted.responder.write.Reply.records.cost ≤ 100 := by decide
  refine Gives.bounded ?_
  unfold Counted.responder.write.Server.finish
  refine .after .tick fun _ _ _ => .bind room' ?_
  rintro _ _ ⟨rfl, _⟩
  cases ready.placed
  case' none noOpt =>
    dsimp only
    refine .ite (fun is => by simp [noOpt] at is) fun _ => ?_
  case' placed withOpt optAt put stage =>
    have stage' := (stage_opt_work s Q rp).gives.known (Counted.responder.write.Server.stage_opt.erase MI s Q rp) stage
    have put' := (Counted.responder.write.Server.put.bounded MI _ _ _).gives.known (Counted.responder.write.Server.put.erase MI _ _ _) put
    dsimp only
    refine .ite (fun _ => .run ((Library.add_iff _ _ _).mpr optAt) (.bind stage' ?_)) fun is => absurd withOpt is
    rintro _ _ ⟨rfl, _⟩
    refine .bind put' ?_
    rintro _ _ ⟨rfl, _⟩
    dsimp only
    refine .ite (fun _ => ?_) nofun
  all_goals
    refine .bind head ?_
    rintro _ _ ⟨rfl, _⟩
    refine .bind records ?_
    rintro _ _ ⟨rfl, _⟩
    refine .bind whole ?_
    rintro _ _ ⟨rfl, _⟩
    refine .run rfl (.ite (fun fits => ?_) fun over => .run size.req_sub_ok (.bind required ?_))
    · have fits := (UScalar.le_equiv _ _).mp fits
      obtain rfl := chosen.eq_whole (by omega)
      subst isFull
      obtain ⟨_, _, held⟩ := staged_holds ready.staged (List.prefix_refl _) (by rw [size.total_val, List.length_append]; omega) allowed
      refine (emit_work held _ out).gives.mono fun _ _ _ => ?_
      omega
    rintro _ _ ⟨rfl, _⟩
    have over := mt (UScalar.le_equiv _ _).mpr over
    refine .run rfl (.ite (fun fits => ?_) fun partOver => ?_)
    · have fits := (UScalar.le_equiv _ _).mp fits
      obtain rfl : sent = part := by cases chosen <;> first | rfl | omega
      subst isPart
      obtain ⟨_, _, held⟩ := staged_holds ready.staged (List.prefix_append _ _) (by rw [size.req_val]; omega) allowed
      refine (emit_work held _ out).gives.mono fun _ _ _ => ?_
      omega
    · have partOver := mt (UScalar.le_equiv _ _).mpr partOver
      obtain rfl : sent = mini := by cases chosen <;> first | rfl | omega
      refine (emit_truncated_work law.sections ready.staged isMini allowed out).gives.mono fun _ _ _ => ?_
      omega

theorem finish_gives (law : DnsResponderArena.MemoryLawful MI) {qs : List Dns.Question} {an ns glue extra : List Dns.RR} {most : Nat}
    (is : Sendable MI s Q rp qs an ns glue extra) (seats : DnsResponderFull.Seats MI s most) (on : responder.Transport) {out : Slice U8}
    (short : out.length + 65600 ≤ Usize.max) :
    Gives (Counted.responder.write.Server.finish MI s Q rp on .AsNeeded out) fun answer c =>
      c ≤ 20 * (most + 1) + 118 * DnsLoaded.replyOctets answer.1 + 400 := by
  obtain ⟨room, sent, limit, -, chosen, -, sends⟩ := is.as_needed law on
  obtain ⟨_, _, _, run, said, -⟩ := sends short
  have small : room.val ≤ 65535 := by
    obtain ⟨_, same, -, small⟩ := limit_range on Q s.config.udp_reply_bytes
    rw [limit, ok.injEq] at same
    exact same ▸ small
  have isRoom := (room_effect MI s Q rp on .AsNeeded room rp).mpr (.asNeeded limit)
  obtain ⟨s1, staged, ready⟩ := is.staged rp.blocked
  refine (Gives.known (good := fun _ c => c ≤ 20 * (most + 1) + 118 * (Dns.Encode.message sent).length + 400) ?_
    (fun _ => Counted.responder.write.Server.finish.erase ..) run).mono ?_
  swap
  · rintro _ _ ⟨rfl, few⟩
    rwa [octets_sent said]
  exact (finish_work law ready is.glue_len is.extra_len seats isRoom small rfl rfl rfl chosen (is.chosen chosen) out).gives

end DnsWork
