import DnsEngine.Lemmas.Responder.Finish.Stage
import FictionetEngineDnsCounted.responder_write_Server_emit
import ProtoDnsWork.CheckSections
import ProtoDnsWork.Written

/-! # The work to send a message that the server holds

The encoder checks the message and then writes it. The octets of the message pay for both, also when the buffer is too short for them. -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderFinish DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {Q : responder.read.Query}
  {reply : responder.write.Reply} {tc : Bool} {count : Usize} {st bytes : Slice U8} {rows : Slice fictionet_proto_dns.dns_message.Record}
  {m : Dns.Message}

theorem emit_work (is : HoldsMessage MI s Q reply tc count st rows bytes m) (size : Usize) (out : Slice U8) :
    Bounded (Counted.responder.write.Server.emit MI s Q reply tc count size out) (118 * (Dns.Encode.message m).length + 160) := by
  have flags := Gives.both (Counted.responder.write.Server.flags.bounded MI Q reply tc)
      (.plain (Counted.responder.write.Server.flags.erase MI Q reply tc))
  -- the encoder gets a message that stands for `m`
  have sends {F qs} {stage staged : Slice U8} {rows' answers authorities additionals : Slice fictionet_proto_dns.dns_message.Record} {n : Usize}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage)
      (rowsView : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows')
      (isFlags : responder.write.Server.flags MI Q reply tc = ok F) (questions : Questions reply qs) (sum : reply.answers + reply.authorities = ok n)
      (an : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice _) rows' { «end» := reply.answers } = ok answers)
      (au : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice _) rows' { start := reply.answers, «end» := n } = ok authorities)
      (ad : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice _) rows' { start := n, «end» := count } = ok additionals)
      (octets : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice _) stage { «end» := reply.staged } = ok staged) :
      Gives (fictionet_proto_dns.Counted.dns_message.Message.emitter ⟨Q.id, F, qs, answers, authorities, additionals⟩ staged s.scratch)
          fun answer c =>
        c ≤ 16 * (Dns.Encode.message m).length + 50 ∧ ∀ writer, answer.1 = .Ok writer →
          Bounded (fictionet_proto_dns.Counted.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit writer out)
              (102 * (Dns.Encode.message m).length + 90) := by
    rw [is.stage_ref, ok.injEq] at view
    rw [is.sections_ref, ok.injEq] at rowsView
    subst view rowsView
    rw [Slice.index_SliceIndexRangeToUsizeSliceInst] at an octets
    rw [Slice.index_SliceIndexRangeUsizeSliceInst] at au ad
    have sum := (Library.add_iff _ _ _).mp sum
    have sections : Sections Q F qs rows reply count ⟨Q.id, F, qs, answers, authorities, additionals⟩ :=
      { id := rfl, flags := rfl, questions := rfl, answers := to_val an
        authorities := by rw [range_val au, sum], additionals := by rw [range_val ad, sum] }
    obtain ⟨rfl, means⟩ := is.mean isFlags questions sections (to_val octets)
    have accepted := (DnsEncAccept.accepts_iff _ _ m is.short means).mpr is.allowed
    refine .both (fictionet_proto_dns.Counted.dns_message.Message.emitter.work is.short means accepted s.scratch)
      ((Gives.plain (fictionet_proto_dns.Counted.dns_message.Message.emitter.erase _ _ _)).mono ?_)
    rintro ⟨_, _⟩ _ run writer rfl
    exact fictionet_proto_dns.Counted.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit.written is.short means run out
  refine Gives.bounded ?_
  unfold Counted.responder.write.Server.emit
  gives_walk
  case refine_1.refine_2 | refine_2.refine_2 =>
    refine .bind (sends ‹_› ‹_› (And.right ‹_›) ?_ ‹_› ‹_› ‹_› ‹_› ‹_›) ?_
    · first
      | exact .echoed ‹_› rfl ⟨rfl, rfl, rfl, rfl⟩
      | exact .none_of ‹_› ‹_›
    · rintro ⟨_ | _, _⟩ _ ⟨_, writes⟩
      · refine .after (writes _ rfl) fun _ _ _ => ?_
        gives_walk <;> grind [Counted.responder.write.Server.flags.cost]
      · refine .pure ?_
        grind [Counted.responder.write.Server.flags.cost]
  all_goals omega

end DnsWork
