import DnsEngine.Lemmas.Responder.Finish.Emit
import DnsWork.Write.Emit
import FictionetEngineDnsCounted.responder_write_Server_emit_truncated

/-! # The work to measure a reply and to send it without its records -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderFinish DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {Q : responder.read.Query}
  {rp : responder.write.Reply}

theorem section_size_loop_work (s : responder.Server M Z R B O S X) («to» : Usize) {left : Nat} :
    ∀ (size n : Usize), «to».val - n.val = left → Bounded (Counted.responder.write.Server.section_size_loop MI s «to» size n) (10 * left) := by
  induction left with
  | zero => intro size n _; rw [Counted.responder.write.Server.section_size_loop]; bound_done
  | succ left ih => intro size n _; rw [Counted.responder.write.Server.section_size_loop]; bound_done

theorem section_size_work (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) («to» : Usize) :
    Bounded (Counted.responder.write.Server.section_size MI s rp 0#usize «to») (10 * «to».val + 1) := by
  have loop := section_size_loop_work (MI := MI) s «to» 0#usize 0#usize rfl
  unfold Counted.responder.write.Server.section_size
  bound_done

theorem emit_truncated_work {qs : List Dns.Question} {an ns ar : List Dns.RR} {oo : Option Dns.Opt} {mini : Dns.Message}
    (sections : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_SectionsSliceRecordInst MI.coreconvertAsMutSelf_SectionsSliceRecordInst)
    (staged : Staged MI s rp qs an ns oo ar) (isMini : mini = DnsResponderTrunc.reply (replyHeader Q rp true) qs [] [] oo [])
    (allowed : Dns.Wire.MessageFits mini ∧ Dns.SenderRules mini) (out : Slice U8) :
    Bounded (Counted.responder.write.Server.emit_truncated MI s Q rp out) (118 * (Dns.Encode.message mini).length + 200) := by
  subst isMini
  have row n := Gives.both (Counted.responder.write.Server.row.bounded MI s n) (.plain (Counted.responder.write.Server.row.erase MI s n))
  have put n record := Gives.both (Counted.responder.write.Server.put.bounded MI s n record)
      (.plain (Counted.responder.write.Server.put.erase MI s n record))
  have records := Gives.both (Counted.responder.write.Reply.records.bounded (bare rp))
      (.plain (Counted.responder.write.Reply.records.erase (bare rp)))
  refine Gives.bounded ?_
  unfold Counted.responder.write.Server.emit_truncated
  refine .after .tick fun _ _ _ => .lift fun optAt sum => .bind (row _) fun _ _ row => .bind (put _ _) ?_
  rintro ⟨_ | _, s1⟩ _ ⟨_, put⟩
  · refine .pure ?_
    grind [Counted.responder.write.Server.row.cost, Counted.responder.write.Server.put.cost]
  have staged := minimal_staged sections staged ((Library.add_iff _ _ _).mp sum) row.2 put
  obtain ⟨size⟩ := tail_sizes MI s1 (bare rp) (replyHeader Q rp true) qs [] [] oo [] [] staged rfl rfl
  dsimp only
  refine .ite (fun _ => .bind records ?_) nofun
  rintro count _ ⟨_, records⟩
  rw [size.recs_ok, ok.injEq] at records
  subst records
  obtain ⟨_, _, held⟩ := staged_holds (Q := Q) (tc := true) staged (List.prefix_refl _) (by rw [size.total_val]; rfl) allowed
  have emit size := emit_work held size out
  rw [show replyHeader Q (bare rp) true = replyHeader Q rp true from rfl] at emit
  refine .after (by bound_leaf) fun _ _ _ => .after (section_size_work s1 _ _) fun _ _ _ => .lift fun _ _ => ?_
  refine .of fun _ _ run => ?_
  have emit := (emit _).run_le run
  have few : size.total_recs.val ≤ 1 := by grind [size.total_val, bare]
  grind [Counted.responder.write.Server.row.cost, Counted.responder.write.Server.put.cost, Counted.responder.write.Server.head_size.cost,
      Counted.responder.write.Reply.records.cost]

end DnsWork
