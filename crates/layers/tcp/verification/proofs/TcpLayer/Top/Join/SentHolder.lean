import TcpLayer.Effect.Output.SentShut
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Holder
import TcpLayer.Top.Join.RowsKept

/-! # A row that sent a segment is held as it was -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopJoin

theorem HeldFront.of_sent {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row next : conn.Conn B E} {built : output.Built} {now : U64}
    (sent : output.Conn.sent iR iM eR eM row built now = ok next) : HeldFront row next := by
  obtain ⟨same, step, forward⟩ := TcpLayerSentFrame.sent_keeps_holder sent
  have numbered : TcpEffect.numbering next = TcpEffect.numbering row := congrArg (·.2.2.2.2) same
  simp only [Prod.mk.injEq] at same
  obtain ⟨generation, orphaned, sends, receives, -⟩ := same
  refine ⟨⟨generation, orphaned, TcpEffect.sent_shut step sent, fun closed => ?_, fun _ empty => receives ▸ empty,
    fun empty listening => ?_, fun past => .inr ⟨?_, forward⟩, ?_⟩, by rw [receives]⟩
  · rcases step with same | ⟨was, _⟩ | ⟨was, _⟩ | ⟨was, _⟩
    · exact same.trans closed
    all_goals exact nomatch was.symm.trans closed
  · rcases step with same | ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩
    · rw [sends]; exact empty (same.symm.trans listening)
    all_goals exact nomatch is.symm.trans listening
  · rcases step with same | ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩
    · exact same ▸ past
    all_goals rw [is]; exact ⟨nofun, nofun, nofun, nofun⟩
  · rcases step with same | ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩
    · exact .of_same same numbered
    all_goals exact .of_quiet (congrArg (·.1) numbered) (by simp [is]) fun _ => numbered

end TcpLayerTopJoin
