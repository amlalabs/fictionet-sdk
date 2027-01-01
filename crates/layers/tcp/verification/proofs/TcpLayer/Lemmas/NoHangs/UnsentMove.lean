import TcpLayer.Lemmas.NoHangs.Unsent.RowMove
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareChosen
import TcpLayer.Lemmas.NoHangs.DeferredMove
import TcpLayer.Effect.Tcp.LayerUnsentNotRow

/-! # A refused segment lowers `nhSilent` from the prepared state

`refused_move_silent_lt`: from the state `prepare` left, a refusal lowers
`nhSilent now`. A segment put off (`PutsOff`) does it as `deferred`. A reset taken off the owed ring lowers `2 * owed_len` by 2
and may raise the head's bit by 1. A row's segment is recorded as sent and
lost (`sent`, `refused_after_sent`): text or a SYN or FIN moves SND.NXT on
(SND.MAX ends within the send buffer's text and the FIN, below SND.UNA +
`rowFlight`), lowering the cursor; under a retransmission timeout
`refused_after_sent` moves SND.NXT to SND.MAX; a resend moves the resend
cursor on; a path repair moves `retry_at` on (`repairPart`); a segment with
no sequence space clears the ACK or keep-alive it carried
(`unsent_reset_silent_lt`, `refused_row_silent_lt`). Native check:
`no_hangs.rs` (`check_from_prepared`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem refused_move_silent_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {f : fictionet_interface_datagrams.SendRefusal}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (hmove : TcpEffect.Tcp.refusedChosen mem s₁ now f = ok s') :
    nhSilent mem now s' < nhSilent mem now s₁ ∨
      ∃ limit at_, f = .TooLarge limit ∧ s₁.prepared = .Row at_ ∧
        SizeLowered mem s₁ now limit at_ s' := by
  have _ := early
  by_cases waits : TcpEffect.PutsOff s₁ f
  · exact Or.inl (deferred_move_silent_lt_of_below now rel hprep nextRel
      ((TcpEffect.Tcp.refused_puts_off waits).symm.trans hmove) fun reset => by
        obtain ⟨⟨_, row⟩, _⟩ := waits
        rw [reset] at row; cases row)
  obtain ⟨len, hcl⟩ := prepare_choose_len hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  obtain ⟨_, _, chosen, _⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s₁ now
    (some len) count hcnt rel.clock_inv.clock_lt_far hcl
  rcases chosen len rfl with hreset | ⟨ridx, _, hp, _⟩
  · exact Or.inl (unsent_reset_silent_lt now hreset
      ((TcpEffect.Tcp.refused_not_row mem s₁ now f
        (fun r hr => by rw [hreset] at hr; cases hr)).symm.trans hmove))
  · rcases refused_row_silent_lt now rel hprep nextRel hp waits hmove with lt | ⟨limit, large, lowered⟩
    · exact Or.inl lt
    · exact Or.inr ⟨limit, ridx, large, hp, lowered⟩

#print axioms refused_move_silent_lt

end TcpLayerNoHangs
