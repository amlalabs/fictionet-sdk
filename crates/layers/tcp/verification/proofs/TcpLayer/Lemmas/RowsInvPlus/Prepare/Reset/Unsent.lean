import RfcFormTcpCalls.HostSackedSkip
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import TcpLayer.Lemmas.Queue.OwedAfter
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.ReplyTaken
import TcpLayer.Lemmas.RowsInvPlus.WithUnread
import TcpLayer.Lemmas.SegmentKept
import TcpLayer.Lemmas.Timers.RowUnsent.LossesDue

/-! # The layer below refused the chosen owed reply -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerStepClock (effNow)
open TcpLayerTopTimersRowUnsentCond (LossesDue LossDue)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

/-- `unsent` gives the chosen reply up. No segment of a connection is lost by it. -/
theorem unsent_reset_plus (now : U64) {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} (why : Nr)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (selected : s.prepared = .Reset) {reply : Owed}
    (chosen : ChosenReply (owedLaw laws) s reply)
    (request : send_of_owed reply (TcpEffect.wireLen reply) = ok rq) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s' es, (tcpTakes mem).LayerInst.unsent s now why = ok s' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es)
        (h ++ [.down (.request rq), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧ LossesDue es ∧
      SegmentKept mem s config key cookieKey deviceMtu l es ∧ OwedAfter laws s s' l es := by
  intro r
  obtain ⟨ost, owes, -⟩ := H.host_queue.owed_match
  obtain ⟨entry, matched, -, first⟩ := chosen.entry H.host_queue owes
  obtain ⟨owed, start, len, take, taken⟩ := take_chosen now H.clock_inv.owed_ring chosen
  obtain ⟨kept, atTime, onTime, left⟩ := reply_taken now H taken chosen.below owes first
    (ev := replyUnsent (effNow s now).val (tcpRefusalOf why) entry)
    (h' := h ++ [.down (.request rq), .unsent why]) (owedStep_replyUnsent _ _ _ _)
    (by cases entry <;> rfl) (by cases entry <;> rfl) (by cases entry <;> exact fun _ => rfl)
    (by cases entry <;> exact nofun) (by cases entry <;> rfl) (by cases entry <;> rfl)
    (fun owes' reports ordered => TcpLayerTopTimersReset.kept_append_down_unsent
      (d := replyDown entry) H.kept (by cases entry <;> rfl) (by cases entry <;> rfl)
      (by cases entry <;> rfl) (by cases entry <;> rfl) (by cases entry <;> rfl)
      (matched.request_reads request) owes' reports ordered
      (allowedReading_append H.kept.allowed.1 (by cases entry <;> rfl)
        (quiet_keeps_none (List.forall_mem_singleton.mpr (by cases entry <;> rfl))))
      fun _ _ => sizeRefusalOk_of_quiet (by cases entry <;> rfl))
  exact ⟨_, _, (TcpEffect.Tcp.layer_unsent_not_row mem s now why (by simp [selected])).trans
      (TcpEffect.Tcp.unsent_chosen_reset selected take),
    kept.with_unread _ _ _ _ _, atTime, onTime, by cases entry <;> simp [LossesDue, LossDue, replyUnsent],
    ⟨fun skips => skips.append H (by cases entry <;> rfl), fun _ => .of_noSyn (by cases entry <;> rfl),
    fun _ _ => .of_noSyn (by cases entry <;> rfl)⟩, .taken owes left rfl taken⟩

end TcpLayerTopRowsInvPlusPrepare
