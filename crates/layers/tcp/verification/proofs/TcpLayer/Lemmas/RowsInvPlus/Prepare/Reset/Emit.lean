import RfcFormTcpCalls.HostSackedSkip
import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Lemmas.Queue.WithCookieSentAt
import TcpLayer.Lemmas.Queue.WriteOwed
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.ReplyTaken
import TcpLayer.Lemmas.RowsInvPlus.WithUnread
import TcpLayer.Lemmas.Queue.OwedAfter
import TcpLayer.Lemmas.SegmentKept
import TcpLayer.Inv.OrphansShut

/-! # The chosen owed reply is written -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerStepClock (effNow stepped stepped_eq step_clock_eq)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

/-- Writing a cookie `<SYN,ACK>` changes `cookie_sent_at`, and any reply `reply_last`. No part of
the invariant reads them. -/
private theorem written {reply : Owed} {left : Tcp M Bf Rn Rw Ow}
    (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu
      { left with prepared := .Nothing } l h) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu
      { owedWritten reply left with reply_last := true, prepared := .Nothing } l h := by
  refine TcpTopInvPlus.with_unread (s := { owedWritten reply left with prepared := .Nothing }) ?_ _ _ true _ _
  unfold owedWritten
  split
  · exact TcpLayerTopRowsInvPlusHost.tcpTopInvPlus_of_same_rows_same_hostLog kept
      (kept.toRel.with_cookie_sent_at (some left.clock)) rfl (fun _ _ => Iff.rfl) rfl le_rfl
      (fun _ _ => id) id (kept := fun _ => id)
  · exact kept

/-- `emit` writes the chosen reply. -/
theorem emit_reset_plus (now : U64) {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {out : Slice U8} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (selected : s.prepared = .Reset) {reply : Owed}
    (chosen : ChosenReply (owedLaw laws) s reply)
    (request : send_of_owed reply (TcpEffect.wireLen reply) = ok rq)
    (room : out.length = (TcpEffect.wireLen reply).val) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s' out' es, (tcpTakes mem).LayerInst.emit s now out = ok (s', out') ∧
      out'.length = (TcpEffect.wireLen reply).val ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es)
        (h ++ [.down (.unit rq out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      SegmentKept mem s config key cookieKey deviceMtu l es ∧ OwedAfter laws s s' l es := by
  intro r
  obtain ⟨ost, owes, -⟩ := H.host_queue.owed_match
  obtain ⟨entry, matched, at_, first⟩ := chosen.entry H.host_queue owes
  obtain ⟨owed, start, len, take, taken⟩ := take_chosen now H.clock_inv.owed_ring chosen
  obtain ⟨out', seg, write, size, octets, -, source, destination, seq, ack, flags, window, urgent,
    options, text⟩ := write_reset_of_take_owed out take room
  obtain ⟨kept, atTime, onTime, left⟩ := reply_taken now H taken chosen.below owes first
    (ev := replySent (effNow s now).val entry) (h' := h ++ [.down (.unit rq out'.val)]) rfl
    (by cases entry <;> rfl) (by cases entry <;> rfl) (by cases entry <;> exact fun _ => rfl)
    (by cases entry <;> exact nofun) (by cases entry <;> rfl) (by cases entry <;> rfl)
    (TcpLayerTopTimersReset.kept_append_down_unit (d := replyDown entry) H.kept
      (by cases entry <;> rfl) (by cases entry <;> rfl) (by cases entry <;> rfl)
      (by cases entry <;> rfl) (by cases entry <;> rfl)
      (matched.unit_reads request size
        (octets.trans (matched.octets_eq source destination seq ack flags window urgent options text))))
  refine ⟨_, out', _, ?_, size, written (reply := reply)
    (left := { s with owed := owed, owed_start := start, owed_len := len, clock := effNow s now })
    kept, atTime, onTime, ⟨fun skips => skips.append H (by cases entry <;> rfl), fun _ => .one (by cases entry <;> trivial),
    fun _ _ => .one (chosen.passes H.host_queue owes at_)⟩, .taken owes left rfl (by unfold owedWritten; split <;> exact taken)⟩
  refine (TcpEffect.Tcp.layer_emit_not_row out (by simp [selected])).trans ?_
  have prepared : (stepped s now).prepared = .Reset := by rw [stepped_eq]; exact selected
  rw [TcpEffect.Tcp.write_chosen_eq, step_clock_eq, bind_ok]
  simp only [uncurry_apply_pair, prepared, write, bind_ok]

end TcpLayerTopRowsInvPlusPrepare
