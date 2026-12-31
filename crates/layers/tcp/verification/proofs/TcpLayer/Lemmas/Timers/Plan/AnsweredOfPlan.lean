import TcpLayer.Lemmas.Late.AnsweredKept
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Timers.Plan.Rewound
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Wake

/-! # A row whose plan sends nothing has every expiry answered

An expiry that no segment answered yet leaves the row back at SND.UNA (`ResendKept.back`), and such a row has a segment to
send (`rewound_sends`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {clk : U64} {ro ao : Bool} {i : Usize}
  {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem answered_of_plan
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (h : SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clk ro ao i row) (active : ActiveAt deviceMtu laws cs l i row inc)
    (records : HasFourTuple row.state → ∃ last,
      TcpLayerTopRowRecovery.RowRecovery row last ∧ TcpLayerTopRowReads.RowReads deviceMtu row last)
    {out : output.Planned} (run : TcpLayerTopTimersWake.planOf mem row = ok out) (quiet : ¬ Sends out) :
    RetransmittedOnExpiry inc.agreed (entries inc.log) := by
  have kept := h.resend_kept inc active
  obtain ⟨live, last, matched⟩ := active
  by_cases listen : row.state = .Listen
  · exact TcpLayerLetGo.answered_of_idle (by rw [(matched.listen_sync listen).2.2.1]; rfl)
  refine kept.back.resolve_right fun back => quiet ?_
  have four : HasFourTuple row.state := by cases state : row.state <;> trivial
  have waits : row.state ≠ .TimeWait := fun closing => back.out.ne (congrArg UScalar.val (matched.tw_una_max closing))
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
  obtain ⟨_, recovery, held⟩ := records four
  have wf := h.slot_wf.connected four
  exact rewound_sends matched trace.events_ok four waits (h.syn_una_iss_sync four).1 wf.iss_le_una wf.fin_sent
    (h.send_max_le_buf four) held.cwnd_floor held.mss_pos (fun is => ((recovery.fast_gate four).2.2.2 is).1)
    recovery.lost_owed back run

end TcpLayerTopTimersPlan
