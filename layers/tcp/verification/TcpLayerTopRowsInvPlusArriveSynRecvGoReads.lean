import TcpLayerTopRowsInvPlusArriveSynRecvGoRows

/-! # The row reads of the processed SYN-RECEIVED row (route 1)

`goRowReads`: `TcpLayerTopRowsInvPlusArriveSynRecvGoRows.GoRowReads`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralGo
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArriveSynRecvGoRows

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecvGoReads

/-- **The row reads of the processed SYN-RECEIVED row.** -/
theorem goRowReads : GoRowReads := by
  unfold GoRowReads
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc hret hce_eq hbelow hnet_pair htake
    wr hrw hnot env hnc hopen hce'1 hceOn hgen hverd hflags hact hstep hreply hseg
    ceHon q samp rest inc' urg hout
  have hag : inc'.agreed = inc.agreed := hout.agreed (peerSyn_of_synReceived env.phase)
  obtain ⟨hsyn, timedSlot, hlo, hwnd, hruns, hroomR, hnotB, hgv, hrfin, hnoKept, hbytes,
    ⟨c2a, hgoA⟩, hu1, hmx⟩ :=
    TcpLayerTopRowsInvPlusArriveSynRecvRowRecords.synRecvGo_ctx F hRel hR hRowsPlus hslot hsr
      hcs_nm hm env hgen hverd hflags hact hstep hseg
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have oldRec := hRowsPlus.recovery hslot hlastR
  have oldReads := hRowsPlus.reads hslot hlastR
  have k := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep
    (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo
    hwnd hruns hroomR hnotB hseg hflags.1 hsyn hflags.2 (fun _ => env.fin) hgv hrfin hnoKept
    hbytes hgoA hgen
  obtain ⟨es, hlog, hes⟩ := hout.burst
  have hui : row.send.una.val = row.send.iss.val := congrArg UScalar.val env.una_iss
  have hiss' : c'.send.iss = row.send.iss := k.iss
  have hmax' : c'.send.max = row.send.max := k.max
  have hidle : c'.send.max.val ≤ c'.send.una.val := by
    rw [hmax']; omega
  have hpast : c'.send.una ≠ c'.send.iss := by
    intro e
    have := congrArg UScalar.val e
    rw [hiss'] at this
    omega
  have hfinNS : ∀ at' : U64, c'.send.fin ≠ conn.Fin.Sent at' := by
    intro at' e
    rw [k.fin] at e
    rcases env.fin with h | h <;> rw [h] at e <;> cases e
  have hstates : c'.state ∈ [.Established, .FinWait1, .CloseWait, .Closing] := by
    rcases k.live_state with e | e | e | e | e <;> rw [e] <;> simp
    obtain ⟨at', h⟩ := k.fw2_sent e
    exact absurd h (by rcases env.fin with h' | h' <;> rw [h'] <;> intro c <;> cases c)
  refine TcpLayerTopRowReads.RowReads.of_states _ hstates ?_
  states_rest
  case ka_off_probes => sorry
  case ecn_off_quiet => sorry
  case challenge_sync => sorry
  case probe_sync => sorry
  case rto_armed => exact TcpLayerTopRowReads.rtoArmed_of_idle hidle
  case fin_past_iss => exact TcpLayerTopRowReads.finPastIss_of_not_sent hfinNS
  case fast_una_le => sorry
  case cwnd_le_largest => sorry
  case mss_pos => sorry
  case fast_recover_lt_ru => sorry
  case ecn_may_mark => sorry
  case shift_off => sorry
  case fin_ack_owed => sorry
  case syn_unseen => sorry
  case synack_head => sorry
  case closing_no_text => sorry
  case synack_ack => exact TcpLayerTopRowReads.synAckAck_of_acked hpast
  case fw1_syn_cong => exact TcpLayerTopRowReads.fw1SynCong_of_past hpast
  case recv_fin_state => sorry
  case iss_guard => exact TcpLayerTopRowReads.issGuard_of_past hpast

end TcpLayerTopRowsInvPlusArriveSynRecvGoReads
