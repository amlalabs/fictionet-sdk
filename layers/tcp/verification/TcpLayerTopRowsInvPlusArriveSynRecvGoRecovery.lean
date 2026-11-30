import TcpLayerTopRowsInvPlusArriveSynRecvGoRows

/-! # The loss-recovery record of the processed SYN-RECEIVED row (route 1)

`goRowRecovery`: `TcpLayerTopRowsInvPlusArriveSynRecvGoRows.GoRowRecovery`.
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

namespace TcpLayerTopRowsInvPlusArriveSynRecvGoRecovery

/-- **The loss-recovery record of the processed SYN-RECEIVED row.** -/
theorem goRowRecovery : GoRowRecovery := by
  unfold GoRowRecovery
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
  sorry

end TcpLayerTopRowsInvPlusArriveSynRecvGoRecovery
