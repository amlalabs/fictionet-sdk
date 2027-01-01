import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

section main

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopCloseCall: call_close on a synchronized row -/

/-! ## Main theorem: `call_close` (Phase 3, Field 2) -/

/-- `SlotWf` across CLOSE queuing our FIN on a synchronized row: every clause carries over from
`r`, the FIN's octet stays counted (`Fin::None` to `Fin::Queued`), and the times move up to `X`.
(Split out of `call_close_sync` to keep it within the default heartbeats.) -/
theorem slotWf_close_queued {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {i : Usize}
    {r r1 : conn.Conn Bf Rn} {X : U64} {tm1 : conn.Timers} {ka1 ut1 : U64} {inc1 : Inc Msg}
    (hwfI : SlotWf laws config deviceMtu cs l i r) (hft_r : HasFourTuple r.state)
    (hr1_eq' : r1 = { r with
          now := X,
          owes := true,
          changed := true,
          incarnation := { r.incarnation with
            cold_mask := TcpLayerTopCloseSpec.closeIwMask r,
            state := TcpLayerTopCloseSpec.finQueuedState r.state,
            send := { r.send with fin := conn.Fin.Queued },
            timers := tm1,
            keep_alive_at := ka1,
            user_timeout_at := ut1 } })
    (hfin_none : r.send.fin = conn.Fin.None)
    (hst1_ne_cl : r1.state ≠ .Closed)
    (hst1_cases : r1.state = .SynReceived ∨ r1.state = .FinWait1 ∨ r1.state = .CloseWait)
    (hXge : r.now.val ≤ X.val) (hgen1 : r1.generation = r.generation)
    (hlast1 : (cs' (slotRecordId i r1)).getLast? = some inc1)
    (hrmi_r1 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId i r1) r1 inc1) :
    SlotWf laws config deviceMtu cs' l' i r1 := by
  have hst1_is : r1.state = TcpLayerTopCloseSpec.finQueuedState r.state := by rw [hr1_eq']
  have a1 := hwfI.recv_ring
  have a2 := hwfI.send_ring
  have a3 := hwfI.recv_storage
  have a4 := hwfI.send_storage
  have live : ¬ LetGo r := LetGo.not_of_live
    (fun is => by rw [is] at hst1_is; rcases hst1_cases with h | h | h <;> cases hst1_is.symm.trans h)
    (fun is => by rw [is] at hft_r; exact hft_r)
  have a5 : Stored laws config r1 := hwfI.stored.kept (by rw [hr1_eq']; rfl) fun gone => absurd gone live
  have a7 := hwfI.sack_board
  have a8 := hwfI.early_runs
  have a9 := hwfI.ack_delay_le
  have a10 := hwfI.challenge_le
  have a11 := hwfI.keep_alive_ms_ok
  have a12 := hwfI.user_timeout_ms_ok
  have a12i := hwfI.keep_alive_intvl_ms_ok
  have a12p := hwfI.keep_alive_probes_ok
  have a13 := hwfI.idle_off_iff
  have a16 := hwfI.connected
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b14b, b15, b16, b17, b18,
    b19, b20, b20b, b21, b22, b23, b24, _, b26, b27, _, _, _, hgen_pos⟩ := a16 hft_r
  refine ⟨by rw [hr1_eq']; exact a1, by rw [hr1_eq']; exact a2, by rw [hr1_eq']; exact a3,
    by rw [hr1_eq']; exact a4, a5,
    by rw [hr1_eq']; exact a7, by rw [hr1_eq']; exact a8, by rw [hr1_eq']; exact a9,
    by rw [hr1_eq']; exact a10, by rw [hr1_eq']; exact a11, by rw [hr1_eq']; exact a12,
    by rw [hr1_eq']; exact a12i, by rw [hr1_eq']; exact a12p,
    by rw [hr1_eq']; exact a13,
    fun hcl => absurd hcl hst1_ne_cl,
    (fun hlis => by rcases hst1_cases with h0 | h0 | h0 <;> (rw [h0] at hlis; cases hlis)),
    fun _ => ⟨by rw [hr1_eq']; exact b1, by rw [hr1_eq']; exact b2, by rw [hr1_eq']; exact b3,
      by rw [hr1_eq']; exact b4, by rw [hr1_eq']; exact b5,
      ⟨by rw [hr1_eq']; exact room_span_fin_queued hfin_none b6.1,
        by rw [sendEnd_fin_queued hfin_none (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']), isnRoom_congr (by rw [hr1_eq'])]; exact b6.2⟩,
      by rw [hr1_eq']; exact b7, by rw [hr1_eq']; exact b8, by rw [hr1_eq']; exact b9,
      by rw [hr1_eq']; exact b10, by rw [hr1_eq']; exact b11, by rw [hr1_eq']; exact b12,
      by rw [hr1_eq']; exact b13, by rw [hr1_eq']; exact b14, by rw [hr1_eq']; exact b14b,
      by rw [hr1_eq']; exact b15, by rw [hr1_eq']; exact b16, by rw [hr1_eq']; exact b17,
      by rw [hr1_eq']; exact b18, by rw [hr1_eq']; exact b19,
      by rw [hr1_eq']; exact Nat.le_trans b20 hXge,
      by rw [hr1_eq']; exact Nat.le_trans b20b hXge,
      by rw [hr1_eq']; exact Nat.le_trans b21 hXge,
      by rw [hr1_eq']; exact Nat.le_trans b22 hXge,
      by rw [hr1_eq']; exact b23, by rw [hr1_eq']; exact b24,
      (fun at' h0 => by rw [hr1_eq'] at h0; cases h0),
      by rw [hr1_eq']; exact b26,
      by rw [hr1_eq']; exact b27.imp id (fun h0 => Nat.le_trans h0 hXge),
      inc1, hlast1,
      hrmi_r1, by rw [hgen1]; exact hgen_pos⟩, by rw [hr1_eq']; exact hwfI.flight,
    by rw [hr1_eq']; exact hwfI.initial_none,
    .of_four (by rcases hst1_cases with h | h | h <;> rw [h] <;> trivial),
    by rw [hr1_eq']; exact hwfI.deferred_first⟩

end main
end TcpLayerTopCloseCall
