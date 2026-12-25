import TcpLayer.Effect.Arrive.AckTimerStep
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
import TcpLayer.Lemmas.Frame.Outer.AckWithKeepsBinding
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.FinAckedIdle
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.TimersNone

/-! # Phase 3 (close): the LAST-ACK row the ACK of our FIN closes (`lastAck_close_row`)

RFC 9293 §3.10.7.4, fifth check, LAST-ACK STATE: "The only thing that can
arrive in this state is an acknowledgment of our FIN. If our FIN is now
acknowledged, delete the TCB, enter the CLOSED state, and return."

In the Rust, a LAST-ACK row's segment that passes the first four checks
runs `arrive_ack_with`; its `after_ack` returns `Step::Go` unless our FIN is
acknowledged, and then sets the Normal close report, runs `close_row` and
returns `Step::Drop`. `arrive_open_general_with` then raises `owes` with
`ack_owed` and returns the step's reply.

`lastAck_close_row`: on a LAST-ACK row `c` (its slot facts `SlotWf`, its
open-row facts `OpenEnv`, no reset owed), an in-range ACK whose run of
`arrive_ack_with` did not answer `Go` acknowledged our FIN (`Fin.Sent at'`
with `at'` below the new SND.UNA), answered `Drop`, and the row
`arrive_open_general_with` leaves meets `LastAckCloseRel` (the closed row
`lastAck_close_step` takes).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseFrame
open TcpLayerTopCloseArriveLastAckBurst TcpLayerTopDataGeneralClassify

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveLastAckRow

private theorem ok_pair_inj {α β : Type} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' ∧ b = b' :=
  Prod.mk.inj (TcpLayerArrive.ok_inj h)

variable {M Bf Rn Rw Ow : Type}

/-- **The closed LAST-ACK row** (RFC 9293 §3.10.7.4). -/
private theorem lastAck_close_row_core {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config)
    {cs0 : Nat → List (Inc Msg)} {l0 : List (CallsEv Msg)} {i : Usize}
    {c c2 : conn.Conn Bf Rn} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {step : arrive.Step} {ack now1 : U64}
    (hwf : SlotWf laws config deviceMtu cs0 l0 i c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c a p rs)
    (hla : c.state = .LastAck)
    (hreset : c.reset = conn.Reset.None)
    (hnow : c.now.val ≤ now1.val)
    (hrun : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hin : TcpEffect.AckInside c ack)
    (hfinish : step ≠ .Go ∨ ∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if c.send.una.val < ack.val then ack.val else c.send.una.val)) :
    step = .Drop ∧
    (∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧ at'.val < c2.send.una.val) ∧
    c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
    LastAckCloseRel laws config deviceMtu i c { c2 with owes := c2.ack_owed || c2.owes } now1 := by
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla))))
  obtain ⟨ack', step', c2', hrun', hlift', -, hinr⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len hstate env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hrun] at hrun'
  obtain ⟨rfl, rfl⟩ := ok_pair_inj hrun'
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have inRangeFacts := hinr hin
  have h1 := inRangeFacts.cold_mask_sound
  have h2 := inRangeFacts.deferred_mask
  have h5 := inRangeFacts.rtt_config_kept
  have h6 := inRangeFacts.send_ring
  have h7 := inRangeFacts.send_storage_length
  have h8 := inRangeFacts.sacked_runs
  have h9 := inRangeFacts.sack_storage_length
  have h11 := inRangeFacts.una_after
  have h15 := inRangeFacts.recv_kept
  have h16 := inRangeFacts.clock_kept
  have h22 := inRangeFacts.idle_kept
  have h26 := inRangeFacts.ack_delay_kept
  have h31 := inRangeFacts.reset_kept
  have h32 := inRangeFacts.keep_alive_ms_kept
  have h33 := inRangeFacts.user_timeout_ms_kept
  have h37 := inRangeFacts.generation_kept
  have h40 := inRangeFacts.challenge_kept
  have h44 := inRangeFacts.settings_kept
  have h46 := inRangeFacts.r2_syn_ms_kept
  have h48 := inRangeFacts.negative_advice_kept
  have h58 := inRangeFacts.fin_transition
  -- `after_ack` did not answer `Go`: our FIN is acknowledged.
  have hfa : ∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
    rcases hfinish with hgo | hfin
    · cases hf : c.send.fin with
      | Sent at' =>
        by_cases hlt : at'.val < (if c.send.una.val < ack.val then ack.val else c.send.una.val)
        · exact ⟨at', rfl, hlt⟩
        · have hfalse := h58.1 (by simp only [hf]; exact decide_eq_false hlt)
          exact absurd hfalse.1 hgo
      | _ => exact absurd (h58.1 (by simp only [hf])).1 hgo
    · exact hfin
  obtain ⟨at', hsent, hat'⟩ := hfa
  obtain ⟨hdrop, hcl, -, howes, hackow, htimers, hfinNone, hkaat, hutat, hkaow, -, hrep,
    hrecvBuf, hearly, htwFar⟩ :=
    (h58.2 (by simp only [hsent]; exact decide_eq_true hat')).2.2.1 hla
  have huna : c2.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
    rw [h11]; split <;> rfl
  have hacked : at'.val < c2.send.una.val := by rw [huna]; exact hat'
  have empty := (TcpLayerTopCloseArriveFinAcked.fin_acked_idle hwf env.cold (.inr hla) hrun hlift hin hsent hacked).1
  refine ⟨hdrop, ⟨at', hsent, hacked⟩, h11, ?_⟩
  have a1 := hwf.recv_ring
  have a2 := hwf.send_ring
  have a3 := hwf.recv_storage
  have a4 := hwf.send_storage
  have a5 := hwf.early_rows
  have a6 := hwf.sacked_rows
  have a7 := hwf.sack_board
  have a8 := hwf.early_runs
  have a9 := hwf.ack_delay_le
  have a10 := hwf.challenge_le
  have a11 := hwf.keep_alive_ms_ok
  have a12 := hwf.user_timeout_ms_ok
  have a13 := hwf.idle_off_iff
  exact
    { state := hcl
      now_le := by show c2.now.val ≤ now1.val; rw [h16]; exact hnow
      generation := h37
      reset := by show c2.reset = _; rw [h31, hreset]
      timers := htimers
      cold_sound := h1
      keep_alive_at := hkaat
      user_timeout_at := hutat
      keep_alive_owed := hkaow
      reopen_tw_far := htwFar
      rtt_config := h5
      next_rtt_config := inRangeFacts.next_rtt_config_kept
      r2_syn_ms := h46
      reports := hrep
      advice := fun hn => by show c2.retrans.negative_advice_owed = false; rw [h48]; exact hn
      recv_storage := by show c2.recv_buffer.storage = _; rw [hrecvBuf]
      recv_buffer := hrecvBuf
      recv_fin := congrArg (·.fin) h15
      orphaned := inRangeFacts.orphaned_kept
      ended := fun quiet => by
        show c2.incarnation.ended = none
        exact TcpLayerOuter.ack_with_no_end quiet hrun
      recv_window := by show c2.recv.edge.val - c2.recv.next.val ≤ _; rw [h15]; exact env.wnd_le
      send_fin := hfinNone
      send_iss := inRangeFacts.iss_kept
      send_empty := empty
      slot_wf := fun cs l => by
        refine ⟨?_, h6, ?_, ?_, ?_, ?_, h8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
        · rw [hrecvBuf]; exact a1
        · rw [hrecvBuf]; exact a3
        · rw [h7]; exact a4
        · rw [hearly]; exact a5
        · rw [h9]; exact a6
        · rw [h15, hrecvBuf, hearly]; exact a8
        · rw [h26]; exact a9
        · rw [h40, h44]; exact a10
        · rw [h32]; exact a11
        · rw [h33]; exact a12
        · rw [h44]; exact hwf.keep_alive_intvl_ms_ok
        · rw [h44]; exact hwf.keep_alive_probes_ok
        · rw [h22, h32, h33]; exact a13
        · intro _
          refine ⟨?_, ?_, ?_⟩
          · rw [hackow, howes, h31, hreset]; try rfl
          · rw [htimers]; simp [conn.Timers.NONE_eq]
          · rw [h2, hcl]
        · intro hl; rw [hcl] at hl; cases hl
        · intro hf; rw [hcl] at hf; exact hf.elim
        · obtain ⟨_, post, _⟩ := inRangeFacts.flight_stage
          exact post.afterFin.slot
        · have count := TcpLayerOuter.Out.initial
            (TcpLayerOuter.arrive_Conn_arrive_ack_with_out _ _ _ _ c sg sack sack_len) hrun
          exact hwf.initial_none.of_run count inRangeFacts.iss_kept (by rw [inRangeFacts.max_kept])
        · intro hl; rw [hcl] at hl; cases hl
        · have ⟨step, -⟩ := TcpEffect.arrive_ack_with_timer hrun
          refine hwf.deferred_first.of_frame step.handoff step.una step.max ?_
          rw [huna, inRangeFacts.max_kept]
          split
          · exact hin.high
          · exact env.una_le_max }

theorem lastAck_close_row {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config)
    {cs0 : Nat → List (Inc Msg)} {l0 : List (CallsEv Msg)} {i : Usize}
    {c c2 : conn.Conn Bf Rn} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {step : arrive.Step} {ack now1 : U64}
    (hwf : SlotWf laws config deviceMtu cs0 l0 i c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c a p rs)
    (hla : c.state = .LastAck)
    (hreset : c.reset = conn.Reset.None)
    (hnow : c.now.val ≤ now1.val)
    (hrun : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hin : TcpEffect.AckInside c ack)
    (hgo : step ≠ .Go) :
    step = .Drop ∧
    (∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧ at'.val < c2.send.una.val) ∧
    c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
    LastAckCloseRel laws config deviceMtu i c { c2 with owes := c2.ack_owed || c2.owes } now1 := by
  exact lastAck_close_row_core laws config hwf env hla hreset hnow hrun hlift hin (Or.inl hgo)

/-- An in-range ACK beyond our transmitted FIN closes LAST-ACK. -/
theorem lastAck_close_row_fin_acked {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config)
    {cs0 : Nat → List (Inc Msg)} {l0 : List (CallsEv Msg)} {i : Usize}
    {c c2 : conn.Conn Bf Rn} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {step : arrive.Step} {ack now1 : U64}
    (hwf : SlotWf laws config deviceMtu cs0 l0 i c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c a p rs)
    (hla : c.state = .LastAck)
    (hreset : c.reset = conn.Reset.None)
    (hnow : c.now.val ≤ now1.val)
    (hrun : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hin : TcpEffect.AckInside c ack)
    (hfin : ∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if c.send.una.val < ack.val then ack.val else c.send.una.val)) :
    step = .Drop ∧
    (∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧ at'.val < c2.send.una.val) ∧
    c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
    LastAckCloseRel laws config deviceMtu i c { c2 with owes := c2.ack_owed || c2.owes } now1 := by
  exact lastAck_close_row_core laws config hwf env hla hreset hnow hrun hlift hin (Or.inr hfin)

#print axioms lastAck_close_row_fin_acked

#print axioms TcpLayerTopCloseArriveLastAckRow.lastAck_close_row

end TcpLayerTopCloseArriveLastAckRow
