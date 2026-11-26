import TcpLayerTopCloseArriveLastAckBurst
import TcpLayerTopDataGeneralClassify
import TcpLayerTopCloseArriveAckSyncSpec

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

namespace TcpLayerTopCloseArriveLastAckRow

private theorem ok_pair_inj {α β : Type} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' ∧ b = b' :=
  Prod.mk.inj (TcpLayerArrive.ok_inj h)

/-- **The closed LAST-ACK row** (RFC 9293 §3.10.7.4). -/
private theorem lastAck_close_row_core {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config)
    {cs0 : Nat → List (Inc Msg)} {l0 : List (CallsEv Msg)} {i : Usize}
    {c c2 : conn.Conn Bf Rn} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {step : arrive.Step} {ack now1 : U64}
    (hwf : SlotWf laws config cs0 l0 i c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c a p rs)
    (hla : c.state = .LastAck)
    (hreset : c.reset = conn.Reset.None)
    (hnow : c.now.val ≤ now1.val)
    (hrun : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hin : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hfinish : step ≠ .Go ∨ ∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if c.send.una.val < ack.val then ack.val else c.send.una.val)) :
    step = .Drop ∧
    (∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧ at'.val < c2.send.una.val) ∧
    c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
    LastAckCloseRel laws config i c { c2 with owes := c2.ack_owed || c2.owes } now1 := by
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla))))
  obtain ⟨ack', step', c2', hrun', hlift', -, hinr, -, -, -, -, -, -, -, -, ecnOff⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len hstate env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hrun] at hrun'
  obtain ⟨rfl, rfl⟩ := ok_pair_inj hrun'
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨h1, h2, -, -, h5, h6, h7, h8, h9, -, h11, -, -, -, h15, h16, -, agreed, -, -, -, h22, -, -,
    -, h26, -, -, -, -, h31, h32, h33, -, -, -, h37, -, -, h40, -, -, -, h44, h45, h46, -, h48,
    -, -, -, -, -, -, -, -, -, h58⟩ := hinr hin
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
  obtain ⟨hdrop, hcl, -, howes, hackow, htimers, -, hkaat, hutat, hkaow, hreopen, hrep⟩ :=
    (h58.2 (by simp only [hsent]; exact decide_eq_true hat')).2.2.1 hla
  have huna : c2.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
    rw [h11]; split <;> rfl
  refine ⟨hdrop, ⟨at', hsent, by rw [huna]; exact hat'⟩, h11, ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -, -, -⟩ := hwf
  exact
    { state := hcl
      echo_negotiated := fun echo => by
        constructor
        · intro off
          change c2.agreed.ecn = .Off at off
          have prior : c.agreed.ecn = .Off := (congrArg conn.Agreed.ecn agreed).symm.trans off
          change c2.ecn.ece_owed = false ∧ c2.ecn.timer_hold = false ∧ c2.ecn.reduced_until = 0#u64
          rw [ecnOff prior]
          exact echo.1 prior
        · change SavedEcho c2.reopen
          rw [hreopen]
          exact SavedEcho.inactive rfl
      now_le := by show c2.now.val ≤ now1.val; rw [h16]; exact hnow
      generation := h37
      reset := by show c2.reset = _; rw [h31, hreset]
      timers := htimers
      cold_sound := h1
      keep_alive_at := hkaat
      user_timeout_at := hutat
      keep_alive_owed := hkaow
      reopen_tw_far := by show c2.reopen.tw_at_far = false; rw [hreopen]; try rfl
      rtt_config := h5
      r1_ms := h44
      r2_syn_ms := h46
      r2_ms := h45
      reports := hrep
      advice := fun hn => by show c2.retrans.negative_advice_owed = false; rw [h48]; exact hn
      recv_storage := by show c2.recv.buffer.storage = _; rw [h15]
      recv_window := by show c2.recv.edge.val - c2.recv.next.val ≤ _; rw [h15]; exact env.wnd_le
      slot_wf := fun cs l => by
        refine ⟨?_, h6, ?_, ?_, ?_, ?_, h8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
        · rw [h15]; exact a1
        · rw [h15]; exact a3
        · rw [h7]; exact a4
        · rw [h15]; exact a5
        · rw [h9]; exact a6
        · rw [h15]; exact a8
        · rw [h26]; exact a9
        · rw [h40]; exact a10
        · rw [h32]; exact a11
        · rw [h33]; exact a12
        · rw [h22, h32, h33]; exact a13
        · intro _
          refine ⟨?_, ?_, ?_⟩
          · rw [hackow, howes, h31, hreset]; try rfl
          · rw [htimers]; simp [conn.Timers.NONE]
          · rw [h2, hcl]
        · intro hl; rw [hcl] at hl; cases hl
        · intro hf; rw [hcl] at hf; exact hf.elim }

theorem lastAck_close_row {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config)
    {cs0 : Nat → List (Inc Msg)} {l0 : List (CallsEv Msg)} {i : Usize}
    {c c2 : conn.Conn Bf Rn} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {step : arrive.Step} {ack now1 : U64}
    (hwf : SlotWf laws config cs0 l0 i c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c a p rs)
    (hla : c.state = .LastAck)
    (hreset : c.reset = conn.Reset.None)
    (hnow : c.now.val ≤ now1.val)
    (hrun : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hin : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hgo : step ≠ .Go) :
    step = .Drop ∧
    (∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧ at'.val < c2.send.una.val) ∧
    c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
    LastAckCloseRel laws config i c { c2 with owes := c2.ack_owed || c2.owes } now1 := by
  exact lastAck_close_row_core laws config hwf env hla hreset hnow hrun hlift hin (Or.inl hgo)

/-- An in-range ACK beyond our transmitted FIN closes LAST-ACK. -/
theorem lastAck_close_row_fin_acked {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config)
    {cs0 : Nat → List (Inc Msg)} {l0 : List (CallsEv Msg)} {i : Usize}
    {c c2 : conn.Conn Bf Rn} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {step : arrive.Step} {ack now1 : U64}
    (hwf : SlotWf laws config cs0 l0 i c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c a p rs)
    (hla : c.state = .LastAck)
    (hreset : c.reset = conn.Reset.None)
    (hnow : c.now.val ≤ now1.val)
    (hrun : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (step, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hin : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hfin : ∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if c.send.una.val < ack.val then ack.val else c.send.una.val)) :
    step = .Drop ∧
    (∃ at' : U64, c.send.fin = conn.Fin.Sent at' ∧ at'.val < c2.send.una.val) ∧
    c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
    LastAckCloseRel laws config i c { c2 with owes := c2.ack_owed || c2.owes } now1 := by
  exact lastAck_close_row_core laws config hwf env hla hreset hnow hrun hlift hin (Or.inr hfin)

#print axioms lastAck_close_row_fin_acked

#print axioms TcpLayerTopCloseArriveLastAckRow.lastAck_close_row

end TcpLayerTopCloseArriveLastAckRow
