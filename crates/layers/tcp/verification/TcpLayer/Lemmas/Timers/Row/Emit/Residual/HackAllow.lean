import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.AckAllow
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Output.WindowField

/-! # TcpLayerTopTimersRowEmitResidual: the bare ACK a row emits spends an ACK credit

`hack_allow_of_emit`: a bare ACK the row emits that is no window update finds a positive
ACK allowance (RFC 5681 section 4.2, `AckCountOk`). A quiet plan is the owed acknowledgment at
`empty_seq` or the keep-alive (`HeldBelow`). The keep-alive is `keepAliveForm`, so not a bare ACK.
The owed acknowledgment has the allowance by `ack_allowance_sync`, or the row's offer opens
the window (`OfferOpens`): the window field announces at least `wndScaled (window_offered)`, beyond every
remaining window of an earlier ACK (`rcv_sync`), so the ACK is a window update. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersRowEmitResidual

/-- A flag byte without bits 0 and 1 has neither SYN nor FIN. -/
theorem syn_fin_zero_of_bits' (flags : U8) (b0 : flags.val.testBit 0 = false)
    (b1 : flags.val.testBit 1 = false) : (flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_or]
  have hs : arrive.SYN.val = 2 := arrive.SYN_val
  have hf : arrive.FIN.val = 1 := arrive.FIN_val
  rw [hs, hf]
  show flags.val &&& (2 ||| 1) = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  rcases i with _ | _ | i
  · simp [b0]
  · simp [b1]
  · have h3 : Nat.testBit 3 (i + 1 + 1) = false :=
      Nat.testBit_eq_false_of_lt (by
        calc 3 < 2 ^ 2 := by decide
          _ ≤ 2 ^ (i + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega))
    have h21 : (2 ||| 1 : Nat) = 3 := by decide
    simp [h21, h3]

/-- A non-SYN advertises the scaled offer or rounds up the window last announced
on the wire when the larger field fits. -/
theorem window_field_nonSyn_scaled {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (flags : U8) (w : U16)
    (hbit : flags.val.testBit 1 = false) (hwf : RingWf lw c.recv_buffer)
    (hkept : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hsh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hnxt : c.incarnation.recv.next.val ≤ seq.LIMIT.val - 2)
    (h : output.Conn.window_field bR bM eR eM c flags = ok w) :
    let shift := c.incarnation.agreed.receive_shift.val
    let room := (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val
    let base := wndScaled (wndOf room (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
      c.incarnation.recv.next.val shift
      (min (((lw.view c.recv_buffer.storage).length + 1) / 2) c.incarnation.agreed.send_mss.val)) shift
    w.val * 2 ^ shift = base ∨
      (0 < shift ∧
        w.val = TcpEffect.roundedWindowVal c.incarnation.recv.edge.val c.incarnation.last_ack_sent.val
          c.incarnation.recv.next.val shift ∧
        base < w.val * 2 ^ shift ∧ w.val ≤ 65535 ∧ w.val * 2 ^ shift ≤ room ∧
        c.incarnation.recv.next.val + w.val * 2 ^ shift < seq.LIMIT.val - 1) := by
  have hz : (flags &&& arrive.SYN) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, show arrive.SYN.val = 2 ^ 1 by rewrite [arrive.SYN_eq]; decide, Nat.and_two_pow, hbit]
    rfl
  match (TcpEffect.window_field_effect bR bM eR eM c flags w).mp h with
  | .syn (is_syn := hne) .. => exact absurd hz hne
  | .scaled (offered := wo') (shifted := i2') (field := m) (rounded := choice)
      (offered_ok := hwo') (shift_ok := hi2') (clamp_ok := hm) (rounded_ok := choiceRead) .. =>
    obtain ⟨wo, hwo, hwov⟩ := TcpLayerTopDataUser.window_offered_val eR eM lw c hwf hkept hsh hnxt
    rw [hwo] at hwo'
    obtain rfl := ok_inj hwo'
    have hsh64 : c.incarnation.agreed.receive_shift.val < 64 := by omega
    obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
      (U64.ShiftRight_spec wo c.incarnation.agreed.receive_shift hsh64)
    rw [hi2] at hi2'
    obtain rfl := ok_inj hi2'
    have hmv := TcpEffect.min64_val hm
    have h65535 : (65535#u64 : U64).val = 65535 := rfl
    rw [h65535, hi2v] at hmv
    have hle : m.val ≤ 65535 := by rw [hmv]; exact Nat.min_le_right _ _
    have baseCast : (UScalar.cast .U16 m).val = m.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change m.val < 2 ^ 16; omega)
    change (UScalar.cast .U16 (choice.getD m)).val * 2 ^ c.incarnation.agreed.receive_shift.val =
      _ ∨ _
    have baseVal : m.val * 2 ^ c.incarnation.agreed.receive_shift.val =
        wndScaled (wndOf ((lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
          (c.incarnation.recv.edge.val - c.incarnation.recv.next.val) c.incarnation.recv.next.val
          c.incarnation.agreed.receive_shift.val
          (min (((lw.view c.recv_buffer.storage).length + 1) / 2) c.incarnation.agreed.send_mss.val))
          c.incarnation.agreed.receive_shift.val := by
      rw [hmv, ← hwov]
      unfold wndScaled
      rw [Nat.shiftLeft_eq]
    cases choice with
    | none => exact Or.inl (by simpa only [Option.getD_none, baseCast] using baseVal)
    | some rounded =>
      obtain ⟨shifted, grew, fitsHeader, roundedVal, room, space, fitsRoom, fitsLimit⟩ :=
        TcpEffect.tryRoundedWindow_some_values bR bM eR eM hsh choiceRead
      obtain ⟨actualRoom, actualRead, roomVal⟩ :=
        TcpLayerTopDataUser.conn_room_spec eR eM lw c hwf
      have same := ok_inj (space.symm.trans actualRead)
      subst actualRoom
      have castVal : (UScalar.cast .U16 rounded).val = rounded.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by change rounded.val < 2 ^ 16; omega)
      rw [roomVal] at fitsRoom
      simp only [Option.getD_some, castVal]
      exact Or.inr ⟨shifted, roundedVal, baseVal ▸ Nat.mul_lt_mul_of_pos_right grew Nat.one_le_two_pow,
        fitsHeader, fitsRoom, fitsLimit⟩

/-- Rcv.Wind.Shift in force is the row's receive shift once both SYNs are in the log
(RFC 7323 section 2.2): the agreement fixes it (`AgreedOk`, `agreed_sync`), and where Window
Scale was not seen the row's scaling is off and its shift 0 (`crossing_offers`,
`agreed_scaling_sync`). -/
theorem rcvShiftNow_eq_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {v : IpVersion} {r : Nat}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hnss : row.state ≠ .SynSent)
    (hAg : AgreedOk v r inc.proto inc.agreed) (hhs : handshakeSeen inc.proto = true)
    (hoff : row.agreed.scaling = .Off → row.agreed.receive_shift.val = 0) :
    rcvShiftNow inc.agreed inc.proto = row.agreed.receive_shift.val := by
  obtain ⟨-, hag_rcv, -, -, -, hag_set⟩ := hrm.agreed_sync hft hnss
  obtain ⟨hws, -⟩ := hAg.2 hhs
  have hopen : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = false →
      established inc.agreed inc.proto = false := by
    intro hcs hset
    cases he : established inc.agreed inc.proto
    · rfl
    · have := hag_set he hcs; rw [hset] at this; cases this
  unfold rcvShiftNow
  rw [hhs, Bool.true_and]
  by_cases hw : windowScaleSeen inc.proto = true
  · simp only [hw, ↓reduceIte]; exact hag_rcv
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases hcs : crossingSyns inc.proto
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hws
      rcases hws with ⟨⟨h0, -⟩, -⟩ | ⟨-, ⟨ps, hps', sc, hsc, -⟩, hours⟩
      · rw [← hag_rcv, h0]
      · exfalso
        apply hw
        unfold windowScaleSeen
        rw [Bool.and_eq_true]
        exact ⟨hours, List.any_eq_true.mpr ⟨ps, hps', by cases h : ps.wsValues <;> simp_all⟩⟩
    · simp only [hcs, hw, Bool.false_eq_true, ↓reduceIte] at hws
      cases hset : crossingOptionsSettled inc.proto
      · have hours := (hrm.crossing_offers hft (hopen hcs hset) hcs hset).1
        have hpeer : ¬ TcpLayerTopInv.peerWsOffered (peerSyns inc.proto) = true := by
          intro hpeer; apply hw; unfold windowScaleSeen
          rw [hours, TcpLayerTopInv.any_of_peerWsOffered hpeer]; rfl
        have hsoff : row.agreed.scaling = .Off := by
          cases hsc : row.agreed.scaling with
          | On => exact absurd ((hrm.agreed_scaling_sync hft hnss).1.mp hsc) hpeer
          | Off => rfl
        exact (hoff hsoff).symm
      · simp only [hset, ↓reduceIte] at hws; rw [← hag_rcv, hws.1]

/-- **`RowEmitMinimalStep.hack_allow`**: a bare ACK the row emits that is no window update
finds a positive ACK allowance (RFC 5681 section 4.2). A quiet plan is the owed acknowledgment
at `empty_seq` or the keep-alive (`HeldBelow`); the keep-alive is `keepAliveForm`; the owed
acknowledgment has the allowance, an owed acknowledgment, or the offer opens the window, and
then the segment announces a window beyond every remaining one (`rcv_sync`): a window update.
An owed acknowledgment (`Reply.isAck`) leaves credit (`owed_noAck_of_allowance_zero`). -/
theorem hack_allow_of_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {b : output.Built} {len : Usize} {out out' : Slice U8} {seg : Segment}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hff : PlanFlagFacts row b.plan)
    (hheld : HeldBelow eR eM row b.plan)
    (hseq : seg.header.seq = UInt32.ofNat b.plan.seq.val)
    (hackv : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hdlen : seg.data.length = b.plan.text.val)
    (hsyn : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = b.plan.flags.val.testBit 0)
    (huna_nxt : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hunaIss : row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing)
    (hwf : RingWf lwB row.recv_buffer)
    (hkept : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824)
    (hsh : row.incarnation.agreed.receive_shift.val ≤ 14)
    (hnxt : row.incarnation.recv.next.val ≤ seq.LIMIT.val - 2)
    {v : IpVersion} {rw : Nat} (hAg : AgreedOk v rw inc.proto inc.agreed)
    (hoff : row.state ≠ .SynSent → row.agreed.scaling = .Off → row.agreed.receive_shift.val = 0)
    {net : Network} {cfg : LocalConfig}
    (hEvs : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (noRetry : ∀ q x, (q, .received x) ∈ withPrefix inc.proto → NoSynAckSent q →
      x.d.action = .replyAck → passiveSynRetry inc.agreed q x = false) :
    bareAck inc.agreed inc.proto seg = true →
    windowUpdate inc.agreed inc.proto seg = false →
    0 < (ackAllowance inc.agreed inc.proto).1 := by
  intro hba hnwu
  have hft : HasFourTuple row.state := ready.live
  unfold bareAck at hba
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hba
  obtain ⟨⟨⟨⟨⟨hA, hS⟩, hF⟩, hR⟩, hD⟩, hK⟩ := hba
  have hb1 : b.plan.flags.val.testBit 1 = false := by rw [← hsyn]; exact hS
  have hb0 : b.plan.flags.val.testBit 0 = false := by rw [← hfin]; exact hF
  have hnil : seg.data = [] := List.isEmpty_iff.mp hD
  have htext : b.plan.text.val = 0 := by rw [← hdlen, hnil]; rfl
  have hsf : (b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 :=
    syn_fin_zero_of_bits' b.plan.flags hb0 hb1
  have hnss : row.state ≠ .SynSent := fun hss => by
    have := (hff.synSent_only hss).2.2; rw [hb1] at this; cases this
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := ready.iss_una
  have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := ready.next_max
  have hmax_gt : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
    apply Nat.lt_of_not_le
    intro hle
    have hmax : row.incarnation.send.max = row.incarnation.send.iss := UScalar.eq_of_val_eq (by omega)
    have hnext : row.incarnation.send.next = row.incarnation.send.iss := UScalar.eq_of_val_eq (by omega)
    have hntw : row.incarnation.state ≠ .TimeWait := by
      intro htw
      have huna : row.incarnation.send.una = row.incarnation.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hunaIss huna with h | h | h | h <;>
        (change row.incarnation.state = _ at h; rw [htw] at h; cases h)
    have := ready.unsent_syn hnext hmax hntw
    rw [hb1] at this; cases this
  have hsnd := hrm.snd_sync hft hmax_gt
  have hours : ourSyns inc.proto ≠ [] := by
    intro h0
    have := TcpLayerTopDataArriveRfcCore.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto h0
    rw [hsnd.1] at this; cases this
  rcases hheld.2.2.2.2.2.2 lwE hiu huna_nxt hnm htext hsf with ⟨hsmax, howd⟩ | ⟨hka1, hka2⟩
  · -- The owed acknowledgment at `empty_seq`.
    obtain ⟨-, -, hcredit⟩ := hrm.ack_allowance_sync hft hnss
    rcases hcredit howd with h | h | hopen
    · exact h
    · apply Nat.pos_of_ne_zero
      intro h0
      obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp h
      rw [owed_noAck_of_allowance_zero inc.proto hEvs noRetry h0 q hq] at hqa
      cases hqa
    · exfalso
      have hbuf : ∃ st, bR.as_ref row.send_buffer.storage = ok st :=
        ⟨_, lwB.as_ref row.send_buffer.storage⟩
      obtain ⟨-, -, -, -, hwin, -⟩ :=
        TcpLayerTopTimersRowEmitInputs.write_ports_rst_and_data bR bM eR eM row b len out out' seg
          ready hspan hbuf hwr hencs
      have hbw := TcpLayerTopTimersRowEmitInputs.build_window bR bM eR eM row b.plan b ready.built_ok
      have hscaled := window_field_nonSyn_scaled eR eM lwB row b.plan.flags b.window hb1 hwf hkept hsh
        hnxt hbw
      have hwv : seg.header.window.toNat = b.window.val := by
        rw [hwin, TcpSegmentRfc.u16_toNat]
      have hpsome : (peerSyn inc.proto).isSome = true := by
        have hiff := TcpLayerTopCloseArriveTwSpec.receiveState_isSome_iff_peerSyn_of_valid
          (cfgOf := fun _ : Unit => cfg) (secret := ()) hEvs
        obtain ⟨rs0, hrs0, -⟩ := hrm.rcv_sync hft hnss
        rw [hrs0] at hiff
        exact hiff.symm
      have hhs : handshakeSeen inc.proto = true := by
        unfold handshakeSeen
        rw [hpsome]
        cases h : ourSyns inc.proto with
        | nil => exact absurd h hours
        | cons _ _ => rfl
      have hshift := rcvShiftNow_eq_row hrm hft hnss hAg hhs (hoff hnss)
      have hann : announcedWindow inc.agreed inc.proto seg = b.window.val * 2 ^ row.agreed.receive_shift.val := by
        unfold announcedWindow
        have hns : seg.isSyn = false := hS
        rw [hns, hwv, hshift]; rfl
      unfold OfferOpens at hopen
      have hgt : row.recv.edge.val - row.recv.next.val < announcedWindow inc.agreed inc.proto seg := by
        rw [hann]; change _ < b.window.val * 2 ^ row.incarnation.agreed.receive_shift.val
        rcases hscaled with same | ⟨_, _, larger, _⟩
        · rw [same]; exact hopen
        · exact Nat.lt_trans hopen larger
      obtain ⟨rs, -, -, -, -, -, -, hsa2, -⟩ := hrm.rcv_sync hft hnss
      have hack := hackv hA
      have hwu : windowUpdate inc.agreed inc.proto seg = true := by
        unfold windowUpdate
        rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨by omega, ?_⟩
        intro sa hsa
        split
        · rename_i r hrem
          rw [hack] at hrem
          obtain ⟨h1, h2⟩ := hsa2 sa hsa r hrem
          rw [hack, h1]
          simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
          omega
        · rfl
      rw [hwu] at hnwu; cases hnwu
  · -- The keep-alive: `keepAliveForm`, so no bare ACK.
    exfalso
    have hmu : row.incarnation.send.max.val = row.incarnation.send.una.val := congrArg UScalar.val hka2
    have hnmx : row.incarnation.send.next.val = row.incarnation.send.max.val := by omega
    have hfl : b.plan.flags = arrive.ACK := by
      rcases hheld.2.2.1 lwE hiu huna_nxt hnm with h | ⟨_, _, _, h⟩
      · exfalso; have := h.1; omega
      · exact h
    have hb5 : b.plan.flags.val.testBit 5 = false := by rw [hfl]; rewrite [arrive.ACK_eq]; decide
    have hb6 : b.plan.flags.val.testBit 6 = false := by rw [hfl]; rewrite [arrive.ACK_eq]; decide
    have hb7 : b.plan.flags.val.testBit 7 = false := by rw [hfl]; rewrite [arrive.ACK_eq]; decide
    obtain ⟨_, _, _, _, _, _, _, hurgw⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
      b len out out' seg ready hspan hb5 hb6 hb7 hwr hencs
    have hurg : seg.header.flags.urg = false := by
      rw [hurgw]
      have hnot : ¬ row.incarnation.send.una.val ≤ b.plan.seq.val := by omega
      simp [hnot]
    have hsa : row.send.iss.val < row.send.una.val := by
      change row.incarnation.send.iss.val < row.incarnation.send.una.val; omega
    obtain ⟨_, hsu, hsn, hsack, _⟩ := hsnd
    have hseq' : seg.header.seq = UInt32.ofNat row.send.max.val - 1 := by
      rw [hseq]
      change UInt32.ofNat b.plan.seq.val = UInt32.ofNat row.incarnation.send.max.val - 1
      rw [← hnmx, ← hka1]
      grind
    have hka : keepAliveForm (sndState inc.agreed inc.proto) seg = true := by
      unfold keepAliveForm
      rw [hsack, hsu, hsn, hA, hS, hF, hR, hurg, hseq', hnil]
      have hum : row.send.una.val = row.send.max.val := hmu.symm
      have hmg : row.send.iss.val < row.send.max.val := hmax_gt
      simp [hmg, hum]
    rw [hka] at hK; cases hK

/-- **`RowEmitMinimalStep.hwu`**: a bare ACK the row emits that updates the window with no ACK
credit left follows a RECEIVE that returned octets since the last ACK-bearing segment sent
(RFC 5681 section 4.2: "other than to update the offered window as the receiving application
consumes new data"). A quiet plan is the owed acknowledgment at `empty_seq` or the keep-alive
(`HeldBelow`); the keep-alive is `keepAliveForm`, so no bare ACK. With the credit spent no owed
reply is an acknowledgment (`owed_noAck_of_allowance_zero`), and the owed ACK is the window
update `ack_owed_read` ties to such a RECEIVE. -/
theorem hwu_of_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {b : output.Built} {len : Usize} {out out' : Slice U8} {seg : Segment}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hff : PlanFlagFacts row b.plan)
    (hheld : HeldBelow eR eM row b.plan)
    (hseq : seg.header.seq = UInt32.ofNat b.plan.seq.val)
    (hdlen : seg.data.length = b.plan.text.val)
    (hsyn : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = b.plan.flags.val.testBit 0)
    (huna_nxt : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hunaIss : row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing)
    {net : Network} {cfg : LocalConfig}
    (hEvs : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (noRetry : ∀ q x, (q, .received x) ∈ withPrefix inc.proto → NoSynAckSent q →
      x.d.action = .replyAck → passiveSynRetry inc.agreed q x = false) :
    bareAck inc.agreed inc.proto seg = true →
    windowUpdate inc.agreed inc.proto seg = true →
    (ackAllowance inc.agreed inc.proto).1 = 0 →
    ReadSinceAck (entries inc.log) := by
  intro hba _ h0
  have hft : HasFourTuple row.state := ready.live
  unfold bareAck at hba
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hba
  obtain ⟨⟨⟨⟨⟨hA, hS⟩, hF⟩, hR⟩, hD⟩, hK⟩ := hba
  have hb1 : b.plan.flags.val.testBit 1 = false := by rw [← hsyn]; exact hS
  have hb0 : b.plan.flags.val.testBit 0 = false := by rw [← hfin]; exact hF
  have hnil : seg.data = [] := List.isEmpty_iff.mp hD
  have htext : b.plan.text.val = 0 := by rw [← hdlen, hnil]; rfl
  have hsf : (b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 :=
    syn_fin_zero_of_bits' b.plan.flags hb0 hb1
  have hnss : row.state ≠ .SynSent := fun hss => by
    have := (hff.synSent_only hss).2.2; rw [hb1] at this; cases this
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := ready.iss_una
  have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := ready.next_max
  rcases hheld.2.2.2.2.2.2 lwE hiu huna_nxt hnm htext hsf with ⟨_, howd⟩ | ⟨hka1, hka2⟩
  · -- The owed acknowledgment at SND.MAX: with no credit and no owed acknowledgment, the
    -- window update a RECEIVE that returned octets owes.
    refine hrm.ack_owed_read hft hnss howd h0 ?_
    rw [List.any_eq_false]
    intro q hq
    rw [owed_noAck_of_allowance_zero inc.proto hEvs noRetry h0 q hq]
    simp
  · -- The keep-alive: `keepAliveForm`, so no bare ACK.
    exfalso
    have hmax_gt : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
      apply Nat.lt_of_not_le
      intro hle
      have hmax : row.incarnation.send.max = row.incarnation.send.iss := UScalar.eq_of_val_eq (by omega)
      have hnext : row.incarnation.send.next = row.incarnation.send.iss := UScalar.eq_of_val_eq (by omega)
      have hntw : row.incarnation.state ≠ .TimeWait := by
        intro htw
        have huna : row.incarnation.send.una = row.incarnation.send.iss := UScalar.eq_of_val_eq (by omega)
        rcases hunaIss huna with h | h | h | h <;>
          (change row.incarnation.state = _ at h; rw [htw] at h; cases h)
      have := ready.unsent_syn hnext hmax hntw
      rw [hb1] at this; cases this
    have hsnd := hrm.snd_sync hft hmax_gt
    have hmu : row.incarnation.send.max.val = row.incarnation.send.una.val := congrArg UScalar.val hka2
    have hnmx : row.incarnation.send.next.val = row.incarnation.send.max.val := by omega
    have hfl : b.plan.flags = arrive.ACK := by
      rcases hheld.2.2.1 lwE hiu huna_nxt hnm with h | ⟨_, _, _, h⟩
      · exfalso; have := h.1; omega
      · exact h
    have hb5 : b.plan.flags.val.testBit 5 = false := by rw [hfl]; rewrite [arrive.ACK_eq]; decide
    have hb6 : b.plan.flags.val.testBit 6 = false := by rw [hfl]; rewrite [arrive.ACK_eq]; decide
    have hb7 : b.plan.flags.val.testBit 7 = false := by rw [hfl]; rewrite [arrive.ACK_eq]; decide
    obtain ⟨_, _, _, _, _, _, _, hurgw⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
      b len out out' seg ready hspan hb5 hb6 hb7 hwr hencs
    have hurg : seg.header.flags.urg = false := by
      rw [hurgw]
      have hnot : ¬ row.incarnation.send.una.val ≤ b.plan.seq.val := by omega
      simp [hnot]
    obtain ⟨_, hsu, hsn, hsack, _⟩ := hsnd
    have hseq' : seg.header.seq = UInt32.ofNat row.send.max.val - 1 := by
      rw [hseq]
      change UInt32.ofNat b.plan.seq.val = UInt32.ofNat row.incarnation.send.max.val - 1
      rw [← hnmx, ← hka1]
      grind
    have hka : keepAliveForm (sndState inc.agreed inc.proto) seg = true := by
      unfold keepAliveForm
      rw [hsack, hsu, hsn, hA, hS, hF, hR, hurg, hseq', hnil]
      have hum : row.send.una.val = row.send.max.val := hmu.symm
      have hmg : row.send.iss.val < row.send.max.val := hmax_gt
      simp [hmg, hum]
    rw [hka] at hK; cases hK

end TcpLayerTopTimersRowEmitResidual
