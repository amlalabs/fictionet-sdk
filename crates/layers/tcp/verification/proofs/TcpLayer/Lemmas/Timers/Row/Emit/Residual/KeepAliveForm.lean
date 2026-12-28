import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Touched.EmitTouchedStateSync

/-! # The keep-alive form of an emitted segment, read from its plan

`keepAliveForm_iff_plan`: the segment a row emits has the keep-alive form (RFC 9293 section
3.8.4) exactly when it starts below SND.UNA with no text and no FIN, the native test of
`idle_sent` (alive.rs). A plan below SND.UNA is the empty ACK at SND.NXT - 1 of `plan_ask`,
planned with nothing outstanding and our SYN acknowledged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersRowEmitResidual

theorem keepAliveForm_iff_plan {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {pl : output.Plan} {seg : Segment}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    -- Where a plan starts and what a plan below SND.UNA is (`HeldBelow`).
    (hc3 : (row.incarnation.send.una.val ≤ pl.seq.val ∧
        (row.incarnation.send.next.val ≤ pl.seq.val ∨ 0 < pl.text.val ∨
          (pl.flags &&& arrive.FIN) ≠ 0#u8 ∨
          pl.seq = TcpEffect.emptySeqOf row.incarnation.send)) ∨
      (pl.seq.val + 1 = row.incarnation.send.next.val ∧
        row.incarnation.send.max = row.incarnation.send.una ∧
        pl.text.val = 0 ∧ pl.flags = arrive.ACK))
    (hc6 : row.incarnation.send.next = row.incarnation.send.iss →
      pl.flags.val.testBit 1 = true ∨ pl.seq = TcpEffect.emptySeqOf row.incarnation.send)
    (hsle : pl.seq.val ≤ row.incarnation.send.max.val)
    (f_iss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (f_una_nxt : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (f_nxt_max : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (f_max_span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    -- The segment `write` built of the plan.
    (hno_rst : seg.header.flags.rst = false)
    (hseq : seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : seg.data.length = pl.text.val)
    (hsyn_bit : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin_bit : seg.header.flags.fin = pl.flags.val.testBit 0)
    (hack_iff : seg.header.flags.ack = true ↔ (pl.flags &&& arrive.ACK) ≠ 0#u8)
    (hka_urg : pl.flags = arrive.ACK → pl.seq.val < row.incarnation.send.una.val →
      seg.header.flags.urg = false) :
    (keepAliveForm (sndState inc.agreed inc.proto) seg = true ↔
      (pl.seq.val < row.incarnation.send.una.val ∧ pl.text = 0#u64 ∧
        (pl.flags &&& arrive.FIN) = 0#u8)) ∧
    (pl.seq.val < row.incarnation.send.una.val →
      pl.seq.val + 1 = row.incarnation.send.next.val ∧
      row.incarnation.send.max = row.incarnation.send.una ∧
      pl.text.val = 0 ∧ pl.flags = arrive.ACK ∧
      row.incarnation.send.iss.val < row.incarnation.send.una.val) := by
  have a_iss : row.send.iss.val = row.incarnation.send.iss.val := rfl
  have a_una : row.send.una.val = row.incarnation.send.una.val := rfl
  have a_max : row.send.max.val = row.incarnation.send.max.val := rfl
  have shape : pl.seq.val < row.incarnation.send.una.val →
      pl.seq.val + 1 = row.incarnation.send.next.val ∧
      row.incarnation.send.max = row.incarnation.send.una ∧
      pl.text.val = 0 ∧ pl.flags = arrive.ACK ∧
      row.incarnation.send.iss.val < row.incarnation.send.una.val := by
    intro hlt
    obtain ⟨h1, h2, h3, h4⟩ := hc3.resolve_left fun above => absurd hlt (Nat.not_lt.mpr above.1)
    refine ⟨h1, h2, h3, h4, ?_⟩
    have h2v := congrArg UScalar.val h2
    by_contra hle
    have hni : row.incarnation.send.next = row.incarnation.send.iss :=
      UScalar.eq_of_val_eq (by omega)
    rcases hc6 hni with hb | hb
    · rw [h4, ack_bit1_false] at hb; cases hb
    · have := congrArg UScalar.val hb
      have := TcpEffect.una_le_emptySeqOf (f_una_nxt.trans f_nxt_max)
      omega
  refine ⟨?_, shape⟩
  constructor
  · intro hkf
    obtain ⟨hsa, hun, hsq⟩ := keepAliveForm_facts hkf
    by_cases hm : row.send.iss.val < row.send.max.val
    · obtain ⟨_, hsu, hsn, _⟩ := hrm0.snd_sync hft hm
      rcases hc3 with ⟨hge, _⟩ | ⟨h1, h2, h3, h4⟩
      · exfalso
        rw [hsu, hsn] at hun
        have hu := congrArg UInt32.toNat hun
        rw [TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at hu
        have hmu : row.incarnation.send.max.val = row.incarnation.send.una.val := by
          clear * - hu f_una_nxt f_nxt_max f_max_span
          change row.incarnation.send.una.val % 4294967296 = row.incarnation.send.max.val % 4294967296 at hu
          omega
        rw [hseq, hsn] at hsq
        have hq := congrArg UInt32.toNat hsq
        rw [TcpLayerArrive.ofNat32, UInt32.toNat_sub, TcpLayerArrive.ofNat32] at hq
        have h1v : (1 : UInt32).toNat = 1 := rfl
        rw [h1v] at hq
        omega
      · refine ⟨by have := congrArg UScalar.val h2; omega, UScalar.eq_of_val_eq (by rw [h3]; rfl), ?_⟩
        rw [h4]
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and]
        simp [arrive.ACK_eq, arrive.FIN_eq]
    · exfalso
      have hmi : row.send.max.val = row.send.iss.val := by
        have : row.send.iss.val ≤ row.send.max.val := by
          change row.incarnation.send.iss.val ≤ row.incarnation.send.max.val; omega
        omega
      have hnil := (hrm0.unsent_syn_no_syns hft hmi).1
      rw [TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil _ _ hnil] at hsa
      cases hsa
  · intro hn
    obtain ⟨h1, h2, h3, h4, hiu⟩ := shape hn.1
    have h2v := congrArg UScalar.val h2
    have hm : row.send.iss.val < row.send.max.val := by
      change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
    obtain ⟨_, hsu, hsn, hsa, _⟩ := hrm0.snd_sync hft hm
    have hack_t : seg.header.flags.ack = true :=
      hack_iff.mpr (by rw [h4]; exact and_ack_ne_zero_of_bit4 ack_bit4_true)
    have hsyn_f : seg.header.flags.syn = false := by rw [hsyn_bit, h4]; exact ack_bit1_false
    have hfin_f : seg.header.flags.fin = false := by rw [hfin_bit, h4]; exact ack_bit0_false
    have hurg_f : seg.header.flags.urg = false := hka_urg h4 (by omega)
    have hlen0 : seg.data.length = 0 := by rw [hdlen]; exact h3
    have hnx : UInt32.ofNat row.send.max.val - 1 = UInt32.ofNat pl.seq.val := by
      rw [show row.send.max.val = pl.seq.val + 1 by
        change row.incarnation.send.max.val = _; omega, ← TcpLayerSegmentFin.ofNat32_add]
      simp
    have hmu' : UInt32.ofNat row.send.una.val = UInt32.ofNat row.send.max.val := by
      rw [show row.send.una.val = row.send.max.val by
        change row.incarnation.send.una.val = row.incarnation.send.max.val; omega]
    have hiu' : row.send.iss.val < row.send.una.val := hiu
    unfold keepAliveForm
    rw [hsa, hsu, hsn, hack_t, hsyn_f, hfin_f, hno_rst, hurg_f, hseq, hlen0, hnx, hmu']
    simp [hiu']

end TcpLayerTopTimersRowEmitResidual
