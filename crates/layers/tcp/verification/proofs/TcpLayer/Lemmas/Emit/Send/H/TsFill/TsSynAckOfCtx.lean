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
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Send.H.TsFill.TsValsOfCtx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Row.EmitRecords.Unsent
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.TsSynAckPrefix
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerTopTimersRowEmitActive (stampsIsOn options_wire_facts)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendHTsFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- RFC 7323 section 3.2: a `<SYN,ACK>` carries Timestamps only answering a peer initial SYN
that carried them, or with crossing SYNs after our initial SYN carried them.

The emitted `<SYN,ACK>` carries Timestamps only with Timestamps agreed. If we sent a `<SYN,ACK>`
before, the first one carried Timestamps too (`syn_ack_ts_stamps`), and its own `SendOk` in the
log gives the clause on its prefix, which a longer log keeps. Otherwise either we sent no SYN yet
(passive SYN-RECEIVED: the peer SYNs are the peer's initial SYN alone, and the agreement needs a
peer SYN with Timestamps), or every SYN we sent is an initial SYN, which outside SYN-SENT with our
SYN unacknowledged means crossing SYNs (`syn_unacked_syn_acks`), and with Timestamps agreed one of
our SYNs carried them (`crossing_offers` before the crossing options settle, `AgreedOk` after). -/
theorem tsSynAck_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    (emitTx s' row inc hd out' seg).seg.isSynAck = true →
      (emitTx s' row inc hd out' seg).seg.tsValues ≠ [] →
        (peerInitialSynHas inc.proto fun o => !o.tsValues.isEmpty) = true ∨
          crossingSyns inc.proto = true ∧
            ((ourSyns inc.proto).any fun o => o.isInitialSyn && !o.tsValues.isEmpty) = true := by
  intro hsa hts
  change seg.isSynAck = true at hsa
  change seg.tsValues ≠ [] at hts
  have hsa' := hsa
  unfold Segment.isSynAck at hsa'
  obtain ⟨hsyn, hack⟩ := (Bool.and_eq_true _ _).mp hsa'
  have hb4 : s'.built.plan.flags.val.testBit 4 = true := C.hack_bit.symm.trans hack
  have hb1 : s'.built.plan.flags.val.testBit 1 = true := C.hsyn.symm.trans hsyn
  have hne : row.state ≠ .SynSent := CtxTs.not_synSent_of_ack C hack
  -- Timestamps are agreed: the `<SYN,ACK>` carries them only then
  have hon : row.agreed.stamps = .On := by
    have hw := (CtxTs.wire_ts C).1
    have hnn : seg.tsValues.isEmpty = false := by
      cases h : seg.tsValues with
      | nil => exact absurd h hts
      | cons _ _ => rfl
    rw [hnn, hb4] at hw
    change true = (stampsIsOn row.agreed.stamps || _) at hw
    cases h : row.agreed.stamps with
    | On => rfl
    | Off => rw [h] at hw; simp at hw
  -- our SYN is unacknowledged: a SYN goes at SND.NXT = ISS outside SYN-SENT
  have hnext : row.incarnation.send.next = row.incarnation.send.iss :=
    (C.hff.syn_only_at_unacked hb1).resolve_left hne
  have hune := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
  have hiu := C.ready.iss_una
  have huna : row.send.una = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have hv := congrArg UScalar.val hnext
    change row.send.next.val = row.send.iss.val at hv
    omega
  -- the log of the row's connection is valid
  obtain ⟨net0, -, -, het0⟩ :=
    (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
      (by rw [C.hcs_nm]; simp)
  have hvalid : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net0 0 inc.agreed
      inc.proto := het0.2.2.2.2.1
  have hEvs : ∀ pe ∈ withPrefix inc.proto,
      EventOk net0 (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed pe := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hevok⟩ := hvalid
    exact hevok
  cases hfa : (ourSyns inc.proto).find? (·.isSynAck) with
  | some s1 =>
    -- an earlier `<SYN,ACK>` of ours carried Timestamps and met the clause when it went out
    obtain ⟨-, hs1ts⟩ := C.hrm0.syn_ack_ts_stamps C.hft s1 hfa
    have hs1ts' : (!s1.tsValues.isEmpty) = true := by rw [hs1ts, hon]
    have hs1mem : s1 ∈ ourSyns inc.proto := List.mem_of_find?_eq_some hfa
    have hs1sa : s1.isSynAck = true := List.find?_some hfa
    obtain ⟨l0, r0, x, hsplit, hxs⟩ := TcpLayerTopTsSynAckPrefix.sent_of_mem_ourSyns hs1mem
    have hmem : (l0, Event.sent x) ∈ withPrefix inc.proto := by
      rw [hsplit]; exact TcpLayerTopTsSynAckPrefix.mem_withPrefix_mid l0 r0 _
    have hok : SendOk net0 (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed l0 x :=
      (hEvs _ hmem).2.2.2.2.2.2
    obtain ⟨-, hrules, -⟩ := hok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, htsSA, -⟩ := hrules
    have hxsa : x.seg.isSynAck = true := by rw [hxs]; exact hs1sa
    have hxts : x.seg.tsValues ≠ [] := by
      rw [hxs]; intro hnil; rw [hnil] at hs1ts'; simp at hs1ts'
    rw [hsplit]
    rcases htsSA hxsa hxts with h | ⟨h1, h2⟩
    · exact Or.inl (TcpLayerTopTsSynAckPrefix.peerInitialSynHas_append h)
    · exact Or.inr ⟨TcpLayerTopTsSynAckPrefix.crossingSyns_append h1,
        TcpLayerTopTsSynAckPrefix.ourSyns_any_append h2⟩
  | none =>
    have hnoSA : ∀ s ∈ ourSyns inc.proto, s.isSynAck = false := fun s hs =>
      Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfa s hs)
    have hpw := (C.hrm0.agreed_scaling_sync C.hft hne).2.2 hon
    by_cases hnil : ourSyns inc.proto = []
    · -- no SYN of ours yet: SYN-RECEIVED, whose only peer SYN is the peer's initial SYN
      have hph := C.hrm0.phase_eq
      have hnsync : phase inc.agreed inc.proto ≠ .synchronized := fun h =>
        TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvalid
          C.hrm0.not_ended h hnil
      have hphS : phase inc.agreed inc.proto = .synReceived := by
        rw [hph] at hnsync ⊢
        have hft := C.hft
        unfold rowPhase at hnsync ⊢
        cases hst : row.state <;> simp only [hst] at hnsync hft hne ⊢ <;>
          simp_all [HasFourTuple]
      have hfin := TcpLayerTopRowEmitRecords.ourFinSeq_none_of_phase_synReceived hphS
      rw [TcpLayerTopRowEmitRecords.peerSyns_unsent hEvs hnil hfin] at hpw
      left
      unfold peerInitialSynHas
      cases hpi : peerInitialSyn inc.proto with
      | none => rw [hpi] at hpw; simp at hpw
      | some s0 => rw [hpi] at hpw; simpa using hpw
    · -- every SYN of ours is an initial SYN: crossing SYNs
      have hcross : crossingSyns inc.proto = true := by
        cases hc : crossingSyns inc.proto with
        | true => rfl
        | false =>
          obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hnil
          have h := (C.hrm0.syn_unacked_syn_acks C.hft huna hne hc s hs).1
          rw [hnoSA s hs] at h
          cases h
      have hlt : row.send.iss.val < row.send.max.val := by
        have h1 := C.ready.iss_next
        have h2 := C.ready.next_max
        have hmaxne : row.send.max.val ≠ row.send.iss.val := fun h =>
          hnil (C.hrm0.unsent_syn_no_syns C.hft h).1
        omega
      have hest : established inc.agreed inc.proto = false := by
        obtain ⟨-, -, -, hsAck, -⟩ := C.hrm0.snd_sync C.hft hlt
        unfold established
        rw [hsAck, huna]
        simp
      have hoursTs : (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true := by
        cases hset : crossingOptionsSettled inc.proto with
        | false => exact ((C.hrm0.crossing_offers C.hft hest hcross hset).2 hon).2
        | true =>
          have hag := TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed hvalid
          have hts_ok : inc.agreed.tsOk = true := by
            rw [(C.hrm0.agreed_sync C.hft hne).2.2.2.1, hon]
          have hps : (peerSyn inc.proto).isSome = true := by
            unfold crossingSyns at hcross
            obtain ⟨r, hr, hrp⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp hcross).2
            obtain ⟨hri, hrpr⟩ := (Bool.and_eq_true _ _).mp hrp
            unfold Segment.isInitialSyn at hri
            unfold peerSyn
            rw [List.find?_isSome]
            exact ⟨r, hr, by simp [Segment.isSyn, ((Bool.and_eq_true _ _).mp hri).1, hrpr]⟩
          have hhs : handshakeSeen inc.proto = true := by
            unfold handshakeSeen
            rw [hps]
            simp [hnil]
          have h2 := hag.2 hhs
          dsimp only at h2
          obtain ⟨-, h3⟩ := h2
          cases hno : (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) with
          | true => rfl
          | false =>
            have hc2 : ¬ (((peerSyns inc.proto).any (fun o => !o.tsValues.isEmpty) &&
                (ourSyns inc.proto).any (fun o => !o.tsValues.isEmpty)) = true) := by
              rw [hno, Bool.and_false]; exact Bool.false_ne_true
            rw [ite_eq_left hcross, ite_eq_right hc2, ite_eq_left hset, hts_ok] at h3
            cases h3
      right
      refine ⟨hcross, ?_⟩
      obtain ⟨s, hs, hsts⟩ := List.any_eq_true.mp hoursTs
      have hsts' : (!s.tsValues.isEmpty) = true := hsts
      apply List.any_eq_true.mpr
      refine ⟨s, hs, ?_⟩
      show (s.isInitialSyn && !s.tsValues.isEmpty) = true
      have hsyn_s : s.isSyn = true := by
        unfold ourSyns at hs; exact (List.mem_filter.mp hs).2
      have hnsa := hnoSA s hs
      unfold Segment.isSyn at hsyn_s
      unfold Segment.isSynAck at hnsa
      rw [hsyn_s, Bool.true_and] at hnsa
      rw [hsts', Bool.and_true]
      simp [Segment.isInitialSyn, hsyn_s, hnsa]

end TcpLayerTopEmitSendHTsFill
