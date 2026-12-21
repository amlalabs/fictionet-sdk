import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has

import TcpLayer.Effect.Arrive.ArriveAckWith
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

section Walk

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The ACK check on an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT,
CLOSING or LAST-ACK row whose SEG.ACK (lifted to `a`) does not pass SND.UNA
(the same ACK or an old one), split at `handle_ece` and `duplicate`, for the ECN state and the
retransmission timer: `self1` is the row after the SACK step (ECN state,
timers, congestion state, SND.UNA, SND.MAX, clock, RTT state and agreed ECN
of `c`), `self2` is `handle_ece`'s row when ECN is on and the segment carries
ECN-Echo and `self1` otherwise, `self3` is `duplicate`'s row on a segment it
handles (only at `a = SND.UNA`) and `self2` otherwise, and the returned row
keeps `self3`'s ECN state, retransmission timer and agreement, unless a
CLOSING row enters TIME-WAIT (`after_ack_go_ecn`). Read from the translated
`arrive_ack_with`. -/
theorem same_ack_ecn_walk (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val) :
    ∃ (self1 self2 self3 : conn.Conn B E) (ece newSack : Bool),
      self1.ecn = c.ecn ∧ self1.timers = c.timers ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧
        self1.send.fin = c.send.fin ∧ self1.now = c.now ∧
      self1.rtt = c.rtt ∧ (self1.agreed.ecn = c.agreed.ecn ∧ self1.send.iss = c.send.iss) ∧
      (ecnOn c && ((seg.flags &&& arrive.ECE) != 0#u8)) = ece ∧
      (ece = true → arrive.Conn.handle_ece iR iM eR eM self1 = ok self2) ∧
      (ece = false → self2 = self1) ∧
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      self2.send.una = c.send.una ∧ self2.send.max = c.send.max ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧ self2.agreed.ecn = c.agreed.ecn ∧
      (a = c.send.una → (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val) →
        arrive.Conn.duplicate iR iM eR eM self2 seg.window ece newSack = ok self3) ∧
      ((a = c.send.una → ¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val)) → self3 = self2) ∧
      (((EcnKeep self3 c2 ∧ c2.congestion = self3.congestion) ∨ EcnEntry self3 c2) ∨
        (c.state = .Closing ∧ c2.state = .TimeWait)) ∧
      (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ self2.timers.retransmit.val) ∧
      (c2.state ≠ .TimeWait → c2.congestion.recovery ≠ self3.congestion.recovery →
        EcnEntry self3 c2) ∧
      self1.cc = c.cc ∧ self1.settings = c.settings ∧
      (c2.congestion = self3.congestion ∨ ∃ (e ended ns : Bool) (d : conn.Conn B E),
        arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended ns = ok d ∧ e = ece ∧
        c2.congestion = d.congestion) := by
  have hopen' : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 ∨ c.incarnation.state = .CloseWait ∨
      c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck := hopen
  -- SEG.ACK does not pass SND.UNA
  have hna : ¬ (c.incarnation.send.una < a) := fun h =>
    absurd (show c.send.una.val < a.val from h) (Nat.not_lt.mpr hle)
  have hna2 : ¬ (c.send.una < a) := hna
  -- one run of the proof per state; each reduces the state matches the same way
  rcases hopen' with h | h | h | h | h | h
  all_goals
    have hgo := (TcpEffect.accept_of_go_not_due iR iM eR eM hgo hlift (fun due => hna due.2)).1
    unfold arrive.Conn.accept_ack at hgo
    obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
    -- the TIME-WAIT match: not TIME-WAIT
    rw [h] at hgo
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
    rw [← h] at hgo
    obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
    have hs1e : s1 = c.agreed.sack := by
      cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
    subst hs1e
    obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
    simp only [uncurry_apply_pair] at hgo
    have hself1 : self1.ecn = c.ecn ∧ self1.timers = c.timers ∧ self1.congestion = c.congestion ∧
        self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧
        self1.send.fin = c.send.fin ∧ self1.now = c.now ∧
        self1.rtt = c.rtt ∧ self1.agreed.ecn = c.agreed.ecn ∧ self1.cc = c.cc ∧
        self1.state = c.state ∧ self1.has_rx_ack_window = c.has_rx_ack_window ∧
        self1.last_rx_ack_window = c.last_rx_ack_window ∧ self1.send.iss = c.send.iss ∧
        self1.settings = c.settings := by
      split at h1
      · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := bind_ok_inv h1
        have hr0e : r0 = c.congestion.recovery := by
          cases hk : c.congestion.recovery <;> rw [hk] at hr0 <;> exact (Prod.mk.inj (ok_inj hr0)).1.symm
        subst hr0e
        simp only [uncurry_apply_pair] at h1
        obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
        obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
          TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
            ({ c with
                incarnation.state := c.incarnation.state,
                incarnation.agreed := { c.agreed with sack := c.agreed.sack },
                incarnation.send := { c.send with max_window := mw },
                incarnation.congestion := { c.congestion with recovery := c.congestion.recovery },
                recovery_exit := none } : conn.Conn B E)
            sack sack_len _ a hsacked hlim
        rw [hrun] at hing
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨ecnKept, timersKept, congestionKept, unaKept, maxKept, finKept, clockKept,
      rttKept, agreementKept, controllerKept, stateKept, hasWindowKept, lastWindowKept, issKept,
      settingsKept⟩ := hself1
    obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
    have hee : e = self1.agreed.ecn ∧ (b2 = true ↔ self1.agreed.ecn = .On) := by
      cases hk : self1.agreed.ecn <;> rw [hk] at he <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he) <;> simp
    obtain ⟨hee1, hee2⟩ := hee
    subst hee1
    have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
        conn.Conn B E) = self1 := rfl
    obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
    rw [TcpLayerHas.has_eq] at hb3
    have hb3e := (ok_inj hb3).symm
    subst hb3e
    have hece : (ecnOn c && ((seg.flags &&& arrive.ECE) != 0#u8)) = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) := by
      congr 1
      cases hk : b2
      · cases hc' : c.agreed.ecn
        · simp [ecnOn, hc']
        · exfalso
          have := hee2.mpr (by rw [agreementKept, hc'])
          rw [hk] at this; cases this
      · have := hee2.mp hk
        rw [agreementKept] at this
        simp [ecnOn, this]
    obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
    rw [hs1eta] at h2
    have hwf1 : TcpLayerTopInv.CongestionWf self1.congestion self1.cc.cubic := by
      rw [congestionKept, controllerKept]; exact hwf
    have hself2 : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
        self2.send.una = c.send.una ∧ self2.send.max = c.send.max ∧ self2.state = c.state ∧
        self2.has_rx_ack_window = c.has_rx_ack_window ∧
        self2.last_rx_ack_window = c.last_rx_ack_window ∧ self2.agreed.ecn = c.agreed.ecn ∧
        self2.send.iss = c.send.iss ∧
        (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ self2.timers.retransmit.val) := by
      split at h2
      · obtain ⟨cm, tm, cg, ecn', cb, hrun, -, -, -, -, -, -, -, -, -, -, -, mono, hframe⟩ :=
          TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
        rw [hrun] at h2
        have hs2 := ok_inj h2
        subst hs2
        have h1c : self1.incarnation.congestion = c.congestion := congestionKept
        rw [h1c] at hframe
        refine ⟨hframe, unaKept, maxKept, stateKept,
          hasWindowKept, lastWindowKept, agreementKept, issKept, ?_⟩
        intro held
        have held1 : self1.incarnation.ecn.timer_hold = true := by
          change self1.ecn.timer_hold = true
          rw [ecnKept]; exact held
        have bound := mono (Or.inr held1)
        change self1.timers.retransmit.val ≤ tm.retransmit.val at bound
        rw [timersKept] at bound
        exact bound
      · rw [← ok_inj h2]
        refine ⟨(show self1.incarnation.congestion = c.congestion from congestionKept) ▸
            TcpLayerTopCloseArriveAckSpec.EceAckFrame.refl _,
          unaKept, maxKept, stateKept,
          hasWindowKept, lastWindowKept, agreementKept, issKept, ?_⟩
        intro _
        rw [timersKept]
    obtain ⟨hframe, huna, hmax, hst2, hhas, hlast, hagr2, hiss, heldMono⟩ := hself2
    have hcall : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = true →
        arrive.Conn.handle_ece iR iM eR eM self1 = ok self2 := by
      intro ht
      simpa only [ht, ↓reduceIte] using h2
    have hskip : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = false → self2 = self1 := by
      intro hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h2
      exact (ok_inj h2).symm
    obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
    have hnoadv : ((self2.send.una < a) && (a <= self2.send.max)) = false := by
      rw [huna]
      simp only [hna2, decide_false, Bool.false_and]
    rw [hnoadv] at h3
    simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerHas.has_eq,
      bind_ok] at h3
    have hst3 : self3.state = c.state := by
      split at h3
      · exact (TcpLayerArrive.duplicate_frame iR iM eR eM _ _ _ _ _ h3).2.1.trans hst2
      · rw [← ok_inj h3]; exact hst2
    -- the rest of the ACK check keeps the ECN state, the retransmission timer and the agreement,
    -- apart from the SACK entry's marker; without the entry the congestion state is as the row left it
    have hrest : (((EcnKeep self3 c2 ∧ c2.congestion = self3.congestion) ∨
        EcnEntry self3 c2) ∨ (c.state = .Closing ∧ c2.state = .TimeWait)) ∧
        (c2.state ≠ .TimeWait → c2.congestion.recovery ≠ self3.congestion.recovery →
          EcnEntry self3 c2) ∧
        (c2.congestion = self3.congestion ∨ ∃ (e ended ns : Bool) (d : conn.Conn B E),
          arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended ns = ok d ∧
          e = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) ∧ c2.congestion = d.congestion) := by
      obtain ⟨self9, h9, hgo⟩ := bind_ok_inv hgo
      have e9c : self9 = self3 ∨ ∃ (e ended ns : Bool),
          arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended ns = ok self9 ∧
          e = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) := by
        split at h9
        · split at h9
          · split at h9
            · exact Or.inr ⟨_, _, _, h9, rfl⟩
            · exact Or.inl (ok_inj h9).symm
          · exact Or.inl (ok_inj h9).symm
        · exact Or.inl (ok_inj h9).symm
      have e9 : ((EcnKeep self3 self9 ∧ self9.congestion = self3.congestion) ∨ EcnEntry self3 self9) ∧ self9.state = self3.state := by
        split at h9
        · split at h9
          · split at h9
            · exact enter_sack_recovery_ecn h9
            · rw [← ok_inj h9]; exact ⟨Or.inl ⟨EcnKeep.refl _, rfl⟩, rfl⟩
          · rw [← ok_inj h9]; exact ⟨Or.inl ⟨EcnKeep.refl _, rfl⟩, rfl⟩
        · rw [← ok_inj h9]; exact ⟨Or.inl ⟨EcnKeep.refl _, rfl⟩, rfl⟩
      have hst9 : self9.state = c.state := e9.2.trans hst3
      obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
      have s4 : self4.state = c.state := by
        split at h4
        · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
          exact (TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1.trans hst9
        · rw [← ok_inj h4]; exact hst9
      have e4 : EcnKeep self9 self4 := by
        split at h4
        · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
          obtain ⟨a1, a2, a3⟩ := take_window_ecn h4
          exact ⟨a1, a2, a3⟩
        · rw [← ok_inj h4]; exact ⟨rfl, rfl, rfl⟩
      have c4 : self4.congestion = self9.congestion := by
        split at h4
        · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
          exact (TcpLayerTopDataGeneralGoReactCong.take_window_cong h4).1
        · rw [← ok_inj h4]
      obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
      have e5 : EcnKeep self4 self5 := by
        split at h5
        · exact zwp_acked_ecn h5
        · rw [← ok_inj h5]; exact EcnKeep.refl _
      have c5 : self5.congestion = self4.congestion := by
        split at h5
        · exact (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong h5).1
        · rw [← ok_inj h5]
      obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
      obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
      have e6 : EcnKeep self5 self6 ∧ self6.state = self5.state ∧
          self6.congestion = self5.congestion := by
        split at h6
        · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
          rw [hrun] at h6
          rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
        · rw [← ok_inj h6]; exact ⟨EcnKeep.refl _, rfl, rfl⟩
      have s5 : self5.state = c.state := by
        split at h5
        · exact (TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1.trans s4
        · rw [← ok_inj h5]; exact s4
      have rcc : c2.congestion = self9.congestion := by
        rw [(TcpLayerTopDataGeneralGoReactCong.after_ack_cong hgo).1, e6.2.2, c5, c4]
      have rc : c2.congestion.recovery = self9.congestion.recovery :=
        congrArg congestion.Congestion.recovery rcc
      have hcc : c2.congestion = self3.congestion ∨ ∃ (e ended ns : Bool) (d : conn.Conn B E),
          arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended ns = ok d ∧
          e = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) ∧ c2.congestion = d.congestion := by
        rcases e9c with k | ⟨e, ended, ns, he, hee⟩
        · exact Or.inl (rcc.trans (congrArg (·.congestion) k))
        · exact Or.inr ⟨e, ended, ns, self9, he, hee, rcc⟩
      rcases after_ack_go_ecn hgo with hk | ⟨hcl, htw⟩
      · have k96 : EcnKeep self9 c2 := ((e4.trans e5).trans e6.1).trans hk
        rcases e9.1 with ⟨k, hc9⟩ | k
        · exact ⟨Or.inl (Or.inl ⟨k.trans k96, rcc.trans hc9⟩),
            fun _ hne => absurd (rc.trans (congrArg (·.recovery) hc9)) hne, hcc⟩
        · exact ⟨Or.inl (Or.inr (k.keep k96 rc)), fun _ _ => k.keep k96 rc, hcc⟩
      · exact ⟨Or.inr ⟨(e6.2.1.trans s5).symm.trans hcl, htw⟩, fun hntw => absurd htw hntw, hcc⟩
    rw [hece]
    by_cases hd : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)) = true
    · simp only [hd, ↓reduceIte] at h3
      refine ⟨self1, self2, self3, _, newSack, ecnKept, timersKept, congestionKept, unaKept,
        maxKept, finKept, clockKept, rttKept,
        ⟨agreementKept, issKept⟩, rfl,
        hcall, hskip, hframe, huna, hmax, hhas, hlast, hagr2, fun _ _ => h3, fun hA => ?_, hrest.1, heldMono,
        hrest.2.1, controllerKept, settingsKept, hrest.2.2⟩
      exfalso
      have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
      apply hA (hdv.1.1.1.1.trans huna)
      refine ⟨hdv.1.1.1.2, ?_, ?_, ?_⟩
      · cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
        · rfl
        · simp [hx] at hd
      · have := hdv.1.2; rw [hmax, huna] at this; exact this
      · have := hdv.2; rw [hiss, huna] at this; exact this
    · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h3
      have h3e := ok_inj h3
      refine ⟨self1, self2, self3, _, newSack, ecnKept, timersKept, congestionKept, unaKept,
        maxKept, finKept, clockKept, rttKept,
        ⟨agreementKept, issKept⟩, rfl,
        hcall, hskip, hframe, huna, hmax, hhas, hlast, hagr2, fun ha hA => ?_, fun _ => h3e.symm,
        hrest.1, heldMono, hrest.2.1, controllerKept, settingsKept, hrest.2.2⟩
      exfalso; apply hd
      obtain ⟨ht, hf, hfl, issued⟩ := hA
      simp only [Bool.and_eq_true, decide_eq_true_eq, huna, hmax, hiss, ht, hf, ha]
      exact ⟨⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩, issued⟩

#print axioms same_ack_ecn_walk

end Walk
end TcpLayerTopDataGeneralGoSameAckFields
