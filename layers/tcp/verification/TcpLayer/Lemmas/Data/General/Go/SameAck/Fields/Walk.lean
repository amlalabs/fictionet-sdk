import TcpLayer.Lemmas.Data.General.Go.SameAck.React
import TcpLayer.Lemmas.Handshake.Tick.Trace
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
/-! # TcpLayerTopDataGeneralGoSameAckFields: the ACK check's ECN state and retransmission timer (EcnKeep through the same-ACK walk) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

/-! ## The ACK check's ECN state and retransmission timer -/

section Walk

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A step that keeps the ECN state, the retransmission timer and the agreement. -/
def EcnKeep (x d : conn.Conn B E) : Prop :=
  d.ecn = x.ecn ∧ d.timers.retransmit = x.timers.retransmit ∧ d.agreed = x.agreed

theorem EcnKeep.trans {x y z : conn.Conn B E} (h1 : EcnKeep x y) (h2 : EcnKeep y z) :
    EcnKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem EcnKeep.refl (x : conn.Conn B E) : EcnKeep x x := ⟨rfl, rfl, rfl⟩

/-- The SACK entry into fast recovery (RFC 6675 section 5) as a window
reduction under ECN (RFC 3168 section 6.1.2): the retransmission timer and the
agreement are kept, the ECN state takes the entry's marker
(`TcpLayerArrive.sackEntryEcn`: with ECN on, CWR owed and `reduced_until` at
SND.MAX), and the row moves from no recovery to fast recovery. -/
def EcnEntry (x d : conn.Conn B E) : Prop :=
  d.ecn = TcpLayerArrive.sackEntryEcn x.agreed.ecn x.ecn x.send.max ∧
  d.timers.retransmit = x.timers.retransmit ∧ d.agreed = x.agreed ∧
  x.congestion.recovery = .None ∧ d.congestion.recovery = .Fast

theorem EcnEntry.keep {x y z : conn.Conn B E} (h1 : EcnEntry x y) (h2 : EcnKeep y z)
    (hr : z.congestion.recovery = y.congestion.recovery) : EcnEntry x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2.1, h1.2.2.2.1, hr.trans h1.2.2.2.2⟩

theorem refresh_cold_mask_congestion {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    d.incarnation.congestion = x.incarnation.congestion := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]

theorem refresh_cold_mask_ecn {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : EcnKeep x d := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem sack_recovery_ecn {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) : EcnKeep x d := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h
        · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem init_recovery_budget_ecn {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) :
    EcnKeep x d ∧ d.send.max = x.send.max := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, fin_len⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem init_recovery_budget_congestion {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) :
    d.incarnation.congestion = x.incarnation.congestion := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, fin_len⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]

theorem update_window_scaled_ecn {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) : EcnKeep x d := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩)

theorem zwp_acked_ecn {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : EcnKeep x d := by
  obtain ⟨_, hrun, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h, fields]; exact ⟨rfl, rfl, rfl⟩

theorem take_window_ecn {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) : EcnKeep x d := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_ecn hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨b1, b2, b3⟩ := zwp_acked_ecn h
      exact ⟨b1.trans a1.1, b2.trans a1.2.1, b3.trans a1.2.2⟩
    · rw [← ok_inj h]; exact ⟨a1.1, a1.2.1, a1.2.2⟩
  · rw [← ok_inj h]; exact ⟨a1.1, a1.2.1, a1.2.2⟩

/-- `duplicate` keeps the retransmission timer, the timer hold, `ece_owed`
and the agreement; it sets `cwr_owed` and `reduced_until = SND.MAX` only when
it starts fast retransmit with ECN on (RFC 3168 section 6.1.2), and keeps
the whole ECN state when it does not. -/
theorem duplicate_ecn {x d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : x.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece newSack = ok d) :
    d.timers.retransmit = x.timers.retransmit ∧ d.ecn.timer_hold = x.ecn.timer_hold ∧
    d.ecn.ece_owed = x.ecn.ece_owed ∧ d.ecn.enabled = x.ecn.enabled ∧ d.agreed = x.agreed ∧
    ((x.has_rx_ack_window = true → x.last_rx_ack_window = window →
        ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard x.congestion x.send.una) → d.ecn = x.ecn) ∧
    (x.has_rx_ack_window = true → x.last_rx_ack_window = window →
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard x.congestion x.send.una →
      (x.agreed.ecn = .On → d.ecn.cwr_owed = true ∧ d.ecn.reduced_until = x.send.max) ∧
      (x.agreed.ecn = .Off → d.ecn = x.ecn)) := by
  let fast := match x.incarnation.congestion.recovery with | .Fast => true | _ => false
  have recoveryCase :
      (match x.incarnation.congestion.recovery with
       | .None => ok (congestion.Recovery.None, false)
       | .Fast => ok (congestion.Recovery.Fast, true)
       | .Timeout => ok (congestion.Recovery.Timeout, false)) =
        ok (x.incarnation.congestion.recovery, fast) := by
    unfold fast
    cases x.incarnation.congestion.recovery <;> rfl
  unfold arrive.Conn.duplicate at h
  have h := (congrArg (fun y => Std.bind y _) recoveryCase).symm.trans h
  simp only [bind_ok, uncurry_apply_pair] at h
  have unchanged :
      { x with incarnation.congestion.recovery := x.incarnation.congestion.recovery } = x := rfl
  rw [unchanged] at h
  obtain ⟨rounded, roundRun, h⟩ := bind_ok_inv h
  obtain ⟨count, rfl⟩ : ∃ count, rounded = { x with incarnation.send_cold.ep_seg_sent := count } := by
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at roundRun
      exact ⟨x.incarnation.send_cold.ep_seg_sent, (ok_inj roundRun).symm⟩
    · simp only [hf, ↓reduceIte] at roundRun
      exact TcpLayerArrive.ep_round_check_result iR iM eR eM x rounded false roundRun
  by_cases hw : ((¬ x.incarnation.has_rx_ack_window) ||
      (x.incarnation.last_rx_ack_window != window)) = true
  · -- the window moved: only the SACK answer runs
    change (if ((¬ x.incarnation.has_rx_ack_window) ||
        (x.incarnation.last_rx_ack_window != window)) = true then _ else _) = _ at h
    simp only [hw, ↓reduceIte] at h
    have hk : EcnKeep x d := by
      obtain ⟨⟨r2, b2⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · have k := sack_recovery_ecn h; exact k
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨k2, by rw [k1], by rw [k1], by rw [k1], k3, fun _ => k1, fun hs hl _ => ?_⟩
    change x.incarnation.has_rx_ack_window = true at hs
    change x.incarnation.last_rx_ack_window = window at hl
    simp [hs, hl] at hw
  change (if ((¬ x.incarnation.has_rx_ack_window) ||
      (x.incarnation.last_rx_ack_window != window)) = true then _ else _) = _ at h
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
  have hhas : x.has_rx_ack_window = true := by
    cases hh : x.incarnation.has_rx_ack_window
    · simp [hh] at hw
    · exact hh
  have hlast : x.last_rx_ack_window = window := by
    by_contra hne
    apply hw
    change ¬ x.incarnation.last_rx_ack_window = window at hne
    simp [hne]
  obtain ⟨flight, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨r, wasFast⟩, hr, h⟩ := bind_ok_inv h
  have hrec : r = x.congestion.recovery :=
    (Prod.mk.inj (ok_inj (recoveryCase.symm.trans hr))).1.symm
  subst hrec
  obtain ⟨⟨sc, lossFlight⟩, hsc, h⟩ := bind_ok_inv h
  have hscv : sc = { x.incarnation.send_cold with ep_seg_sent := count } := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      exact (Prod.mk.inj (ok_inj hsc)).1.symm
    · exact (Prod.mk.inj (ok_inj hsc)).1.symm
  subst hscv
  obtain ⟨⟨cA, ccA, res⟩, hA, h⟩ := bind_ok_inv h
  have hcg : ({ x.congestion with recovery := x.congestion.recovery } : congestion.Congestion) =
      x.congestion := rfl
  -- the algorithm answers fast retransmit exactly on `DupFirstGuard`
  have hfirst : res = conn.Resend.First ↔
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard x.congestion x.send.una := by
    cases halg : x.settings.algorithm <;> rw [halg] at hA
    · obtain ⟨⟨c2, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have h2' : congestion.duplicate_ack x.congestion lossFlight x.send.una x.send.max =
          ok (c2, r1) := h2
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e4⟩ := e
      obtain ⟨c2', r1', hrun, -, -, -, -, -, hf, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec x.congestion lossFlight
          x.send.una x.send.max hmss
      rw [hrun] at h2'
      obtain ⟨-, h2b⟩ := Prod.mk.inj (ok_inj h2')
      rw [← e4, ← h2b]; exact hf
    · obtain ⟨⟨c2, cb, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have h2' : congestion.cubic_duplicate_ack x.congestion x.cc.cubic lossFlight x.send.una
          x.send.max = ok (c2, cb, r1) := h2
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e4⟩ := e
      obtain ⟨c2', cb', r1', hrun, -, -, -, -, -, hf, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec x.congestion x.cc.cubic
          lossFlight x.send.una x.send.max hmss
      rw [hrun] at h2'
      have e' := ok_inj h2'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨-, -, h2c⟩ := e'
      rw [← e4, ← h2c]; exact hf
  -- the ECN-Echo minimum
  obtain ⟨cE, -, h⟩ := bind_ok_inv h
  -- Limited Transmit's credit
  obtain ⟨self2, grantRun, h⟩ := bind_ok_inv h
  have h2 : EcnKeep x self2 ∧ self2.send.max = x.send.max := by
    split at grantRun
    · unfold conn.Conn.end_limited_credit at grantRun
      rw [← ok_inj grantRun]
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    · obtain ⟨⟨sk, bk⟩, hsk, grantRun⟩ := bind_ok_inv grantRun
      have hskv : sk = x.incarnation.agreed.sack := by
        cases hk : x.incarnation.agreed.sack <;> rw [hk] at hsk <;>
          exact (Prod.mk.inj (ok_inj hsk)).1.symm
      subst hskv
      obtain ⟨_, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨⟨_, s1, _⟩, hmc, grantRun⟩ := bind_ok_inv grantRun
      have hs1 : s1 = x.incarnation.agreed.sack := by
        split at hmc
        · obtain ⟨_, _, hmc⟩ := bind_ok_inv hmc
          obtain ⟨_, _, hmc⟩ := bind_ok_inv hmc
          have e := ok_inj hmc
          simp only [Prod.mk.injEq] at e
          exact e.2.1.symm
        · obtain ⟨_, _, hmc⟩ := bind_ok_inv hmc
          obtain ⟨_, _, hmc⟩ := bind_ok_inv hmc
          have e := ok_inj hmc
          simp only [Prod.mk.injEq] at e
          exact e.2.1.symm
      subst hs1
      simp only [uncurry_apply_pair] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨⟨h2e, h2r, h2a⟩, h2m⟩ := h2
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  -- the row after the fast retransmit step, before the SACK repair
  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
  have h1 : self1.timers.retransmit = x.timers.retransmit ∧
      self1.ecn.timer_hold = x.ecn.timer_hold ∧ self1.ecn.ece_owed = x.ecn.ece_owed ∧
      self1.ecn.enabled = x.ecn.enabled ∧ self1.agreed = x.agreed ∧
      (res ≠ conn.Resend.First → self1.ecn = x.ecn) ∧
      (res = conn.Resend.First →
        (x.agreed.ecn = .On → self1.ecn.cwr_owed = true ∧ self1.ecn.reduced_until = x.send.max) ∧
        (x.agreed.ecn = .Off → self1.ecn = x.ecn)) := by
    split at hs1
    · rename_i hbt
      have hF : res = conn.Resend.First := by
        cases res with
        | No => have := ok_inj hb; subst this; cases hbt
        | First => rfl
        | Lost => have := ok_inj hb; subst this; cases hbt
      obtain ⟨cleared, clearRun, hs1⟩ := bind_ok_inv hs1
      have clearKeep : EcnKeep self2 cleared ∧ cleared.send.max = self2.send.max := by
        unfold conn.Conn.clear_limited_transmit at clearRun
        simp only [lift, bind_ok] at clearRun
        split at clearRun <;> rw [← ok_inj clearRun] <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      obtain ⟨s4, hs4, hs1⟩ := bind_ok_inv hs1
      have hB4 : EcnKeep cleared s4 ∧ s4.send.max = cleared.send.max := by
        split at hs4
        · rw [← ok_inj hs4]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        · have k := init_recovery_budget_ecn hs4; exact k
      obtain ⟨s5, hs5, hs1⟩ := bind_ok_inv hs1
      have hB5 : EcnKeep s4 s5 ∧ s5.send.max = s4.send.max := by
        split at hs5
        · rw [← ok_inj hs5]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        · unfold arrive.Conn.cap_successive_loss at hs5
          split at hs5
          · rw [← ok_inj hs5]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
          · iterate 6 (obtain ⟨_, _, hs5⟩ := bind_ok_inv hs5)
            rw [← ok_inj hs5]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      obtain ⟨s6, hs6, hs1⟩ := bind_ok_inv hs1
      have hB6 : EcnKeep s5 s6 ∧ s6.send.max = s5.send.max := by
        split at hs6
        · iterate 3 (obtain ⟨_, _, hs6⟩ := bind_ok_inv hs6)
          rw [← ok_inj hs6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        · rw [← ok_inj hs6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      have hB : EcnKeep x s6 ∧ s6.send.max = x.send.max :=
        ⟨EcnKeep.trans (⟨h2e, h2r, h2a⟩ : EcnKeep x self2)
            (clearKeep.1.trans (hB4.1.trans (hB5.1.trans hB6.1))),
          hB6.2.trans (hB5.2.trans (hB4.2.trans (clearKeep.2.trans h2m)))⟩
      obtain ⟨⟨hBe, hBr, hBa⟩, hBm⟩ := hB
      obtain ⟨⟨e, b1'⟩, he, hs1⟩ := bind_ok_inv hs1
      have hee : e = s6.agreed.ecn ∧ (b1' = true ↔ s6.agreed.ecn = .On) := by
        cases hk : s6.agreed.ecn <;> rw [hk] at he <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he) <;> simp
      obtain ⟨⟨s', es⟩, hes, hs1⟩ := bind_ok_inv hs1
      obtain ⟨k1, k2, k3⟩ := refresh_cold_mask_ecn (iR := iR) (iM := iM) (eR := eR) (eM := eM) hs1
      rw [k1, k2, k3]
      rw [hee.1]
      have hesv : (b1' = true → es = { s6.ecn with cwr_owed := true, reduced_until := s6.send.max }) ∧
          (b1' = false → es = s6.ecn) := by
        split at hes
        · rename_i hb1
          exact ⟨fun _ => (Prod.mk.inj (ok_inj hes)).2.symm, fun hf => by rw [hf] at hb1; cases hb1⟩
        · rename_i hb1
          refine ⟨fun ht => by rw [ht] at hb1; exact absurd rfl hb1, fun _ => ?_⟩
          exact (Prod.mk.inj (ok_inj hes)).2.symm
      have hagr : ({ s6.agreed with ecn := s6.agreed.ecn } : conn.Agreed) = x.agreed := by
        rw [hBa]
      refine ⟨hBr, ?_, ?_, ?_, hagr, fun hn => absurd hF hn, fun _ => ⟨fun hon => ?_, fun hoff => ?_⟩⟩
      · cases hb1 : b1'
        · rw [hesv.2 hb1, hBe]
        · rw [hesv.1 hb1, hBe]
      · cases hb1 : b1'
        · rw [hesv.2 hb1, hBe]
        · rw [hesv.1 hb1, hBe]
      · cases hb1 : b1'
        · rw [hesv.2 hb1, hBe]
        · rw [hesv.1 hb1, hBe]
      · have hb1 : b1' = true := hee.2.mpr (by rw [hBa]; exact hon)
        rw [hesv.1 hb1, hBm]
        exact ⟨rfl, rfl⟩
      · have hb1 : b1' = false := by
          cases hk : b1'
          · rfl
          · have := hee.2.mp hk; rw [hBa, hoff] at this; cases this
        rw [hesv.2 hb1, hBe]
    · rename_i hbf
      have hnF : res ≠ conn.Resend.First := by
        intro hF; subst hF; have := ok_inj hb; subst this; exact hbf rfl
      rw [← ok_inj hs1]
      exact ⟨h2r, by rw [h2e], by rw [h2e], by rw [h2e], h2a, fun _ => h2e, fun hF => absurd hF hnF⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  -- the SACK repair keeps it
  have hk : EcnKeep self1 d := by
    obtain ⟨⟨r1, b1⟩, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨r2, b2⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · have k := sack_recovery_ecn h; exact k
    · rw [← ok_inj h]; exact EcnKeep.refl _
  obtain ⟨k1, k2, k3⟩ := hk
  refine ⟨k2.trans g1, by rw [k1]; exact g2, by rw [k1]; exact g3, by rw [k1]; exact g4,
    k3.trans g5, fun hq => ?_, fun _ _ hg => ?_⟩
  · rw [k1]; exact g6 (fun hF => hq hhas hlast (hfirst.mp hF))
  · rw [k1]; exact g7 (hfirst.mpr hg)

#print axioms duplicate_ecn

/-- `after_ack` on an ESTABLISHED row returns the row unchanged. -/
theorem after_ack_established {x d : conn.Conn B E} {st : arrive.Step}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) (hst : x.state = .Established) :
    d = x := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨-, -, -, other⟩ := hfa hf
    exact (other (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)).2
  · exact (hnot hf).2

/-- `after_ack` returning `.Go` keeps the ECN state, the retransmission timer and
the agreement, unless a CLOSING row enters TIME-WAIT (its timers are cleared);
the LAST-ACK close returns `.Drop`. -/
theorem after_ack_go_ecn {x d : conn.Conn B E}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    EcnKeep x d ∨ (x.state = .Closing ∧ d.state = .TimeWait) := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨hstep, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, closing, lastAck, other⟩ := hfa hf
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.incarnation.idle with
      | Off => rw [off idle]; exact Or.inl ⟨rfl, rfl, rfl⟩
      | On =>
        obtain ⟨_, _, rfl, _, _⟩ := on idle
        exact Or.inl ⟨rfl, rfl, rfl⟩
    · by_cases isClosing : x.state = .Closing
      · obtain ⟨_, _, rfl, _⟩ := closing isClosing
        exact Or.inr ⟨isClosing, rfl⟩
      · by_cases isLastAck : x.state = .LastAck
        · have hdrop := (lastAck isLastAck).1
          rw [hstep] at hdrop
          cases hdrop
        · rw [(other isFinWait isClosing isLastAck).2]
          exact Or.inl (EcnKeep.refl _)
  · rw [(hnot hf).2]
    exact Or.inl (EcnKeep.refl _)

/-- The SACK entry into fast recovery keeps the state, and either keeps the row
(no entry), or enters
(`EcnEntry`): a row with no recovery moves to fast recovery and, with ECN on,
owes CWR with `reduced_until` at SND.MAX (RFC 3168 section 6.1.2). -/
theorem enter_sack_recovery_ecn {x d : conn.Conn B E} {ece : Bool}
    {ended : Bool} (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) :
    (d = x ∨ EcnEntry x d) ∧ d.state = x.state := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i hb
    have hnone : x.incarnation.congestion.recovery = .None := by
      revert hrb
      cases x.incarnation.congestion.recovery <;> intro hrb
      · rfl
      all_goals
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        cases hb
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨Or.inl rfl, rfl⟩
    split at h
    · rw [← ok_inj h]; exact ⟨Or.inl rfl, rfl⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨Or.inl rfl, rfl⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
    have k1 : EcnKeep x s1 ∧ s1.state = x.state := by
      unfold arrive.Conn.cap_successive_loss at hs1
      split at hs1
      · rw [← ok_inj hs1]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · iterate 6 (obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1)
        rw [← ok_inj hs1]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    have k2 : EcnKeep s1 s2 ∧ s2.state = s1.state := by
      split at hs2
      · obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
        rw [← ok_inj hs2]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · rw [← ok_inj hs2]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
    have k3 : EcnKeep s2 s3 ∧ s3.state = s2.state := by
      unfold conn.Conn.clear_limited_transmit at hs3
      simp only [lift, bind_ok] at hs3
      split at hs3 <;> rw [← ok_inj hs3] <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
    have k4 := (init_recovery_budget_ecn hs4).1
    have c4 := init_recovery_budget_congestion hs4
    have s4st := (TcpLayerArrive.init_recovery_budget_frame iR iM eR eM _ _ _ _ _ hs4).2.1
    replace h :=
      (TcpLayerArrive.sack_entry_refresh iR iM eR eM s4 x.incarnation.send.max x.incarnation.send.una).symm.trans h
    have k5 := refresh_cold_mask_ecn (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
    have c5 := refresh_cold_mask_congestion (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
    have s5st := (TcpLayerArrive.refresh_cold_mask_frame iR iM eR eM _ _ h).2.1
    have k03 : EcnKeep x s4 :=
      k1.1.trans (k2.1.trans (k3.1.trans (EcnKeep.trans ⟨rfl, rfl, rfl⟩ k4)))
    have qa : s4.incarnation.agreed = x.incarnation.agreed := k03.2.2
    have qe : s4.incarnation.ecn = x.incarnation.ecn := k03.1
    refine ⟨Or.inr ⟨k5.1.trans ?_, k5.2.1.trans k03.2.1, k5.2.2.trans k03.2.2, hnone, ?_⟩,
      s5st.trans (s4st.trans (k3.2.trans (k2.2.trans k1.2)))⟩
    · change TcpLayerArrive.sackEntryEcn s4.incarnation.agreed.ecn s4.incarnation.ecn
          x.incarnation.send.max =
        TcpLayerArrive.sackEntryEcn x.incarnation.agreed.ecn x.incarnation.ecn
          x.incarnation.send.max
      rw [qa, qe]
    · show d.incarnation.congestion.recovery = .Fast
      rw [c5]
      show s4.incarnation.congestion.recovery = .Fast
      rw [c4]
  · rw [← ok_inj h]; exact ⟨Or.inl rfl, rfl⟩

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
      (c2.congestion = self3.congestion ∨ ∃ (e ended : Bool) (d : conn.Conn B E),
        arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended = ok d ∧ e = ece ∧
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
    unfold arrive.Conn.arrive_ack_with at hgo
    rw [hlift, bind_ok] at hgo
    obtain ⟨low, -, hgo⟩ := bind_ok_inv hgo
    split at hgo
    · cases (Prod.mk.inj (ok_inj hgo)).1
    -- the state match: not SYN-RECEIVED, so the row keeps its own state
    rw [h] at hgo
    simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.false_or, hna, decide_false, Bool.and_false] at hgo
    rw [← h] at hgo
    have hc : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
    rw [hc] at hgo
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
      · obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
        obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
          TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
            ({ c with
                incarnation.state := c.incarnation.state,
                incarnation.agreed := { c.agreed with sack := c.agreed.sack },
                incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
            sack sack_len _ hsacked hlim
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
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at hb3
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
            ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl⟩,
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
    simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTopCloseArriveSpec.arrive_has_spec,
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
        (c2.congestion = self3.congestion ∨ ∃ (e ended : Bool) (d : conn.Conn B E),
          arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended = ok d ∧
          e = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) ∧ c2.congestion = d.congestion) := by
      obtain ⟨self9, h9, hgo⟩ := bind_ok_inv hgo
      have e9c : self9 = self3 ∨ ∃ (e ended : Bool),
          arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended = ok self9 ∧
          e = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) := by
        split at h9
        · split at h9
          · split at h9
            · exact Or.inr ⟨_, _, h9, rfl⟩
            · exact Or.inl (ok_inj h9).symm
          · exact Or.inl (ok_inj h9).symm
        · exact Or.inl (ok_inj h9).symm
      have e9 : (self9 = self3 ∨ EcnEntry self3 self9) ∧ self9.state = self3.state := by
        split at h9
        · split at h9
          · split at h9
            · exact enter_sack_recovery_ecn h9
            · rw [← ok_inj h9]; exact ⟨Or.inl rfl, rfl⟩
          · rw [← ok_inj h9]; exact ⟨Or.inl rfl, rfl⟩
        · rw [← ok_inj h9]; exact ⟨Or.inl rfl, rfl⟩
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
      have hcc : c2.congestion = self3.congestion ∨ ∃ (e ended : Bool) (d : conn.Conn B E),
          arrive.Conn.enter_sack_recovery iR iM eR eM self3 e ended = ok d ∧
          e = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) ∧ c2.congestion = d.congestion := by
        rcases e9c with k | ⟨e, ended, he, hee⟩
        · exact Or.inl (rcc.trans (congrArg (·.congestion) k))
        · exact Or.inr ⟨e, ended, self9, he, hee, rcc⟩
      rcases after_ack_go_ecn hgo with hk | ⟨hcl, htw⟩
      · have k96 : EcnKeep self9 c2 := ((e4.trans e5).trans e6.1).trans hk
        rcases e9.1 with k | k
        · exact ⟨Or.inl (Or.inl ⟨k ▸ k96, rcc.trans (congrArg (·.congestion) k)⟩),
            fun _ hne => absurd (rc.trans (congrArg (·.congestion.recovery) k)) hne, hcc⟩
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

open TcpLayerTopCloseArriveAckSpec (handle_ece_hold EcnHoldSource)

/-- An ECE receive creates a saturated pacing timer only from a bounded
allocation, or retains an existing saturated hold. -/
theorem handle_ece_hold_clock {x d : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (wellFormed : CongestionWf x.congestion x.cc.cubic)
    (rtoBound : x.rtt.rto.val ≤ 60000) {beforeClock afterClock : U64}
    (prior : EcnHoldClock x beforeClock)
    (clockMono : beforeClock.val ≤ afterClock.val)
    (rowClock : x.now.val ≤ afterClock.val) : EcnHoldClock d afterClock := by
  have state : d.state = x.state := by
    obtain ⟨_, _, _, _, _, chosen, _⟩ :=
      TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM x wellFormed
    rw [run] at chosen
    obtain rfl := ok_inj chosen
    rfl
  intro four live held far
  rcases TcpLayerTopCloseArriveAckSpec.handle_ece_hold_source run wellFormed held far with
    ⟨oldHeld, oldFar⟩ | allocated
  · exact (prior (state ▸ four) (state ▸ live) oldHeld oldFar).trans clockMono
  · exact (TcpLayerTopDataGeneralGo.rto_deadline_near_max rtoBound allocated).trans rowClock

#print axioms handle_ece_hold

end Walk

end TcpLayerTopDataGeneralGoSameAckFields
