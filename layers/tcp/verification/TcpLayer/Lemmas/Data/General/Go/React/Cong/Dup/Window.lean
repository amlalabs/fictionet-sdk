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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.NewReno.CubicTimeoutNewrenoRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.EndLimitedCredit

/-! # TcpLayerTopDataGeneralGoReactCong: the duplicate ACK's frame with the window changed or the same, and the fast round -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

section DuplicateQuiet
open TcpLayerArrive (bind_ok_inv ok_inj)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `sack_recovery` changes only cwnd in the congestion state, and only lowers it. -/
theorem sack_recovery_congestion {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    d.congestion = { x.congestion with cwnd := d.congestion.cwnd } ∧
      d.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧ d.cc = x.cc ∧ RowFrame x d ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  obtain ⟨hw, heq⟩ := TcpLayerNewReno.sack_window_rfc _ _ _ _ hcg
  have hd : d.congestion = cg ∧ d.cc = x.cc ∧ RowFrame x d ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent := by
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          split at h
          · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [hd.1]
  exact ⟨heq, by rw [hw]; exact Nat.min_le_left _ _, hd.2.1, hd.2.2⟩

/-- A changed ACK window bypasses duplicate counting. During fast recovery it
still refreshes the recovery round and can reduce the SACK send window; cwnd falls only there,
in SACK loss recovery (`arrive.rs`: only `Fast` with `Repair::Sack` calls `sack_recovery`). -/
theorem duplicate_window_changed_frame {c d : conn.Conn B E} {window : U16}
    {ece newSack : Bool}
    (moved : c.incarnation.has_rx_ack_window = false ∨
      c.incarnation.last_rx_ack_window ≠ window)
    (run : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    (c.incarnation.congestion.recovery ≠ .Fast → d = c) ∧
    d.congestion = { c.congestion with cwnd := d.congestion.cwnd } ∧
    (d.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      (d.congestion.cwnd.val < c.congestion.cwnd.val → c.congestion.repair = .Sack)) ∧
    d.cc = c.cc ∧ RowFrame c d ∧
    RoundRepair c d := by
  let fast := match c.incarnation.congestion.recovery with | .Fast => true | _ => false
  have recoveryCase :
      (match c.incarnation.congestion.recovery with
       | .None => ok (congestion.Recovery.None, false)
       | .Fast => ok (congestion.Recovery.Fast, true)
       | .Timeout => ok (congestion.Recovery.Timeout, false)) =
        ok (c.incarnation.congestion.recovery, fast) := by
    unfold fast
    cases c.incarnation.congestion.recovery <;> rfl
  unfold arrive.Conn.duplicate at run
  have run := (congrArg (fun x => Std.bind x _) recoveryCase).symm.trans run
  simp only [bind_ok, uncurry_apply_pair] at run
  have same : { c with incarnation.congestion.recovery := c.incarnation.congestion.recovery } = c := rfl
  rw [same] at run
  obtain ⟨rounded, roundRun, run⟩ := bind_ok_inv run
  have roundFrame : ∃ count, rounded = { c with incarnation.send_cold.ep_seg_sent := count } ∧
      RoundRepair c rounded := by
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at roundRun
      exact ⟨c.incarnation.send_cold.ep_seg_sent, (ok_inj roundRun).symm,
        by rw [← ok_inj roundRun]; exact Or.inl rfl⟩
    · simp only [hf, ↓reduceIte] at roundRun
      obtain ⟨count, eq⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM c rounded false roundRun
      exact ⟨count, eq, ep_round_check_false_repair roundRun⟩
  obtain ⟨count, rfl, roundRep⟩ := roundFrame
  have skips : ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = true := by
    rcases moved with hu | hw
    · simp [hu]
    · simp [hw]
  change (if ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = true then _ else _) = _ at run
  simp only [skips, ↓reduceIte] at run
  have notFast (h : c.incarnation.congestion.recovery ≠ .Fast) : fast = false := by
    unfold fast
    cases hc : c.incarnation.congestion.recovery
    · rfl
    · exact (h hc).elim
    · rfl
  let rounded : conn.Conn B E := { c with incarnation.send_cold.ep_seg_sent := count }
  change (do
    let (repair, sack) ← match rounded.incarnation.congestion.repair with
      | .Partial => ok (congestion.Repair.Partial, false)
      | .Sack => ok (congestion.Repair.Sack, true)
    let ready := { rounded with incarnation.congestion.repair := repair }
    if fast && sack then arrive.Conn.sack_recovery iR iM eR eM ready else ok ready) = ok d at run
  have finish (eq : d = rounded) :
      (c.incarnation.congestion.recovery ≠ .Fast → d = c) ∧
      d.congestion = { c.congestion with cwnd := d.congestion.cwnd } ∧
      (d.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
        ¬ d.congestion.cwnd.val < c.congestion.cwnd.val) ∧
      d.cc = c.cc ∧ RowFrame c d ∧
      RoundRepair c d := by
    subst d
    refine ⟨fun h => ?_, rfl, ⟨le_rfl, Nat.lt_irrefl _⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      roundRep⟩
    exact (ok_inj (by simpa only [notFast h, Bool.false_eq_true, ↓reduceIte] using roundRun)).symm
  cases hr : rounded.incarnation.congestion.repair
  · rw [hr, bind_ok] at run
    simp only [uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ← hr] at run
    have f := finish (ok_inj run).symm
    exact ⟨f.1, f.2.1, ⟨f.2.2.1.1, fun h => (f.2.2.1.2 h).elim⟩, f.2.2.2⟩
  · rw [hr, bind_ok] at run
    simp only [uncurry_apply_pair, Bool.and_true, ← hr] at run
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at run
      have f := finish (ok_inj run).symm
      exact ⟨f.1, f.2.1, ⟨f.2.2.1.1, fun h => (f.2.2.1.2 h).elim⟩, f.2.2.2⟩
    · simp only [hf, ↓reduceIte] at run
      obtain ⟨hc, hl, hcc, hfr, hep⟩ := sack_recovery_congestion run
      have isFast : c.incarnation.congestion.recovery = .Fast := by
        by_contra h
        rw [notFast h] at hf
        cases hf
      refine ⟨fun h => (h isFast).elim, hc, ⟨hl, fun _ => rfl⟩, hcc,
        RowFrame.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hfr, ?_⟩
      show d.send_cold.ep_seg_sent = _ ∨ (d.send_cold.ep_seg_sent = 0#u64 ∧ _)
      rw [hep]
      exact roundRep

private theorem dupQuiet_ece {c0 c' : congestion.Congestion} {i i1 : U64}
    (hq : DupQuiet c0 c') (hi : seq.min64 c'.cwnd c0.cwnd = ok i)
    (hi1 : seq.min64 c'.ssthresh c0.ssthresh = ok i1) :
    DupQuiet c0 { c' with cwnd := i, ssthresh := i1 } := by
  obtain ⟨heq, hdup, hle, hnf, hcap⟩ := hq
  have hiv := TcpEffect.min64_val hi
  have hi1v := TcpEffect.min64_val hi1
  have hss : c'.ssthresh = c0.ssthresh := by rw [heq]
  have hi1e : i1 = c0.ssthresh := UScalar.eq_of_val_eq (by rw [hi1v, hss]; exact Nat.min_self _)
  subst hi1e
  refine ⟨?_, hdup, ?_, fun hn => ?_, ?_⟩
  · rw [heq]
  · show i.val ≤ _; omega
  · apply UScalar.eq_of_val_eq
    show i.val = _
    rw [hiv, hnf hn]; exact Nat.min_self _
  · show i.val ≤ _; omega

private theorem dupQuiet_sack {c0 c' c'' : congestion.Congestion}
    (hq : DupQuiet c0 c') (heq : c'' = { c' with cwnd := c''.cwnd })
    (hle : c''.cwnd.val ≤ c'.cwnd.val) (hfast : c0.recovery = .Fast) :
    DupQuiet c0 c'' := by
  obtain ⟨heq', hdup, hle', -, hcap⟩ := hq
  refine ⟨?_, by rw [heq]; exact hdup, by omega, fun hn => absurd hfast hn, by omega⟩
  rw [heq]; conv_lhs => rw [heq']

/-- A duplicate ACK with an unchanged window keeps the quiet congestion
bounds when it does not request the first fast retransmission; cwnd falls below the old cwnd
capped at LARGEST_WINDOW only in SACK fast recovery (`sack_recovery`). -/
theorem duplicate_quiet_same_window {c d : conn.Conn B E} {window : U16}
    {ece newSack : Bool} (hmss : c.congestion.mss.val ≤ 65535)
    (heard : c.has_rx_ack_window = true) (lastWindow : c.last_rx_ack_window = window)
    (hguard : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    DupQuiet c.congestion d.congestion ∧ d.cc = c.cc ∧ RowFrame c d ∧
    (c.congestion.recovery ≠ .Fast → d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent) ∧
    (d.congestion.cwnd.val < min c.congestion.cwnd.val 1073725440 →
      c.congestion.recovery = .Fast ∧ c.congestion.repair = .Sack) ∧
    RoundRepair c d := by
  let fast := match c.incarnation.congestion.recovery with | .Fast => true | _ => false
  have recoveryCase :
      (match c.incarnation.congestion.recovery with
       | .None => ok (congestion.Recovery.None, false)
       | .Fast => ok (congestion.Recovery.Fast, true)
       | .Timeout => ok (congestion.Recovery.Timeout, false)) =
        ok (c.incarnation.congestion.recovery, fast) := by
    unfold fast
    cases c.incarnation.congestion.recovery <;> rfl
  unfold arrive.Conn.duplicate at h
  have h := (congrArg (fun x => Std.bind x _) recoveryCase).symm.trans h
  simp only [bind_ok, uncurry_apply_pair] at h
  have unchanged :
      { c with incarnation.congestion.recovery := c.incarnation.congestion.recovery } = c := rfl
  rw [unchanged] at h
  obtain ⟨rounded, roundRun, h⟩ := bind_ok_inv h
  obtain ⟨count, rfl, countKept, roundRep⟩ : ∃ count,
      rounded = { c with incarnation.send_cold.ep_seg_sent := count } ∧
      (c.congestion.recovery ≠ .Fast → count = c.send_cold.ep_seg_sent) ∧
      RoundRepair c rounded := by
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at roundRun
      exact ⟨c.send_cold.ep_seg_sent, (ok_inj roundRun).symm, fun _ => rfl,
        by rw [← ok_inj roundRun]; exact Or.inl rfl⟩
    · simp only [hf, ↓reduceIte] at roundRun
      obtain ⟨count, roundedEq⟩ := TcpLayerArrive.ep_round_check_result
        iR iM eR eM c rounded false roundRun
      refine ⟨count, roundedEq, fun notFast => ?_, ep_round_check_false_repair roundRun⟩
      dsimp only [fast] at hf
      cases h : c.incarnation.congestion.recovery <;> rw [h] at hf
      · cases hf
      · exact (notFast h).elim
      · cases hf
  have skips : ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = false := by
    change c.incarnation.has_rx_ack_window = true at heard
    change c.incarnation.last_rx_ack_window = window at lastWindow
    simp [heard, lastWindow]
  change (if ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = true then _ else _) = _ at h
  simp only [skips, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨flight, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨r, wasFast⟩, hr, h⟩ := bind_ok_inv h
  have hrec : r = c.congestion.recovery := (Prod.mk.inj (ok_inj (recoveryCase.symm.trans hr))).1.symm
  obtain ⟨⟨sc, lossFlight⟩, hsc, h⟩ := bind_ok_inv h
  have hscv : sc = { c.incarnation.send_cold with ep_seg_sent := count } := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      exact (Prod.mk.inj (ok_inj hsc)).1.symm
    · exact (Prod.mk.inj (ok_inj hsc)).1.symm
  subst hscv
  -- the algorithm's step: quiet, from the guard
  obtain ⟨⟨cA, ccA, res⟩, hA, h⟩ := bind_ok_inv h
  have hstep : DupQuiet c.congestion cA ∧ ccA = c.cc ∧ res ≠ conn.Resend.First ∧
      min c.congestion.cwnd.val 1073725440 ≤ cA.cwnd.val := by
    cases halg : c.settings.algorithm <;> rw [halg] at hA
    · obtain ⟨⟨c2, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e4⟩ := e
      have h2' : congestion.duplicate_ack c.congestion lossFlight c.send.una c.send.max =
          ok (c2, r1) := by rw [hrec] at h2; exact h2
      obtain ⟨c2', r1', hrun, -, -, -, -, -, hfirst, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec c.congestion lossFlight
          c.send.una c.send.max hmss
      rw [hrun] at h2'
      obtain ⟨h2a, h2b⟩ := Prod.mk.inj (ok_inj h2')
      have hnf : r1' ≠ conn.Resend.First := fun hf => hguard (hfirst.mp hf)
      refine ⟨?_, e2.symm, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact (duplicate_ack_quiet hrun hnf).1
      · rw [← e4, ← h2b]; exact hnf
      · rw [← e1, ← h2a]; exact (duplicate_ack_quiet hrun hnf).2
    · obtain ⟨⟨c2, cb, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e4⟩ := e
      have h2' : congestion.cubic_duplicate_ack c.congestion c.cc.cubic lossFlight c.send.una
          c.send.max = ok (c2, cb, r1) := by rw [hrec] at h2; exact h2
      obtain ⟨c2', cb', r1', hrun, -, -, -, -, -, hfirst, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec c.congestion c.cc.cubic
          lossFlight c.send.una c.send.max hmss
      rw [hrun] at h2'
      have e' := ok_inj h2'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨h2a, h2b, h2c⟩ := e'
      have hnf : r1' ≠ conn.Resend.First := fun hf => hguard (hfirst.mp hf)
      obtain ⟨hq, hcb, hfl⟩ := cubic_duplicate_ack_quiet hrun hnf
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact hq
      · rw [← e2, ← h2b, hcb]
      · rw [← e4, ← h2c]; exact hnf
      · rw [← e1, ← h2a]; exact hfl
  obtain ⟨hq, hcb, hnf, hfl⟩ := hstep
  subst ccA
  -- the ECN-Echo minimum
  obtain ⟨cE, hE, h⟩ := bind_ok_inv h
  have hqE' : DupQuiet c.congestion cE ∧ min c.congestion.cwnd.val 1073725440 ≤ cE.cwnd.val := by
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at hE
      rw [← ok_inj hE]; exact ⟨hq, hfl⟩
    · simp only [↓reduceIte] at hE
      obtain ⟨i, hi, hE⟩ := bind_ok_inv hE
      obtain ⟨i1, hi1, hE⟩ := bind_ok_inv hE
      rw [← ok_inj hE]
      refine ⟨dupQuiet_ece hq hi hi1, ?_⟩
      show _ ≤ i.val
      rw [TcpEffect.min64_val hi]
      exact Nat.le_min.mpr ⟨hfl, Nat.min_le_left _ _⟩
  obtain ⟨hqE, hflE⟩ := hqE'

  obtain ⟨self2, grantRun, h⟩ := bind_ok_inv h
  have creditFrame : self2.congestion = cE ∧ self2.cc = c.cc ∧ RowFrame c self2 ∧
      self2.send_cold.ep_seg_sent = count := by
    split at grantRun
    · rewrite [conn.Conn.end_limited_credit_eq] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨_, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      simp only [uncurry_apply_pair] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨resendFirst, hb, h⟩ := bind_ok_inv h
  have hbf : resendFirst = false := by
    cases res with
    | No => exact (ok_inj hb).symm
    | First => exact absurd rfl hnf
    | Lost => exact (ok_inj hb).symm
  subst resendFirst
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨r1, b1⟩, hb1, h⟩ := bind_ok_inv h
  obtain ⟨⟨r2, b2⟩, hb2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hrec1 : r1 = self2.congestion.recovery ∧ (b1 = true ↔ self2.congestion.recovery = .Fast) := by
    cases hc : self2.congestion.recovery <;> simp only [hc] at hb1 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb1) <;> simp
  have hrep1 : r2 = self2.congestion.repair := by
    cases hc : self2.congestion.repair <;> simp only [hc] at hb2 <;>
      exact (Prod.mk.inj (ok_inj hb2)).1.symm
  have same : ({ self2 with incarnation.congestion :=
      { self2.congestion with recovery := r1, repair := r2 } } : conn.Conn B E) = self2 := by
    rw [hrec1.1, hrep1]
  rw [same] at h
  split at h
  · rename_i isSackFast
    have hfastE : cE.recovery = .Fast := by
      rw [← creditFrame.1]
      simp only [Bool.and_eq_true] at isSackFast
      exact hrec1.2.mp isSackFast.1
    have hfast : c.congestion.recovery = .Fast := by
      rw [hqE.1] at hfastE
      exact hfastE
    have hrepS : c.congestion.repair = .Sack := by
      have hb2' : b2 = true := by
        simp only [Bool.and_eq_true] at isSackFast
        exact isSackFast.2
      subst hb2'
      have hr2 : self2.congestion.repair = .Sack := by
        cases hc : self2.congestion.repair <;> simp only [hc] at hb2
        · cases (Prod.mk.inj (ok_inj hb2)).2
        · rfl
      rw [creditFrame.1, hqE.1] at hr2
      exact hr2
    obtain ⟨hcg, hle, hcc, hfr, hep⟩ := sack_recovery_congestion h
    rw [creditFrame.1] at hcg hle
    refine ⟨dupQuiet_sack hqE hcg hle hfast, hcc.trans creditFrame.2.1,
      creditFrame.2.2.1.trans hfr, fun notFast => (notFast hfast).elim, fun _ => ⟨hfast, hrepS⟩, ?_⟩
    show d.send_cold.ep_seg_sent = _ ∨ (d.send_cold.ep_seg_sent = 0#u64 ∧ _)
    rw [hep, creditFrame.2.2.2]
    exact roundRep
  · rw [← ok_inj h, creditFrame.1]
    refine ⟨hqE, creditFrame.2.1, creditFrame.2.2.1,
      fun notFast => creditFrame.2.2.2.trans (countKept notFast),
      fun hlt => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hflE)).elim, ?_⟩
    show self2.send_cold.ep_seg_sent = _ ∨ (self2.send_cold.ep_seg_sent = 0#u64 ∧ _)
    rw [creditFrame.2.2.2]
    exact roundRep

/-- `duplicate` on a row whose congestion state does not pass `DupFirstGuard`
at SND.UNA: an ACK with a window other than the last one heard changes only
cwnd, never raising it, and changes nothing outside fast recovery; otherwise
the congestion state takes a quiet duplicate step and the CUBIC state is
kept. -/
theorem duplicate_quiet {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    ((c.has_rx_ack_window = false ∨ c.last_rx_ack_window ≠ window) →
      (c.congestion.recovery ≠ .Fast → d = c) ∧
      d.congestion = { c.congestion with cwnd := d.congestion.cwnd } ∧
      (d.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
        (d.congestion.cwnd.val < c.congestion.cwnd.val → c.congestion.repair = .Sack)) ∧
      d.cc = c.cc ∧ RowFrame c d) ∧
    (c.has_rx_ack_window = true → c.last_rx_ack_window = window →
      ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una →
      DupQuiet c.congestion d.congestion ∧ d.cc = c.cc ∧ RowFrame c d) :=
  ⟨fun moved =>
    let f := duplicate_window_changed_frame moved h
    ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1⟩,
    fun heard lastWindow guard => by
      obtain ⟨quiet, cc, frame, _⟩ := duplicate_quiet_same_window hmss heard lastWindow guard h
      exact ⟨quiet, cc, frame⟩⟩

/-- `duplicate` in fast recovery keeps fast recovery, and ends the round only on time
(`RoundRepair`). -/
theorem duplicate_fast_round {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535) (hf : c.congestion.recovery = .Fast)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    d.congestion.recovery = .Fast ∧ RoundRepair c d := by
  by_cases hw : c.has_rx_ack_window = true ∧ c.last_rx_ack_window = window
  · have hg : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una :=
      fun g => g.1 hf
    obtain ⟨hq, -, -, -, -, rep⟩ := duplicate_quiet_same_window hmss hw.1 hw.2 hg h
    exact ⟨(congrArg congestion.Congestion.recovery hq.1).trans hf, rep⟩
  · have moved : c.incarnation.has_rx_ack_window = false ∨
        c.incarnation.last_rx_ack_window ≠ window := by
      cases hh : c.incarnation.has_rx_ack_window
      · exact Or.inl rfl
      · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
    have fr := duplicate_window_changed_frame moved h
    exact ⟨(congrArg congestion.Congestion.recovery fr.2.1).trans hf, fr.2.2.2.2.2⟩

/-- The duplicate stage of the ACK check (`duplicate` or nothing) in fast recovery. -/
theorem dup_stage_fast {x d : conn.Conn B E} {cond : Bool} {window : U16} {ece newSack : Bool}
    (hmss : x.congestion.mss.val ≤ 65535) (hf : x.congestion.recovery = .Fast)
    (h : (if cond = true then arrive.Conn.duplicate iR iM eR eM x window ece newSack
      else ok x) = ok d) :
    d.congestion.recovery = .Fast ∧ RoundRepair x d := by
  split at h
  · exact duplicate_fast_round hmss hf h
  · obtain rfl := ok_inj h
    exact ⟨hf, Or.inl rfl⟩

end DuplicateQuiet

#print axioms duplicate_quiet

end TcpLayerTopDataGeneralGoReactCong
