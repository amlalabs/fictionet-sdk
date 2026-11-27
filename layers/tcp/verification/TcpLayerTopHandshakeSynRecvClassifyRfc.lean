import TcpLayerTopDataGeneralRxRecv
import TcpLayerTopDataGeneralRxBridge

/-! # The allowed actions in SYN-RECEIVED (`TcpLayerTopHandshakeSynRecvClassifyRfc`)

`ActionOk`, `SyncedActionOk` and `RecvOk` of `rfc/tcp` read for a log in the
SYN-RECEIVED phase (`phase a p = .synReceived`, not TIME-WAIT), under the
layer's local configuration (`tcpLocalConfigOf`). `TcpLayerTopDataGeneralRxAction`
and `TcpLayerTopDataGeneralRxRecv` state the same for the synchronized phase;
in SYN-RECEIVED the second and fourth checks depend on how the connection was
opened (`passiveOpen`, RFC 9293 section 3.10.7.4: "If this connection was
initiated with a passive OPEN ... return this connection to LISTEN state")
and the fifth check is SYN-RECEIVED's ("If SND.UNA < SEG.ACK =< SND.NXT, then
enter ESTABLISHED state ... If the segment acknowledgment is not acceptable,
form a reset segment").

* `actionOk_sr_iff` and its cases `actionOk_sr_reject`, `actionOk_sr_missing`,
  `actionOk_sr_outside`, `actionOk_sr_synced`: the first checks;
* `sr_rst_at`, `sr_syn_challenge`, `sr_syn_listen`, `sr_no_ack`, `sr_ack`:
  `SyncedActionOk`'s second, fourth and fifth checks;
* `ackAction_sr`: the fifth check on the row's lifted positions;
* `synInWindow_eq`, `syn_at_or_past_iff`: the SYN's own position in the
  window (`synInWindow`) when every announced window is the current one;
* `recvOk_sr`: `RecvOk` of the decision `openRx` in a phase where `synced`
  holds.

All are statements about `rfc/tcp` and plain arithmetic.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClassifyRfc

variable {B E : Type}

theorem passiveRcvd_eq (a : Agreed) (p : List Event) (hph : phase a p = .synReceived) :
    (phase a p == .synReceived && passiveOpen p) = passiveOpen p := by
  rw [hph]; cases passiveOpen p <;> rfl

theorem peerSyn_of_sr (a : Agreed) (p : List Event) (hph : phase a p = .synReceived) :
    (peerSyn p).isSome = true := by
  unfold phase at hph
  cases hps : (peerSyn p).isSome
  · have he : established a p = false := by unfold established; rw [hps]; rfl
    rw [he, hps] at hph
    simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hph
    split at hph <;> cases hph
  · rfl

theorem synced_of_sr (a : Agreed) (p : List Event) (hph : phase a p = .synReceived) :
    synced a p = true := by
  unfold synced; rw [hph]

/-! ## `ActionOk` in SYN-RECEIVED -/

theorem actionOk_sr_iff (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synReceived) (htw : timeWait a p = false) :
    ActionOk (tcpLocalConfigOf rb key) a p x ↔
      (if x.d.verdict = .rejectSendAck then x.d.action = .replyAck
       else if x.d.verdict = .dropMissingTs then x.d.action = .dropSilent
       else if x.seg.header.flags.rst = true ∧ (tcpLocalConfigOf rb key).rfc5961Rst = true then SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action
       else if x.d.inWindow = true then SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action
       else if x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧ x.seg.header.seq = x.d.rcvNxt ∧
           (x.seg.header.flags.rst = true ∨ x.seg.header.flags.urg = true) then
         SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action
       else
         x.d.action = (if x.seg.header.flags.rst then RxAction.dropSilent else RxAction.replyAck) ∨
         (x.seg.header.flags.syn = true ∧ x.seg.header.flags.rst = false ∧ (tcpLocalConfigOf rb key).rfc5961Syn = true ∧
           (phase a p == .synReceived && passiveOpen p) = false ∧ ChallengeOk (tcpLocalConfigOf rb key) x.d.throttled x.d.action) ∨
         (x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
           (x.seg.header.seq = x.d.rcvNxt ∨ (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1)) ∧
           SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action)) := by
  have hecho := rstEchoAccepted_local rb key a p x
  unfold ActionOk
  simp only [hph, hecho, htw, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    false_and, false_or]

theorem actionOk_sr_reject (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synReceived) (htw : timeWait a p = false)
    (hv : x.d.verdict = .rejectSendAck) (hact : x.d.action = .replyAck) :
    ActionOk (tcpLocalConfigOf rb key) a p x := by
  rw [actionOk_sr_iff rb key a p x hph htw]
  simp only [hv, ↓reduceIte, hact]

theorem actionOk_sr_missing (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synReceived) (htw : timeWait a p = false)
    (hv : x.d.verdict = .dropMissingTs) (hact : x.d.action = .dropSilent) :
    ActionOk (tcpLocalConfigOf rb key) a p x := by
  rw [actionOk_sr_iff rb key a p x hph htw]
  simp only [hv, reduceCtorEq, ↓reduceIte, hact]

/-- Not acceptable, not an <RST>, and no zero-window allowance: an ACK is owed. -/
theorem actionOk_sr_outside (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synReceived) (htw : timeWait a p = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hrst : x.seg.header.flags.rst = false) (hin : x.d.inWindow = false)
    (hzw : ¬ (x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
      x.seg.header.seq = x.d.rcvNxt ∧ x.seg.header.flags.urg = true))
    (hact : x.d.action = .replyAck) :
    ActionOk (tcpLocalConfigOf rb key) a p x := by
  rw [actionOk_sr_iff rb key a p x hph htw]
  simp only [hv1, hv2, hrst, hin, ↓reduceIte, Bool.false_eq_true, false_and, false_or]
  simp only [hzw, ↓reduceIte]
  exact Or.inl hact

/-- An <RST>, an acceptable segment, or one let through by the zero-window
allowance: `SyncedActionOk` decides. -/
theorem actionOk_sr_synced (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synReceived) (htw : timeWait a p = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.seg.header.flags.rst = true ∨ x.d.inWindow = true ∨
      (x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
        (x.seg.header.seq = x.d.rcvNxt ∨
          (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1))))
    (hs : SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action) :
    ActionOk (tcpLocalConfigOf rb key) a p x := by
  rw [actionOk_sr_iff rb key a p x hph htw]
  have h5961 : (tcpLocalConfigOf rb key).rfc5961Rst = true := rfl
  simp only [hv1, hv2, ↓reduceIte, h5961, and_true]
  by_cases hr : x.seg.header.flags.rst = true
  · simp only [hr, ↓reduceIte]; exact hs
  · simp only [hr, ↓reduceIte]
    by_cases hi : x.d.inWindow = true
    · simp only [hi, ↓reduceIte]; exact hs
    · simp only [hi, ↓reduceIte]
      rcases hpass with h | h | ⟨hw, hsy, hseq⟩
      · exact absurd h hr
      · exact absurd h hi
      · by_cases h5 : x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
            x.seg.header.seq = x.d.rcvNxt ∧ (false = true ∨ x.seg.header.flags.urg = true)
        · simp only [h5, ↓reduceIte]; exact hs
        · simp only [h5, ↓reduceIte]
          exact Or.inr (Or.inr ⟨hw, hsy, hseq, hs⟩)

/-! ## `SyncedActionOk` in SYN-RECEIVED -/

private theorem sr_beq : (Phase.synReceived == Phase.synReceived) = true := rfl

/-- A reset at RCV.NXT: back to LISTEN after a passive OPEN, else the
connection is reset. -/
theorem sr_rst_at (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synReceived)
    (hrst : x.seg.header.flags.rst = true) (hseq : x.seg.header.seq = x.d.rcvNxt)
    (hact : act = if passiveOpen p then RxAction.toListen else RxAction.reset) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  simp only [hrst, ↓reduceIte, hph, sr_beq, Bool.true_and, hseq, ne_eq,
    not_true_eq_false, and_false]
  exact hact

/-- A SYN on an actively opened SYN-RECEIVED connection: the challenge ACK
(RFC 5961 section 4.2). -/
theorem sr_syn_challenge (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synReceived) (hpo : passiveOpen p = false)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = true)
    (hact : ChallengeOk (tcpLocalConfigOf rb key) x.d.throttled act) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  have h5961 : (tcpLocalConfigOf rb key).rfc5961Syn = true := rfl
  simp only [hrst, hsyn, Bool.false_eq_true, ↓reduceIte, hph, sr_beq, Bool.true_and,
    hpo, h5961, true_and, and_self]
  exact hact

/-- A SYN in the window on a passively opened SYN-RECEIVED connection: back
to LISTEN. -/
theorem sr_syn_listen (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synReceived) (hpo : passiveOpen p = true)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = true)
    (hin : synInWindow a p x = true) (hact : act = .toListen) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  simp only [hrst, hsyn, Bool.false_eq_true, ↓reduceIte, hph, sr_beq, Bool.true_and,
    hpo, hin, Bool.true_eq_false, false_and, and_false, true_and, and_self]
  exact hact

/-- No <ACK>, past the SYN check: dropped. -/
theorem sr_no_ack (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synReceived)
    (hrst : x.seg.header.flags.rst = false)
    (hsyn : x.seg.header.flags.syn = false ∨ (passiveOpen p = true ∧ synInWindow a p x = false))
    (hack : x.seg.header.flags.ack = false) (hact : act = .dropSilent) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  rcases hsyn with hs | ⟨hpo, hin⟩
  · simp only [hrst, hs, hack, Bool.false_eq_true, ↓reduceIte, false_and]
    exact hact
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte, hph, sr_beq, Bool.true_and, hpo,
      hin, hack, Bool.true_eq_false, false_and, and_false]
    exact hact

/-- An <ACK> past the SYN check: SYN-RECEIVED's fifth check. -/
theorem sr_ack (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synReceived)
    (hrst : x.seg.header.flags.rst = false)
    (hsyn : x.seg.header.flags.syn = false ∨ (passiveOpen p = true ∧ synInWindow a p x = false))
    (hack : x.seg.header.flags.ack = true)
    (hact : act = ackAction true true (sndState a p).una (sndState a p).nxt
      (sndState a p).maxWnd x.seg.header.ack) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act := by
  unfold SyncedActionOk
  rcases hsyn with hs | ⟨hpo, hin⟩
  · simp only [hrst, hs, hack, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and, hph,
      sr_beq]
    rw [hact]
    rfl
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte, hph, sr_beq, Bool.true_and, hpo,
      hin, hack, Bool.true_eq_false, false_and, and_false]
    rw [hact]
    rfl

/-! ## The fifth check on lifted positions -/

/-- RFC 5961 section 5.2 and SYN-RECEIVED's fifth check against `ackAction`,
with the window the row's sequence bounds allow (SND.NXT up to 2^30 + 2 past
SND.UNA). -/
theorem ackAction_sr (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741826) (hM : M ≤ 1073725440) (hw : w < 4294967296) :
    TcpProtoSpec.ackAction true true (UInt32.ofNat U) (UInt32.ofNat N) M (UInt32.ofNat w) =
      if U - M ≤ TcpLayerAcceptable.lifted U w ∧ TcpLayerAcceptable.lifted U w ≤ N then
        (if U < TcpLayerAcceptable.lifted U w then .process else .replyRst)
      else .replyAck := by
  have hmit : (U - M ≤ TcpLayerAcceptable.lifted U w ∧ TcpLayerAcceptable.lifted U w ≤ N) ↔
      (TcpProtoSpec.le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := by
    rw [TcpLayerArrive.le32_nat, TcpLayerArrive.le32_nat, UInt32.toNat_sub]
    simp only [TcpLayerArrive.ofNat32, decide_eq_true_eq, Nat.reducePow]
    have hMv : M % 4294967296 = M := Nat.mod_eq_of_lt (by omega)
    have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
    rw [hMv, hwv]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have hlt : (U - M ≤ TcpLayerAcceptable.lifted U w ∧ TcpLayerAcceptable.lifted U w ≤ N) →
      (U < TcpLayerAcceptable.lifted U w ↔
        (TcpProtoSpec.lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true ∧
          TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true)) := by
    intro hr
    rw [TcpLayerArrive.lt32_nat, TcpLayerArrive.le32_nat]
    simp only [TcpLayerArrive.ofNat32, decide_eq_true_eq, Nat.reducePow]
    have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
    rw [hwv]
    revert hr
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  unfold TcpProtoSpec.ackAction
  by_cases hr : U - M ≤ TcpLayerAcceptable.lifted U w ∧ TcpLayerAcceptable.lifted U w ≤ N
  · have hr' := hmit.mp hr
    simp only [hr, hr', and_self, not_true_eq_false, and_false, ↓reduceIte]
    by_cases hl : U < TcpLayerAcceptable.lifted U w
    · have hl' := (hlt hr).mp hl
      simp only [hl, hl', and_self, ↓reduceIte]
    · have hl' : ¬ (TcpProtoSpec.lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true ∧
          TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) :=
        fun x => hl ((hlt hr).mpr x)
      have hl2 : ¬ (TcpProtoSpec.lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true) :=
        fun x => hl' ⟨x, hr'.2⟩
      simp only [hl, hl2, Bool.false_eq_true, false_and, ↓reduceIte]
  · have hr' : ¬ (TcpProtoSpec.le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        TcpProtoSpec.le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := fun x => hr (hmit.mpr x)
    simp only [hr, hr', not_false_eq_true, and_self, ↓reduceIte]

/-! ## The SYN's position -/

/-- When every window this side announced is, from RCV.NXT on, inside the
current one, a SYN is in the window (`synInWindow`) exactly when its position
is in the current window. -/
theorem synInWindow_eq (a : Agreed) (p : List Event) (x : Rx)
    (hwins : ∀ sa ∈ sentAcks a p, ∀ w, remainingWindow x.d.rcvNxt sa = some w →
      w.1 = x.d.rcvNxt ∧ w.2 ≤ x.d.rcvWnd) :
    synInWindow a p x = inRange32 x.d.rcvNxt x.d.rcvWnd x.seg.header.seq := by
  unfold synInWindow
  cases hin : inRange32 x.d.rcvNxt x.d.rcvWnd x.seg.header.seq
  · rw [Bool.false_or, Bool.eq_false_iff]
    intro hany
    obtain ⟨sa, hsa, hp⟩ := List.any_eq_true.mp hany
    split at hp
    · rename_i r hr
      obtain ⟨h1, h2⟩ := hwins sa hsa r hr
      rw [h1] at hp
      rw [TcpLayerAcceptable.inRange32_eq] at hp hin
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hp hin
      omega
    · cases hp
  · rfl

/-- An acceptable segment of positive length (a SYN) starts at or past RCV.NXT
exactly when its first position is in the window. -/
theorem syn_at_or_past_iff (Bn W s L : Nat) (hB : 4294967296 ≤ Bn) (hs : s < 4294967296)
    (hW : W ≤ 1073741824) (hL1 : 1 ≤ L) (hacc : TcpLayerAcceptable.layerOk Bn W s L = true) :
    Bn ≤ TcpLayerAcceptable.lifted Bn s ↔ TcpLayerAcceptable.dist Bn s < W := by
  have h1 := TcpLayerAcceptable.in_win Bn W s hB hs hW
  unfold TcpLayerAcceptable.layerOk at hacc
  have hL0 : L ≠ 0 := by omega
  simp only [hL0, ↓reduceIte] at hacc
  by_cases hW0 : W = 0
  · simp [hW0] at hacc
  · simp only [hW0, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hacc
    constructor
    · intro hle
      rcases hacc with ⟨_, h⟩ | ⟨_, h⟩
      · exact h1.mp ⟨hle, h⟩
      · exact h1.mp ⟨hle, by omega⟩
    · intro hd; exact (h1.mpr hd).1

/-! ## `RecvOk` in a synced phase -/

/-- `RecvOk` of the decision `openRx` on a row whose log is in SYN-RECEIVED or
a synchronized state (`synced`), from its parts. The same as
`TcpLayerTopDataGeneralRxRecv.recvOk_open` with `synced` in place of the
synchronized phase. -/
theorem recvOk_sr (net : Network) (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (c : conn.Conn B E)
    (t : Nat) (bts : Bytes) (arv : Arrival) (act : RxAction) (ceHon : Bool)
    (q : List UInt32) (samp : Option UInt32) (throttled : Bool) (rs : ReceiveState)
    (hrecv : Received net bts (.accept arv.segment))
    (hsy : synced a p = true)
    (hps : (peerSyn p).isSome = true) (hpaws : a.pawsEnabled = true)
    (hts_now : tsOkNow a p = rxTsOn c)
    (hts_some : rxTsOn c = true → (tsState a p).isSome = true)
    (hts_sync : rxTsOn c = true → ∀ tc, tsState a p = some tc → TsSync c tc)
    (hlr_le : ∀ tc, tsState a p = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs)
    (ht : t = c.now.val)
    (hrs : receiveState a p = some rs) (hnext : rs.next = rxRcvNxt c)
    (hinw : InWindowOk { rcvNxt := rxRcvNxt c, rcvWnd := rxRcvWnd c, sentAcks := sentAcks a p }
      arv.segment (rxInWin c arv.segment))
    (hwnd : rxRcvWnd c < 65536 * 2 ^ rcvShiftNow a p)
    (hhs : isHandshakeSyn p (openRxWithThrottle c t bts arv act ceHon q samp throttled) = false)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hverd : rxMissing c arv.segment = true → missingTs a p (openRxWithThrottle c t bts arv act ceHon q samp throttled) = true)
    (hact : ActionOk (tcpLocalConfigOf rb key) a p (openRxWithThrottle c t bts arv act ceHon q samp throttled))
    (hrq : ReceiveQueueOk a p (openRxWithThrottle c t bts arv act ceHon q samp throttled))
    (hrttm : RttmOk net (tcpLocalConfigOf rb key) a p (openRxWithThrottle c t bts arv act ceHon q samp throttled))
    (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false)
    (hce2 : arv.ce = true → rxVerd c arv.segment = .accept → act = .process →
      arv.segment.data ≠ [] → ecnRequired p = true → ceHon = true) :
    RecvOk net (tcpLocalConfigOf rb key) a p (openRxWithThrottle c t bts arv act ceHon q samp throttled) := by
  set x := openRxWithThrottle c t bts arv act ceHon q samp throttled with hx
  unfold RecvOk
  simp only [hsy, hhs, Bool.false_eq_true, ↓reduceIte, true_implies, false_implies]
  rw [show (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false from hdisc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hrecv, ?_, pawsTsInput_open a p c arv.segment hts_now, ?_,
    invalidateOk_open a p c x hts_now hts_some hts_sync hlr_le hpaws ht rfl rfl,
    hrq, hrttm, hact, fun h => ⟨(hce1 h).1, trivial, (hce1 h).2⟩, fun h => absurd h (by decide), hinw,
    rcvNxtOk_open a p c rs hrs hnext, hwnd, fun h1 h2 h3 h4 h5 => hce2 h1 h2 h3 h4 h5⟩
  · show (if arv.segment.header.flags.rst then OptionChoice (arv.segment.tsValues.map (·.2))
        (rxRstEcho arv.segment) else rxRstEcho arv.segment = none)
    unfold rxRstEcho
    cases arv.segment.header.flags.rst
    · rfl
    · exact optionChoice_head _
  · show rxVerd c arv.segment = (rxEffect a (tsState a p) p x).1 ∨
      (rxVerd c arv.segment = .dropMissingTs ∧ missingTs a p x = true)
    cases hm : rxMissing c arv.segment with
    | true =>
      right
      exact ⟨by simp [rxVerd, hm], hverd hm⟩
    | false =>
      left
      exact (rxEffect_open_verdict a p c x hps hpaws hts_now hts_some hts_sync rfl rfl rfl hm).symm

end TcpLayerTopHandshakeSynRecvClassifyRfc
