import TcpProtoSpec.OfferedWindowSteps
import TcpProtoSpec.R1R2TimeWaitWitnesses
import TcpProtoSpec.SendStream

/-!
# The peer's old SYN in a passive SYN-RECEIVED

RFC 9293 §3.10.7.4 checks the segment after "trimming off any portions that lie outside the
window (including SYN and FIN)". A SYN before RCV.NXT does not reach the fourth check; the
ACK, the octets and the FIN after it count. The segments are those of the native tests
`old_syn_with_text.rs` and `old_syn_segments.rs`.
-/

namespace TcpProtoSpec.OldSynWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses

/-- The peer's SYN at 5000 came and the <SYN,ACK> at 1000 went. -/
def halfOpen : List Event :=
  [.received (mkRx 1 5000 0 fSyn 0), .sent (mkTx 2 1000 5001 fSynAck)]

/-- The three RFC 5961 checks on, as the stack has them. -/
def mitigated : LocalConfig :=
  { exWireConfig with rfc5961Rst := true, rfc5961Syn := true, rfc5961Ack := true }

/-- The only action the rules allow for the arrival that `x` makes of an action. -/
def Only (x : RxAction → Rx) (act : RxAction) : Prop :=
  ∀ cfg ∈ [exWireConfig, mitigated], ∀ other, ActionOk net cfg agreed halfOpen (x other) ↔ other = act

/-- The old <SYN,ACK> with one octet. -/
def oldSynAck (act : RxAction) : Rx := mkRx 9 5000 1001 fSynAck 5001 [7] (action := act)

/-- Its ACK and its octet count. -/
theorem old_syn_ack_is_processed : Only oldSynAck .process := by
  intro cfg known other
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl <;> cases other <;> decide +kernel

/-- With ACK = ISS it gets the reset of the fifth check. -/
theorem old_syn_ack_with_a_wrong_ack :
    Only (fun act => mkRx 9 5000 1000 fSynAck 5001 [7] (action := act)) .replyRst := by
  intro cfg known other
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl <;> cases other <;> decide +kernel

/-- The opening SYN again with one octet: the <SYN,ACK> goes again. -/
theorem opening_syn_again :
    Only (fun act => mkRx 9 5000 0 fSyn 5001 [7] (action := act)) .replyAck := by
  intro cfg known other
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl <;> cases other <;> decide +kernel

/-- An older SYN whose octets reach the window: without an ACK the rest is dropped. -/
theorem older_syn_is_dropped :
    Only (fun act => mkRx 9 4997 0 fSyn 5001 (List.replicate 10 7) (action := act)) .dropSilent := by
  intro cfg known other
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl <;> cases other <;> decide +kernel

/-- A SYN in the window still returns the connection to LISTEN. -/
theorem new_syn_goes_back :
    Only (fun act => mkRx 9 5001 0 fSyn 5001 [7] (action := act)) .toListen := by
  intro cfg known other
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl <;> cases other <;> decide +kernel

/-! ## The opening SYN is before the window -/

/-- The agreed count, once in force, scales by at most 2^14 (RFC 7323 section 2.3). -/
theorem rcvShiftNow_pow_le {a : Agreed} (shift : a.rcvShift ≤ 14) (p : List Event) :
    2 ^ rcvShiftNow a p ≤ 2 ^ 14 := by
  refine Nat.pow_le_pow_right (by decide) ?_
  unfold rcvShiftNow; split
  · exact shift
  · exact Nat.zero_le _

/-- The windows announced stay as wide as a 16-bit field shifted by the agreed count allows. -/
theorem sentAcks_width {a : Agreed} (shift : a.rcvShift ≤ 14) (p : List Event) :
    ∀ w ∈ sentAcks a p, w.2 ≤ 2 ^ 30 := by
  have keep : ∀ (n : UInt32) (ws : List (UInt32 × Nat)), (∀ w ∈ ws, w.2 ≤ 2 ^ 30) →
      ∀ w ∈ ws.filterMap (remainingWindow n), w.2 ≤ 2 ^ 30 := by
    intro n ws h w hw
    obtain ⟨v, hv, hr⟩ := List.mem_filterMap.mp hw
    have hv := h v hv
    unfold remainingWindow at hr
    dsimp only at hr
    split at hr
    · split at hr
      · cases hr; exact Nat.le_trans (Nat.sub_le _ _) hv
      · cases hr
    · cases hr; exact hv
  suffices ∀ (l : List (List Event × Event)) (ws : List (UInt32 × Nat)),
      (∀ w ∈ ws, w.2 ≤ 2 ^ 30) → ∀ w ∈ l.foldl (fun windows pe =>
        match pe.2 with
        | .sent t =>
          if t.seg.header.flags.ack && !t.seg.header.flags.rst then
            windows.filterMap (remainingWindow t.seg.header.ack) ++ [(t.seg.header.ack,
              if t.seg.isSyn then t.seg.header.window.toNat
              else t.seg.header.window.toNat * 2 ^ rcvShiftNow a pe.1)]
          else windows
        | .received r =>
          if (peerSyn pe.1).isSome then windows.filterMap (remainingWindow r.d.rcvNxt)
          else windows
        | _ => windows) ws, w.2 ≤ 2 ^ 30 from this _ [] (fun _ h => by cases h)
  intro l
  induction l with
  | nil => intro ws h; exact h
  | cons pe l ih =>
    intro ws h
    refine ih _ ?_
    obtain ⟨q, e⟩ := pe
    cases e with
    | sent t =>
      dsimp only
      split
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact keep _ _ h w hw
        · rw [List.mem_singleton.mp hw]
          have field := t.seg.header.window.toNat_lt
          dsimp only
          split
          · omega
          · exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt field) (rcvShiftNow_pow_le shift q))
              (by decide)
      · exact h
    | received r =>
      dsimp only
      split
      · exact keep _ _ h
      · exact h
    | _ => exact h

/-- A SYN at RCV.NXT - 1, where the peer's opening SYN lies, is never in the window: not in the
current one, which begins at RCV.NXT, and not in what is left of one this side announced, which
begins at RCV.NXT or after it. `RecvOk` has the width (`rcvWnd_le`). -/
theorem syn_before_rcvNxt_not_in_window {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Rx} (recv : RecvOk net cfg a p x) (sync : synced a p = true)
    (shift : a.rcvShift ≤ 14) (old : x.seg.header.seq = x.d.rcvNxt - 1) :
    synInWindow a p x = false := by
  have width : x.d.rcvWnd ≤ 2 ^ 30 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, window⟩ := recv
    exact rcvWnd_le (window sync).2.2.1 (Nat.le_trans (Nat.min_le_right _ _) (by decide)) (by decide)
      (sentAcks_width shift p)
  have cur : ∀ n ≤ 2 ^ 30, inRange32 x.d.rcvNxt n (x.d.rcvNxt - 1) = false := by
    intro n hn
    rw [SendStream.inRange32_toNat, decide_eq_false_iff_not, UInt32.toNat_sub, UInt32.toNat_sub]
    have := x.d.rcvNxt.toNat_lt
    have : (1 : UInt32).toNat = 1 := rfl
    omega
  unfold synInWindow
  rw [old, cur _ width, Bool.false_or, List.any_eq_false]
  intro w hw
  have wide := sentAcks_width shift p w hw
  unfold remainingWindow
  dsimp only
  by_cases le : le32 w.1 x.d.rcvNxt = true
  · rw [ite_eq_left le]
    by_cases left : (x.d.rcvNxt - w.1).toNat < w.2
    · rw [ite_eq_left left]
      dsimp only
      rw [cur _ (Nat.le_trans (Nat.sub_le _ _) wide)]; exact Bool.false_ne_true
    · rw [ite_eq_right left]; exact Bool.false_ne_true
  · rw [ite_eq_right le]
    dsimp only
    simp only [le32, SendStream.lt32_toNat, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      decide_eq_true_eq, not_or, not_and] at le
    obtain ⟨ne, far⟩ := le
    have ne : w.1.toNat ≠ x.d.rcvNxt.toNat := fun h => ne (UInt32.toNat_inj.mp h)
    rw [SendStream.inRange32_toNat, decide_eq_true_eq]
    rw [UInt32.toNat_sub] at far
    rw [UInt32.toNat_sub, UInt32.toNat_sub]
    have := x.d.rcvNxt.toNat_lt
    have := w.1.toNat_lt
    have : (1 : UInt32).toNat = 1 := rfl
    omega

/-! ## What the log says after the old <SYN,ACK> -/

/-- The log with the old <SYN,ACK>. -/
def opened : List Event := halfOpen ++ [.received (oldSynAck .process)]

#guard phase agreed opened == .synchronized
#guard (receiveState agreed opened).map (·.next) == some 5002
#guard peerOctets agreed opened == [some 7]

/-- Its window is not scaled (RFC 7323 §2.2). -/
example : (sndState { agreed with sndShift := 7 } opened).wnd = some (5000, 1001, 65535) := by
  decide +kernel

/-- The peer's SYN and our <SYN,ACK> with Window Scale, then the old <SYN,ACK> without it. The SYNs
do not cross, and the peer's two do not agree on the option. That is all it shows: its segments
have no octets on the wire, so it is no `ValidTrace`. -/
def unscaled : List Event :=
  [.received (mkRx 1 5000 0 fSyn 0 (opts := [.windowScale 7])),
   .sent (mkTx 2 1000 5001 fSynAck (opts := [.windowScale 7])),
   .received (oldSynAck .process)]

#guard crossingSyns unscaled == false
#guard (peerSyns unscaled).map (·.wsValues.isEmpty) == [false, true]

/-- The old <SYN,ACK> with `TSval` 150 on a connection whose `TS.Recent` is 100. -/
def stamped : List Event :=
  [.received (mkRx 1 5000 0 fSyn 0 (opts := [.timestamps 100 0]) (tsVal := some 100)),
   .sent (mkTx 2 1000 5001 fSynAck (opts := [.timestamps 1 100])),
   .received (mkRx 9 5000 1001 fSynAck 5001 [7] (opts := [.timestamps 150 1]) (tsVal := some 150))]

/-- RFC 7323 §4.3 (2): "If: SEG.TSval >= TS.Recent and SEG.SEQ <= Last.ACK.sent then SEG.TSval
is copied to TS.Recent". -/
example : (tsState agreedTs stamped).map (·.st.tsRecent) = some 150 := by decide +kernel

end TcpProtoSpec.OldSynWitnesses
