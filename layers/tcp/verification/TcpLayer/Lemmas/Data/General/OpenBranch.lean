import TcpLayer.Lemmas.Arrive
import TcpLayer.Lemmas.SackEcn
import TcpLayer.Lemmas.Close.Arrive.SyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.Fast
/-! # `arrive_open_general_with`: its branches (`TcpLayerTopDataGeneralOpenBranch`)

This module is `arrive.Conn.arrive_open_general_with`'s own spec: the only
place its body is unfolded. From a completed run each theorem reads one branch
(RFC 9293 section 3.10.7.4's checks in the Rust's order) and what it left,
stated through the callees' own results:

* `aogw_rst`: an `<RST>`, `arrive_reset`;
* `aogw_missing`: Timestamps negotiated and no TSopt (RFC 7323 section 3.2),
  the row as it was;
* `aogw_checks`: PAWS rejects (`ack_owed` and `owes` set), or not acceptable
  and no zero-window allowance (`time_wait_again` on that);
* `aogw_syn_handled`: the SYN check (`arrive_open_syn`) handled the segment;
* `aogw_no_ack`: past the SYN check (`PostSyn`), no `<ACK>`: the row is unchanged;
* `aogw_ack`: past the SYN check, `arrive_ack_with`; a `Step` other than `Go`
  ends the run with `owes` raised by `ack_owed`, and `Go` answers `None`.

The Rust values the checks use (`receive_window`, `segment_length`,
`acceptable`, `lift_seq`, the PAWS verdict) are named by their own results;
`TcpLayerArrive` gives each one's meaning. The `Go` tail retains its actual text input and output. Its bookkeeping
preserves the output timer, clock and RTT, and its prefix preserves those
fields from the ACK row when the receive cursor is below the sequence limit.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopDataGeneralOpenBranch

open TcpLayerTopCloseArriveTextSpec (TextHostFrame)

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg paws_rejects_eq)

/-- The PAWS verdict of `paws_rejects` on row `c` for segment `sg`. -/
def pawsRejects {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) : Bool :=
  if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
  else match c.agreed.stamps with
    | .Off => false
    | .On => match sg.stamps with
      | none => false
      | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.ts_recent.val) &&
        decide (c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)

/-- Timestamps are negotiated and the segment carries no TSopt. -/
def missingStamp {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) : Bool :=
  (match c.agreed.stamps with | .On => true | .Off => false) && core.option.Option.is_none sg.stamps

/-- The zero-window allowance of RFC 9293 section 3.10.7.4 as the Rust tests
it, from `receive_window` `W` and the lifted sequence number `ls`. -/
def zeroWindowAllow {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) (W ls : U64) : Bool :=
  let f := TcpProtoSpec.Flags.ofNat sg.flags.val
  (decide (W = 0#u64) && !f.syn) &&
    ((decide (ls = c.recv.next) && (f.ack || f.urg)) ||
     (decide (ls = core.num.U64.saturating_add c.recv.next 1#u64) && f.ack))

/-- What a `Step` other than `Go` answers. -/
def stepReply : arrive.Step → arrive.Reply
  | .Reset r => r
  | _ => .None

private theorem stamps_match_eq {B E : Type} (c : conn.Conn B E) (s : conn.Stamps) (b : Bool)
    (h : (match c.agreed.stamps with
          | conn.Stamps.Off => (ok (conn.Stamps.Off, false) : Result (conn.Stamps × Bool))
          | conn.Stamps.On => ok (conn.Stamps.On, true)) = ok (s, b)) :
    s = c.agreed.stamps ∧ b = (match c.agreed.stamps with | .On => true | .Off => false) := by
  cases hst : c.agreed.stamps <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); exact ⟨e.1.symm, by simp [e.2]⟩)

private theorem ecn_match_eq {B E : Type} (c : conn.Conn B E) (e : conn.Ecn) (b : Bool)
    (h : (match c.agreed.ecn with
          | conn.Ecn.Off => (ok (conn.Ecn.Off, false) : Result (conn.Ecn × Bool))
          | conn.Ecn.On => ok (conn.Ecn.On, true)) = ok (e, b)) :
    e = c.agreed.ecn ∧ (b = true ↔ c.agreed.ecn = .On) := by
  cases hst : c.agreed.ecn <;> simp only [hst] at h <;>
    (have e' := Prod.mk.inj (ok_inj h); refine ⟨e'.1.symm, ?_⟩; rw [← e'.2]; simp)

private theorem step_match_eq (step : arrive.Step) (b : Bool)
    (h : (match step with
          | arrive.Step.Go => (ok true : Result Bool)
          | arrive.Step.Drop => ok false
          | arrive.Step.Reset _ => ok false) = ok b) :
    (b = true ↔ step = .Go) := by
  cases step <;> simp only at h <;> rw [← ok_inj h] <;> simp

private theorem ite_t {α : Type} {p : Bool} {a b : α} (h : p = true) :
    (if p = true then a else b) = a := by rw [h]; rfl

private theorem ite_f {α : Type} {p : Bool} {a b : α} (h : p = false) :
    (if p = true then a else b) = b := by rw [h]; rfl

/-- `arrive_ack_with`'s answer read back from the `b6` match. -/
private theorem owes_of_ack_owed (c2 : Bool) (o : Bool) (b7 : Bool)
    (h : (if c2 = true then (ok true : Result Bool) else ok o) = ok b7) : b7 = (c2 || o) := by
  cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> rw [← ok_inj h] <;> simp

/-- The state the SYN check hands to the ACK stage: the row itself when the
segment has no SYN, or what `arrive_open_syn` left when it did not handle it. -/
def PostSyn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (c1 : conn.Conn B E) : Prop :=
  (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false ∧ c1 = c

/-- The checks before the SYN check passed: PAWS kept the segment and it is
acceptable or has the zero-window allowance. -/
def ChecksPass {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  pawsRejects c sg = false ∧
  ∀ L W isAcc ls, arrive.segment_length sg = ok L →
    conn.Conn.receive_window iR iM eR eM c = ok W →
    arrive.acceptable c.recv.next W sg.seq L = ok isAcc →
    seq.lift_seq c.recv.next sg.seq = ok ls →
    (isAcc = true ∨ zeroWindowAllow c sg W ls = true)

private theorem cond_true_of (P acc syn ack urg w0 e1 e2 : Bool)
    (hp : P = false) (hna : acc = false)
    (hnz : ((w0 && !syn) && ((e1 && (ack || urg)) || (e2 && ack))) = false) :
    (P || (decide (¬ acc = true) && decide (¬
      ((w0 && decide (¬ syn = true)) && ((e1 && (ack || urg)) || (e2 && ack))) = true))) = true := by
  subst hp hna
  revert hnz
  cases syn <;> cases ack <;> cases urg <;> cases w0 <;> cases e1 <;> cases e2 <;> decide

private theorem cond_false_of (P acc syn ack urg w0 e1 e2 : Bool)
    (hp : P = false)
    (hgo : acc = true ∨ ((w0 && !syn) && ((e1 && (ack || urg)) || (e2 && ack))) = true) :
    (P || (decide (¬ acc = true) && decide (¬
      ((w0 && decide (¬ syn = true)) && ((e1 && (ack || urg)) || (e2 && ack))) = true))) = false := by
  subst hp
  revert hgo
  cases acc <;> cases syn <;> cases ack <;> cases urg <;> cases w0 <;> cases e1 <;> cases e2 <;>
    decide

/- The common start of every branch below: the run past the `<RST>` and
missing-TSopt tests, with the four checked values named. -/
set_option hygiene false in
local macro "aogw_prefix" : tactic => `(tactic| (
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_f hr, hunsent] at h
  simp only [bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  obtain ⟨⟨s_st, b_st⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := stamps_match_eq c s_st b_st hsb
  simp only [uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  rw [ite_f (show ((match c.agreed.stamps with | .On => true | .Off => false) &&
      core.option.Option.is_none sg.stamps) = false from hm)] at h
  obtain ⟨L, hL, h⟩ := bind_ok_inv h
  obtain ⟨P, hP, h⟩ := bind_ok_inv h
  have hPv : P = pawsRejects c sg := by
    rw [paws_rejects_eq] at hP; exact (ok_inj hP).symm
  obtain ⟨W, hW, h⟩ := bind_ok_inv h
  obtain ⟨isAcc, hacc, h⟩ := bind_ok_inv h
  obtain ⟨ls, hls, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨sat, hsat, h⟩ := bind_ok_inv h
  rw [has_syn] at hb3
  rw [has_ack] at hb4
  rw [has_urg] at hb5
  obtain rfl := ok_inj hb3
  obtain rfl := ok_inj hb4
  obtain rfl := ok_inj hb5
  have hsat' : sat = core.num.U64.saturating_add c.recv.next 1#u64 := by
    simp only [lift] at hsat; exact (ok_inj hsat).symm
  subst hsat' hPv
  have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := hW))

/-- The `<RST>` branch. -/
theorem aogw_rst {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true) :
    reply = .None ∧ arrive.Conn.arrive_reset iR iM eR eM c sg.seq = ok c' := by
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_t hr] at h
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  have e := Prod.mk.inj (ok_inj h)
  exact ⟨e.1.symm, by rw [← e.2]; exact hd⟩

/-- Timestamps negotiated and no TSopt: dropped, the row as it was. -/
theorem aogw_missing {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm : missingStamp c sg = true) :
    reply = .None ∧ c' = c := by
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_f hr, hunsent] at h
  simp only [bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  obtain ⟨⟨s_st, b_st⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := stamps_match_eq c s_st b_st hsb
  simp only [uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  rw [ite_t (show ((match c.agreed.stamps with | .On => true | .Off => false) &&
      core.option.Option.is_none sg.stamps) = true from hm)] at h
  have e := Prod.mk.inj (ok_inj h)
  exact ⟨e.1.symm, by rw [← e.2]⟩

/-- PAWS rejects, or the segment is not acceptable and has no zero-window
allowance: an ACK is owed. -/
theorem aogw_checks {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm : missingStamp c sg = false) :
    ∃ L W isAcc ls,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      seq.lift_seq c.recv.next sg.seq = ok ls ∧
      (pawsRejects c sg = true →
        reply = .None ∧ c' = { c with owes := true, incarnation.ack_owed := true }) ∧
      (pawsRejects c sg = false → isAcc = false → zeroWindowAllow c sg W ls = false →
        let challenge : conn.Conn B E := { c with owes := true, incarnation.ack_owed := true }
        reply = .None ∧ ∃ crossed,
          (if sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
            arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
          else ok challenge) = ok crossed ∧
          arrive.Conn.time_wait_again iR iM eR eM crossed sg.flags sg.seq sg.text = ok c') := by
  aogw_prefix
  refine ⟨L, W, isAcc, ls, hL, hW', hacc, hls, fun hp => ?_, fun hp hna hnz => ?_⟩
  · rw [hp, Bool.true_or, ite_t rfl, ite_t rfl] at h
    have e := Prod.mk.inj (ok_inj h)
    exact ⟨e.1.symm, by rw [← e.2]⟩
  · have hcond := cond_true_of _ _ _ _ _ _ _ _ hp hna hnz
    rw [ite_t hcond, ite_f hp] at h
    simp only [lift, bind_ok] at h
    obtain ⟨crossed, hcrossed, h⟩ := bind_ok_inv h
    obtain ⟨d, hd, h⟩ := bind_ok_inv h
    have e := Prod.mk.inj (ok_inj h)
    exact ⟨e.1.symm, crossed, hcrossed, by rw [← e.2]; exact hd⟩

/-- The SYN check handled the segment: dropped, `arrive_open_syn`'s row. -/
theorem aogw_syn_handled {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true) :
    reply = .None ∧ arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c' := by
  aogw_prefix
  have hcond := cond_false_of _ _ _ _ _ _ _ _ hpass.1 (hpass.2 L W isAcc ls hL hW' hacc hls)
  rw [ite_f hcond, ite_t hsyn] at h
  obtain ⟨row, hrow, h⟩ := bind_ok_inv h
  obtain ⟨response, final⟩ := Prod.mk.inj (ok_inj h)
  exact ⟨response.symm, final ▸ hrow⟩

/- From the checks to the ACK stage on the `PostSyn` row `c1`. -/
set_option hygiene false in
local macro "aogw_to_ack" : tactic => `(tactic| (
  aogw_prefix
  have hcond := cond_false_of _ _ _ _ _ _ _ _ hpass.1 (hpass.2 L W isAcc ls hL hW' hacc hls)
  obtain ⟨hsyn, rfl⟩ := hpost
  rw [ite_f hcond, ite_f hsyn] at h))

/-- No `<ACK>`: the receive stops before applying CE. -/
theorem aogw_no_ack {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c1 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hpost : PostSyn iR iM eR eM c sg c1)
    (hna : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = false) :
    reply = .None ∧ c' = c1 := by
  aogw_to_ack
  rw [ite_f hna] at h
  obtain ⟨response, row⟩ := Prod.mk.inj (ok_inj h)
  exact ⟨response.symm, row.symm⟩

/-- A synchronized receive clears a pending keepalive. When idle timers are
off, the row already has no pending keepalive. -/
theorem heard_keep_alive_owed_no {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c next : conn.Conn B E) (now : U64)
    (idleOff : c.incarnation.idle = .Off → c.incarnation.keep_alive_owed = .No)
    (run : alive.Conn.heard iR iM eR eM c now = ok next) :
    next.incarnation.keep_alive_owed = .No := by
  obtain ⟨actual, executed, off, on⟩ :=
    TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM c now
  rw [run] at executed
  obtain rfl := ok_inj executed
  cases mode : c.incarnation.idle with
  | Off => rw [off mode]; exact idleOff mode
  | On =>
    obtain ⟨_, shape, _⟩ := on mode
    rw [shape]

/-- The native FIN step keeps the keepalive state after the peer is heard,
including entries from FIN-WAIT and duplicate FINs in TIME-WAIT. -/
theorem arrive_fin_keeps_keep_alive_owed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c next : conn.Conn B E) (bounded : c.incarnation.recv.next.val < seq.LIMIT.val)
    (state : c.incarnation.state = .FinWait1 ∨ c.incarnation.state = .FinWait2 ∨
      c.incarnation.state = .TimeWait)
    (run : arrive.Conn.arrive_fin iR iM eR eM c = ok next) :
    next.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed := by
  obtain ⟨actual, executed, duplicate, fresh⟩ :=
    TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
  rw [run] at executed
  obtain rfl := ok_inj executed
  cases already : c.incarnation.recv.fin with
  | true =>
    obtain ⟨restart, unchanged⟩ := duplicate already
    by_cases tw : c.incarnation.state = .TimeWait
    · obtain ⟨_, shape, _⟩ := restart tw
      rw [shape]
    · rw [unchanged tw]
  | false =>
    obtain ⟨_, _, _, _, _, _, finWait1, finWait2, stillWait⟩ := fresh already
    rcases state with wait1 | wait2 | tw
    · obtain ⟨unsent, sent⟩ := finWait1 wait1
      have stays (offKeep : c.incarnation.idle = .Off → next.incarnation.keep_alive_owed =
          c.incarnation.keep_alive_owed)
          (onKeep : c.incarnation.idle = .On → next.incarnation.keep_alive_owed =
          c.incarnation.keep_alive_owed) :
          next.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed := by
        cases mode : c.incarnation.idle with
        | Off => exact offKeep mode
        | On => exact onKeep mode
      cases fin : c.incarnation.send.fin with
      | None | Queued =>
        obtain ⟨off, on⟩ := unsent (by simp [fin])
        apply stays
        · intro mode
          rw [off mode]
        · intro mode
          obtain ⟨_, _, shape, _⟩ := on mode
          rw [shape]
      | Sent at_ =>
        obtain ⟨entered, stillClosing⟩ := sent at_ fin
        by_cases acked : c.incarnation.send.una.val > at_.val
        · obtain ⟨_, shape, _⟩ := entered acked
          rw [shape]
        · obtain ⟨off, on⟩ := stillClosing acked
          apply stays
          · intro mode
            rw [off mode]
          · intro mode
            obtain ⟨_, _, shape, _⟩ := on mode
            rw [shape]
    · obtain ⟨_, shape, _⟩ := finWait2 wait2
      rw [shape]
    · rw [stillWait (Or.inr (Or.inr (Or.inr tw)))]

/-- The ACK that enters TIME-WAIT from CLOSING is followed by `heard`. -/
theorem heard_after_closing_ack_clears_probe {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c waiting next : conn.Conn B E) (now : U64)
    (closing : c.incarnation.state = .Closing)
    (acked : ∃ at_ : U64, c.incarnation.send.fin = .Sent at_ ∧ at_.val < c.incarnation.send.una.val)
    (idleOff : c.incarnation.idle = .Off → c.incarnation.keep_alive_owed = .No)
    (afterAck : arrive.Conn.after_ack iR iM eR eM c = ok (.Go, waiting))
    (heard : alive.Conn.heard iR iM eR eM waiting now = ok next) :
    next.incarnation.keep_alive_owed = .No := by
  obtain ⟨step, actual, run, _, finCases⟩ :=
    TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM c
  rw [afterAck] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
  obtain ⟨at_, fin, acknowledged⟩ := acked
  obtain ⟨_, timers, shape, _⟩ := (finCases (by rw [fin]; exact acknowledged)).2.1 closing
  apply heard_keep_alive_owed_no iR iM eR eM waiting next now _ heard
  intro off
  rw [shape] at off ⊢
  exact idleOff off

/-- The FIN that enters TIME-WAIT keeps the probe state cleared by `heard`. -/
theorem heard_then_fin_clears_probe {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c heardRow finInput next : conn.Conn B E) (now : U64)
    (idleOff : c.incarnation.idle = .Off → c.incarnation.keep_alive_owed = .No)
    (heard : alive.Conn.heard iR iM eR eM c now = ok heardRow)
    (kept : finInput.incarnation.keep_alive_owed = heardRow.incarnation.keep_alive_owed)
    (bounded : finInput.incarnation.recv.next.val < seq.LIMIT.val)
    (state : finInput.incarnation.state = .FinWait1 ∨ finInput.incarnation.state = .FinWait2 ∨
      finInput.incarnation.state = .TimeWait)
    (fin : arrive.Conn.arrive_fin iR iM eR eM finInput = ok next) :
    next.incarnation.keep_alive_owed = .No :=
  (arrive_fin_keeps_keep_alive_owed iR iM eR eM finInput next bounded state fin).trans
    (kept.trans (heard_keep_alive_owed_no iR iM eR eM c heardRow now idleOff heard))

/-- The retained finish and urgent bookkeeping used by the text stage. -/
def recvColdText (cold : conn.RecvCold) : U64 × Bool × U64 :=
  (cold.early_fin, cold.urgent_signaled, cold.consumed)

/-- The queued reports and receive bookkeeping preserved around text handling. -/
def recvTextFields {B E : Type} (row : conn.Conn B E) : (U64 × Bool × U64) × conn.Reports :=
  (recvColdText row.recv_cold, row.reports)

private theorem heard_timer_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c final : conn.Conn B E) (run : alive.Conn.heard iR iM eR eM c c.now = ok final) :
    final.recv = c.recv ∧ final.timers.retransmit = c.timers.retransmit ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧ final.state = c.state ∧ final.recv_buffer = c.recv_buffer ∧
        final.early = c.early ∧ recvTextFields final = recvTextFields c ∧
      TextHostFrame c final ∧
      (TcpLayerTopInv.ColdMaskSound c → TcpLayerTopInv.ColdMaskSound final) ∧
      final.ecn.timer_hold = c.ecn.timer_hold ∧ final.reopen.from_tw = c.reopen.from_tw := by
  obtain ⟨actual, eq, off, on⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM c c.now
  rw [run] at eq
  obtain rfl := ok_inj eq
  cases idle : c.idle with
  | Off => rw [off idle]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩
  | On =>
    obtain ⟨tm, same, timer, _⟩ := on idle
    rw [same]; exact ⟨rfl, timer, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩

private theorem timestamp_timer_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c final : conn.Conn B E) (sg : arrive.Seg) (bounded : c.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.note_timestamp iR iM eR eM c sg = ok final) :
    final.timers.retransmit = c.timers.retransmit ∧ final.now = c.now ∧ final.rtt = c.rtt ∧
      final.recv = c.recv ∧ final.state = c.state ∧ final.recv_buffer = c.recv_buffer ∧
        final.early = c.early ∧ recvTextFields final = recvTextFields c ∧
      TextHostFrame c final ∧
      (TcpLayerTopInv.ColdMaskSound c → TcpLayerTopInv.ColdMaskSound final) ∧
      final.ecn.timer_hold = c.ecn.timer_hold ∧ final.reopen.from_tw = c.reopen.from_tw := by
  obtain ⟨actual, eq, shape⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
    iR iM eR eM c sg bounded
  rw [run] at eq
  obtain rfl := ok_inj eq
  cases stamps : sg.stamps with
  | none =>
    simp only [stamps] at shape
    rw [shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩
  | some pair =>
    rcases pair with ⟨value, echo⟩
    simp only [stamps] at shape
    obtain ⟨pos, _, shape⟩ := shape
    rw [shape]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩

/-- With `<ACK>`: `arrive_ack_with`; a `Step` other than `Go` ends the run. -/
theorem aogw_ack_with_text {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c1 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hpost : PostSyn iR iM eR eM c sg c1)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true) :
    ∃ step c2,
      arrive.Conn.arrive_ack_with iR iM eR eM c1 sg sack sack_len = ok (step, c2) ∧
      (step ≠ .Go → reply = stepReply step ∧ c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
      (step = .Go → reply = .None ∧
        (c'.state ≠ .Closed → c'.send.fin = .Queued → c'.owes = true) ∧
        ∃ textInput textOutput,
          arrive.Conn.arrive_text iR iM eR eM textInput sg bytes = ok textOutput ∧
          c'.timers.retransmit = textOutput.timers.retransmit ∧
          c'.now = textOutput.now ∧ c'.rtt = textOutput.rtt ∧
          (c2.recv.next.val < seq.LIMIT.val →
            textInput.timers.retransmit = c2.timers.retransmit ∧
            textInput.now = c2.now ∧ textInput.rtt = c2.rtt ∧
            textInput.recv = c2.recv ∧ textInput.state = c2.state ∧ textInput.recv_buffer = c2.recv_buffer ∧
        textInput.early = c2.early ∧ recvTextFields textInput = recvTextFields c2 ∧
            TextHostFrame c2 textInput ∧
            (TcpLayerTopInv.ColdMaskSound c2 → TcpLayerTopInv.ColdMaskSound textInput) ∧
            textInput.ecn.timer_hold = c2.ecn.timer_hold ∧
            textInput.reopen.from_tw = c2.reopen.from_tw) ∧
          c'.state = textOutput.state ∧
          (TcpLayerTopInv.ColdMaskSound textOutput → TcpLayerTopInv.ColdMaskSound c') ∧
          c'.recv = textOutput.recv ∧ c'.recv_buffer = textOutput.recv_buffer ∧
          c'.early = textOutput.early ∧ recvTextFields c' = recvTextFields textOutput ∧
          TextHostFrame textOutput c' ∧
          (textOutput.ack_owed = true → c'.ack_owed = true) ∧
          (c'.state ≠ .Closed → textOutput.ack_owed = true → c'.owes = true) ∧
          c'.ecn.timer_hold = textOutput.ecn.timer_hold) := by
  aogw_to_ack
  try rw [ite_t hya] at h
  obtain ⟨⟨step, c2⟩, hstep, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b6, hb6, h⟩ := bind_ok_inv h
  have hgo := step_match_eq step b6 hb6
  refine ⟨step, c2, hstep, fun hng => ?_, fun hg => ?_⟩
  · have hb6f : b6 = false := by
      cases hb : b6
      · rfl
      · exact absurd (hgo.mp hb) hng
    rw [ite_f hb6f] at h
    obtain ⟨b7, hb7, h⟩ := bind_ok_inv h
    obtain rfl := owes_of_ack_owed c2.ack_owed c2.owes b7 hb7
    cases step with
    | Go => exact absurd rfl hng
    | Drop =>
      have e' := Prod.mk.inj (ok_inj h)
      exact ⟨e'.1.symm, e'.2.symm⟩
    | Reset r =>
      have e' := Prod.mk.inj (ok_inj h)
      exact ⟨e'.1.symm, e'.2.symm⟩
  · rw [ite_t (hgo.mpr hg)] at h
    obtain ⟨c3, hheard, h⟩ := bind_ok_inv h
    obtain ⟨c4, htstamp, h⟩ := bind_ok_inv h
    obtain ⟨⟨e0, b7⟩, hecn, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨b8, -, h⟩ := bind_ok_inv h
    obtain ⟨es, hclear, h⟩ := bind_ok_inv h
    obtain ⟨b9, -, h⟩ := bind_ok_inv h
    obtain ⟨c5, hce, h⟩ := bind_ok_inv h
    obtain ⟨c6, htext, h⟩ := bind_ok_inv h
    obtain ⟨c7, hposted, h⟩ := bind_ok_inv h
    have entered (bounded : c2.recv.next.val < seq.LIMIT.val) :
        c5.timers.retransmit = c2.timers.retransmit ∧ c5.now = c2.now ∧ c5.rtt = c2.rtt ∧
        c5.recv = c2.recv ∧ c5.state = c2.state ∧ c5.recv_buffer = c2.recv_buffer ∧
        c5.early = c2.early ∧ recvTextFields c5 = recvTextFields c2 ∧
        TextHostFrame c2 c5 ∧
        (TcpLayerTopInv.ColdMaskSound c2 → TcpLayerTopInv.ColdMaskSound c5) ∧
        c5.ecn.timer_hold = c2.ecn.timer_hold ∧ c5.reopen.from_tw = c2.reopen.from_tw := by
      obtain ⟨hrecv, htimer, hnow, hrtt, hstate, hring, hearly, hfin, hhost, hsound, hhold, hreopen⟩ :=
        heard_timer_frame iR iM eR eM c2 c3 hheard
      have stamped : c4.timers.retransmit = c3.timers.retransmit ∧ c4.now = c3.now ∧ c4.rtt = c3.rtt ∧
          c4.recv = c3.recv ∧ c4.state = c3.state ∧ c4.recv_buffer = c3.recv_buffer ∧
        c4.early = c3.early ∧ recvTextFields c4 = recvTextFields c3 ∧
          TextHostFrame c3 c4 ∧
          (TcpLayerTopInv.ColdMaskSound c3 → TcpLayerTopInv.ColdMaskSound c4) ∧
          c4.ecn.timer_hold = c3.ecn.timer_hold ∧ c4.reopen.from_tw = c3.reopen.from_tw := by
        split at htstamp
        · obtain ⟨⟨stamp, on⟩, matched, htstamp⟩ := bind_ok_inv htstamp
          simp only [uncurry_apply_pair] at htstamp
          obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 stamp on matched
          cases agreed : c3.incarnation.agreed.stamps with
          | Off =>
            simp only [agreed, Bool.false_eq_true, ↓reduceIte] at htstamp
            have unchanged : { c3 with incarnation.agreed := { c3.incarnation.agreed with stamps := .Off } } = c3 := by
              rw [← agreed]
            rw [unchanged] at htstamp
            rw [← ok_inj htstamp]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩
          | On =>
            simp only [agreed, ↓reduceIte] at htstamp
            have unchanged : { c3 with incarnation.agreed := { c3.incarnation.agreed with stamps := .On } } = c3 := by
              rw [← agreed]
            rw [unchanged] at htstamp
            exact timestamp_timer_frame iR iM eR eM c3 c4 sg
              (by rw [hrecv]; exact bounded) htstamp
        · rw [← ok_inj htstamp]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩
      have clearedHold : es.timer_hold = c4.ecn.timer_hold := by
        split at hclear <;> rw [← ok_inj hclear]
      have marked : c5.timers.retransmit = c4.timers.retransmit ∧ c5.now = c4.now ∧ c5.rtt = c4.rtt ∧
          c5.recv = c4.recv ∧ c5.state = c4.state ∧ c5.recv_buffer = c4.recv_buffer ∧
        c5.early = c4.early ∧ recvTextFields c5 = recvTextFields c4 ∧
          TextHostFrame c4 c5 ∧
          (TcpLayerTopInv.ColdMaskSound c4 → TcpLayerTopInv.ColdMaskSound c5) ∧
          c5.ecn.timer_hold = c4.ecn.timer_hold ∧ c5.reopen.from_tw = c4.reopen.from_tw := by
        split at hce
        · obtain ⟨mask, eq, deferred, sound⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec
            iR iM eR eM { c4 with
              incarnation.agreed := { c4.incarnation.agreed with ecn := e0 }
              incarnation.ecn := { es with ece_owed := true } }
          rw [hce] at eq
          obtain rfl := ok_inj eq
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, deferred⟩, fun _ => sound, clearedHold, rfl⟩
        · rw [← ok_inj hce]
          have agreed : e0 = c4.incarnation.agreed.ecn := (ecn_match_eq c4 e0 b7 hecn).1
          rw [agreed]
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, clearedHold, rfl⟩
          split at hclear
          · rw [← ok_inj hclear]
            exact TcpLayerTopCloseArriveSyncSpec.cold_mask_clear_ece
          · rw [← ok_inj hclear]
            exact id
      obtain ⟨stimer, snow, srtt, srecv, sstate, sring, searly, sfin, shost, ssound, shold, sreopen⟩ := stamped
      obtain ⟨mtimer, mnow, mrtt, mrecv, mstate, mring, mearly, mfin, mhost, msound, mhold, mreopen⟩ := marked
      exact ⟨mtimer.trans (stimer.trans htimer), mnow.trans (snow.trans hnow),
        mrtt.trans (srtt.trans hrtt), mrecv.trans (srecv.trans hrecv), mstate.trans (sstate.trans hstate),
        mring.trans (sring.trans hring), mearly.trans (searly.trans hearly), mfin.trans (sfin.trans hfin),
        (hhost.trans shost).trans mhost,
        fun sound => msound (ssound (hsound sound)), mhold.trans (shold.trans hhold), mreopen.trans (sreopen.trans hreopen)⟩
    have posted : c7.timers.retransmit = c6.timers.retransmit ∧
        c7.now = c6.now ∧ c7.rtt = c6.rtt ∧ c7.incarnation.state = c6.incarnation.state ∧
        (TcpLayerTopInv.ColdMaskSound c6 → TcpLayerTopInv.ColdMaskSound c7) ∧
        c7.recv = c6.recv ∧ c7.recv_buffer = c6.recv_buffer ∧ c7.early = c6.early ∧
        recvTextFields c7 = recvTextFields c6 ∧ TextHostFrame c6 c7 ∧
        (c6.ack_owed = true → c7.ack_owed = true) ∧
        c7.ecn.timer_hold = c6.ecn.timer_hold := by
      split at hposted
      · rw [← ok_inj hposted]
        exact ⟨rfl, rfl, rfl, rfl, id, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl⟩
      · cases hs : c6.incarnation.state <;>
          simp only [hs, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hposted <;>
          rw [← ok_inj hposted] <;>
          refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
            (fun owed => by first | rfl | exact owed), rfl⟩ <;>
          intro sound <;>
          simpa only [TcpLayerTopInv.ColdMaskSound, TcpLayerTopInv.coldTx, TcpLayerTopInv.coldRx,
            conn.Conn.state, hs] using sound
    obtain ⟨⟨s1, b10⟩, hs1, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have selected : s1 = c7.incarnation.state ∧ (b10 = true → s1 = .Closed) := by
      cases hs : c7.incarnation.state <;> simp only [hs] at hs1 <;>
        (obtain ⟨he, hb⟩ := Prod.mk.inj (ok_inj hs1); exact ⟨he.symm, by simp [← he, ← hb]⟩)
    have hclosed := selected.2
    split at h
    · rename_i hb
      obtain ⟨hr, hc⟩ := Prod.mk.inj (ok_inj h)
      refine ⟨hr.symm, (fun hn _ => ?_), c5, c6, htext, ?_, ?_, ?_, entered, ?_, ?_⟩
      · exact (hn (by rw [← hc]; exact hclosed hb)).elim
      · rw [← hc]; exact posted.1
      · rw [← hc]; exact posted.2.1
      · rw [← hc]; exact posted.2.2.1
      · rw [← hc]; exact selected.1.trans posted.2.2.2.1
      · rw [← hc, selected.1]
        obtain ⟨_, _, _, _, sound, recv, buffer, early, marker, host, ack, hold⟩ := posted
        exact ⟨sound, recv, buffer, early, marker,
          ⟨host.generation, host.ends, host.clock, host.advice, host.deferred⟩, ack,
          (fun live _ => (live (selected.1.symm.trans (hclosed hb))).elim), hold⟩
    · obtain ⟨i1, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨fn, b11⟩, hfin, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have hqueued : fn = .Queued → b11 = false := by
        cases hf : c7.incarnation.send.fin <;> simp only [hf] at hfin <;>
          (obtain ⟨he, hb⟩ := Prod.mk.inj (ok_inj hfin); simp [← he, ← hb, hf])
      obtain ⟨⟨rs, b12⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨ka, b13⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨hr, hc⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨hr.symm, (fun _ _ => by rw [← hc]), c5, c6, htext, ?_, ?_, ?_, entered, ?_, ?_⟩
        · rw [← hc]; exact posted.1
        · rw [← hc]; exact posted.2.1
        · rw [← hc]; exact posted.2.2.1
        · rw [← hc]; exact selected.1.trans posted.2.2.2.1
        · rw [← hc, selected.1]
          obtain ⟨_, _, _, _, sound, recv, buffer, early, marker, host, ack, hold⟩ := posted
          exact ⟨sound, recv, buffer, early, marker,
            ⟨host.generation, host.ends, host.clock, host.advice, host.deferred⟩, ack, (fun _ _ => rfl), hold⟩
      · rename_i hnot
        obtain ⟨hr, hc⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨hr.symm, (fun _ hq => ?_), c5, c6, htext, ?_, ?_, ?_, entered, ?_, ?_⟩
        · have hb := hqueued (by rw [← hc] at hq; exact hq)
          simp [hb] at hnot
        · rw [← hc]; exact posted.1
        · rw [← hc]; exact posted.2.1
        · rw [← hc]; exact posted.2.2.1
        · rw [← hc]; exact selected.1.trans posted.2.2.2.1
        · rw [← hc, selected.1]
          obtain ⟨_, _, _, _, sound, recv, buffer, early, marker, host, ack, hold⟩ := posted
          exact ⟨sound, recv, buffer, early, marker,
            ⟨host.generation, host.ends, host.clock, host.advice, host.deferred⟩, ack, (fun _ acked => by
            have owed : c7.incarnation.ack_owed = true := ack acked
            simp [owed] at hnot), hold⟩

theorem aogw_ack {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c1 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hpost : PostSyn iR iM eR eM c sg c1)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true) :
    ∃ step c2,
      arrive.Conn.arrive_ack_with iR iM eR eM c1 sg sack sack_len = ok (step, c2) ∧
      (step ≠ .Go → reply = stepReply step ∧ c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
      (step = .Go → reply = .None ∧
        (c'.state ≠ .Closed → c'.send.fin = .Queued → c'.owes = true)) := by
  obtain ⟨step, row, run, stopped, continued⟩ :=
    aogw_ack_with_text iR iM eR eM c sg bytes sack sack_len ce reply c' c1
      h hr hunsent hm hpass hpost hya
  exact ⟨step, row, run, stopped, fun go => ⟨(continued go).1, (continued go).2.1⟩⟩

#print axioms aogw_ack_with_text
#print axioms aogw_rst
#print axioms aogw_missing
#print axioms aogw_checks
#print axioms aogw_syn_handled
#print axioms aogw_no_ack
#print axioms aogw_ack

end TcpLayerTopDataGeneralOpenBranch

namespace TcpLayerTopDataGeneralGo

section GoTail

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass zeroWindowAllow)

private theorem stamps_match_eq {B E : Type} (c : conn.Conn B E) (s : conn.Stamps) (b : Bool)
    (h : (match c.agreed.stamps with
          | conn.Stamps.Off => (ok (conn.Stamps.Off, false) : Result (conn.Stamps × Bool))
          | conn.Stamps.On => ok (conn.Stamps.On, true)) = ok (s, b)) :
    s = c.agreed.stamps ∧ b = (match c.agreed.stamps with | .On => true | .Off => false) := by
  cases hst : c.agreed.stamps <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); exact ⟨e.1.symm, by simp [e.2]⟩)

private theorem ecn_match_eq {B E : Type} (c : conn.Conn B E) (e : conn.Ecn) (b : Bool)
    (h : (match c.agreed.ecn with
          | conn.Ecn.Off => (ok (conn.Ecn.Off, false) : Result (conn.Ecn × Bool))
          | conn.Ecn.On => ok (conn.Ecn.On, true)) = ok (e, b)) :
    e = c.agreed.ecn ∧ (b = true ↔ c.agreed.ecn = .On) := by
  cases hst : c.agreed.ecn <;> simp only [hst] at h <;>
    (have e' := Prod.mk.inj (ok_inj h); refine ⟨e'.1.symm, ?_⟩; rw [← e'.2]; simp)

private theorem step_match_eq (step : arrive.Step) (b : Bool)
    (h : (match step with
          | arrive.Step.Go => (ok true : Result Bool)
          | arrive.Step.Drop => ok false
          | arrive.Step.Reset _ => ok false) = ok b) :
    (b = true ↔ step = .Go) := by
  cases step <;> simp only at h <;> rw [← ok_inj h] <;> simp

private theorem ite_t {α : Type} {p : Bool} {a b : α} (h : p = true) :
    (if p = true then a else b) = a := by rw [h]; rfl

private theorem ite_f {α : Type} {p : Bool} {a b : α} (h : p = false) :
    (if p = true then a else b) = b := by rw [h]; rfl

private theorem cond_false_of (P acc syn ack urg w0 e1 e2 : Bool)
    (hp : P = false)
    (hgo : acc = true ∨ ((w0 && !syn) && ((e1 && (ack || urg)) || (e2 && ack))) = true) :
    (P || (decide (¬ acc = true) && decide (¬
      ((w0 && decide (¬ syn = true)) && ((e1 && (ack || urg)) || (e2 && ack))) = true))) = false := by
  subst hp
  revert hgo
  cases acc <;> cases syn <;> cases ack <;> cases urg <;> cases w0 <;> cases e1 <;> cases e2 <;>
    decide

/-- ECN is on (`agreed.ecn`). -/
def ecnB (e : conn.Ecn) : Bool := match e with | .On => true | .Off => false

private theorem ecn_bool_eq {e : conn.Ecn} {b : Bool} (h : b = true ↔ e = .On) : b = ecnB e := by
  cases b <;> cases e
  · rfl
  · exact absurd rfl (fun hh => Bool.false_ne_true (h.mpr hh))
  · exact absurd (h.mp rfl) (fun hh => by cases hh)
  · rfl

private theorem state_match_eq {B E : Type} (c : conn.Conn B E) (s : conn.State) (b : Bool)
    (h : (match c.state with
          | conn.State.Closed => (ok (conn.State.Closed, true) : Result (conn.State × Bool))
          | conn.State.Listen => ok (conn.State.Listen, false)
          | conn.State.SynSent => ok (conn.State.SynSent, false)
          | conn.State.SynReceived => ok (conn.State.SynReceived, false)
          | conn.State.Established => ok (conn.State.Established, false)
          | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
          | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
          | conn.State.CloseWait => ok (conn.State.CloseWait, false)
          | conn.State.Closing => ok (conn.State.Closing, false)
          | conn.State.LastAck => ok (conn.State.LastAck, false)
          | conn.State.TimeWait => ok (conn.State.TimeWait, false)) = ok (s, b)) :
    s = c.state ∧ (b = true ↔ c.state = .Closed) := by
  cases hst : c.state <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; simp)

private theorem fin_match_eq {B E : Type} (c : conn.Conn B E) (f : conn.Fin) (b : Bool)
    (h : (match c.send.fin with
          | conn.Fin.None => (ok (conn.Fin.None, true) : Result (conn.Fin × Bool))
          | conn.Fin.Queued => ok (conn.Fin.Queued, false)
          | conn.Fin.Sent _ => ok (c.send.fin, false)) = ok (f, b)) :
    f = c.send.fin ∧ b = (match c.send.fin with | .None => true | _ => false) := by
  cases hst : c.send.fin <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; simp)

private theorem resend_match_eq {B E : Type} (c : conn.Conn B E) (r : conn.Resend) (b : Bool)
    (h : (match c.resend with
          | conn.Resend.No => (ok (conn.Resend.No, true) : Result (conn.Resend × Bool))
          | conn.Resend.First => ok (conn.Resend.First, false)
          | conn.Resend.Lost => ok (conn.Resend.Lost, false)) = ok (r, b)) :
    r = c.resend ∧ b = (match c.resend with | .No => true | _ => false) := by
  cases hst : c.resend <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; exact ⟨rfl, rfl⟩)

private theorem ka_match_eq {B E : Type} (c : conn.Conn B E) (k : conn.KeepAlive) (b : Bool)
    (h : (match c.keep_alive_owed with
          | conn.KeepAlive.No => (ok (conn.KeepAlive.No, false) : Result (conn.KeepAlive × Bool))
          | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)) = ok (k, b)) :
    k = c.keep_alive_owed ∧ b = (match c.keep_alive_owed with | .Owed => true | .No => false) := by
  cases hst : c.keep_alive_owed <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; exact ⟨rfl, rfl⟩)

/-- What raises `owes` at the end of the `Go` tail, from the row `c` and its
`unsent()` value `u`: an ACK owed, unsent octets, a FIN queued or sent, a
resend owed, a keep-alive owed, or our SYN not sent. -/
def tailOwes {B E : Type} (c : conn.Conn B E) (u : U64) : Bool :=
  c.ack_owed || decide (u.val > 0) ||
    (match c.send.fin with | .None => false | _ => true) ||
    (match c.resend with | .No => false | _ => true) ||
    (match c.keep_alive_owed with | .Owed => true | .No => false) ||
    decide (c.send.next = c.send.iss)

/-- The ECN state the `Go` tail leaves on row `c` before the text: `<CWR>`
clears `ece_owed` when ECN is on. -/
def tailEcn {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) : conn.EcnState :=
  if ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr then { c.ecn with ece_owed := false }
  else c.ecn

/-- The `Go` tail of `arrive_open_general_with` on a segment without `<RST>`
or SYN, with `<ACK>`, past the first checks, whose ACK check answered `Go`
from `c2`: `heard`, then `note_timestamp` when the segment is acceptable and
Timestamps are on, then the ECN steps (`<CWR>` clears `ece_owed`; an IP CE
mark sets it when ECN is on), then `arrive_text`. On an acceptable segment
the run ends with `owes` raised by `tailOwes`, unless the text closed the
row. -/
theorem aogw_go_tail {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ L W isAcc c3 c4 c5 c6,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (isAcc = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((isAcc = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (isAcc = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
      ((ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (isAcc = true → reply = .None ∧
        (c6.state = .Closed → c' = c6) ∧
        (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u })) := by
  have hunsent := TcpLayerSackEcn.syn_ack_unsent_false_of_ack_go iR iM eR eM c c2 sg sack sack_len hgo
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_f hr, hunsent] at h
  simp only [bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  obtain ⟨⟨s_st, b_st⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := stamps_match_eq c s_st b_st hsb
  simp only [uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  rw [ite_f (show ((match c.agreed.stamps with | .On => true | .Off => false) &&
      core.option.Option.is_none sg.stamps) = false from hm)] at h
  obtain ⟨L, hL, h⟩ := bind_ok_inv h
  obtain ⟨P, hP, h⟩ := bind_ok_inv h
  have hPv : P = pawsRejects c sg := by
    rw [paws_rejects_eq] at hP; exact (ok_inj hP).symm
  obtain ⟨W, hW, h⟩ := bind_ok_inv h
  obtain ⟨isAcc, hacc, h⟩ := bind_ok_inv h
  obtain ⟨ls, hls, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨sat, hsat, h⟩ := bind_ok_inv h
  rw [has_syn] at hb3
  rw [has_ack] at hb4
  rw [has_urg] at hb5
  obtain rfl := ok_inj hb3
  obtain rfl := ok_inj hb4
  obtain rfl := ok_inj hb5
  have hsat' : sat = core.num.U64.saturating_add c.recv.next 1#u64 := by
    simp only [lift] at hsat; exact (ok_inj hsat).symm
  subst hsat' hPv
  have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := hW
  have hcond := cond_false_of _ _ _ _ _ _ _ _ hpass.1 (hpass.2 L W isAcc ls hL hW' hacc hls)
  rw [ite_f hcond, ite_f hsyn, ite_t hya] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨step, c2'⟩, hstep, h⟩ := bind_ok_inv h
  rw [hgo] at hstep
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (ok_inj hstep)
  subst hs1 hs2
  simp only [uncurry_apply_pair] at h
  obtain ⟨b6, hb6, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj hb6
  try rw [ite_t (rfl : true = true)] at h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
  obtain ⟨⟨e0, b7⟩, he0, h⟩ := bind_ok_inv h
  obtain ⟨rfl, hb7⟩ := ecn_match_eq c4 e0 b7 he0
  simp only [uncurry_apply_pair] at h
  obtain ⟨b8, hb8, h⟩ := bind_ok_inv h
  rw [has_cwr] at hb8
  obtain rfl := ok_inj hb8
  obtain ⟨es, hes, h⟩ := bind_ok_inv h
  obtain ⟨b9, hb9, h⟩ := bind_ok_inv h
  obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
  obtain ⟨c6, hc6, h⟩ := bind_ok_inv h
  obtain ⟨c7, hc7, h⟩ := bind_ok_inv h
  have hb7' : b7 = ecnB c4.agreed.ecn := ecn_bool_eq hb7
  have hb9' : b9 = ecnB c4.agreed.ecn := by
    cases hx : c4.agreed.ecn <;> simp only [hx] at hb9 <;> exact (ok_inj hb9).symm
  have hes' : es = tailEcn c4 sg := by
    rw [hb7'] at hes
    unfold tailEcn
    cases hc : (ecnB c4.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr)
    · rw [ite_f hc] at hes; exact (ok_inj hes).symm
    · rw [ite_t hc] at hes; exact (ok_inj hes).symm
  subst hes'
  refine ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW', hacc, hc3, fun hA hS => ?_, fun hA => ?_,
    fun hA hce he => ?_, fun hce => ?_, hc6, fun hA => ?_⟩
  · rw [ite_t hA] at hc4
    obtain ⟨⟨s1, b10⟩, hsb, hc4⟩ := bind_ok_inv hc4
    obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 s1 b10 hsb
    simp only [uncurry_apply_pair] at hc4
    change (if (match c3.agreed.stamps with | .On => true | .Off => false) = true then
      arrive.Conn.note_timestamp iR iM eR eM c3 sg else ok c3) = ok c4 at hc4
    rw [hS] at hc4
    exact hc4
  · cases hI : isAcc
    · rw [hI] at hc4; exact (ok_inj hc4).symm
    · have hS := hA hI
      rw [ite_t hI] at hc4
      obtain ⟨⟨s1, b10⟩, hsb, hc4⟩ := bind_ok_inv hc4
      obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 s1 b10 hsb
      simp only [uncurry_apply_pair] at hc4
      change (if (match c3.agreed.stamps with | .On => true | .Off => false) = true then
        arrive.Conn.note_timestamp iR iM eR eM c3 sg else ok c3) = ok c4 at hc4
      rw [hS] at hc4
      exact (ok_inj hc4).symm
  · rw [hb9', ite_t (show (ce && isAcc && ecnB c4.agreed.ecn) = true by
      rw [hce, hA, he]; rfl)] at hc5
    exact hc5
  · have hoff : (ce && isAcc && ecnB c4.agreed.ecn) = false := by
      cases hce' : ce
      · rfl
      · rw [hce hce']
        cases isAcc <;> rfl
    rw [hb9', ite_f hoff] at hc5
    exact (ok_inj hc5).symm
  · rw [ite_t hA] at hc7
    obtain rfl := ok_inj hc7
    obtain ⟨⟨s1, b10⟩, hs1, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, hb10⟩ := state_match_eq c6 s1 b10 hs1
    cases hb : b10
    · rw [hb] at hb10 h
      try rw [ite_f (rfl : false = false)] at h
      have hncl : c6.state ≠ .Closed := fun hh => Bool.false_ne_true (hb10.mpr hh)
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨⟨f, b11⟩, hf, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨r, b12⟩, hrr, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨ka, b13⟩, hka, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, hb11⟩ := fin_match_eq c6 f b11 hf
      obtain ⟨rfl, hb12⟩ := resend_match_eq c6 r b12 hrr
      obtain ⟨rfl, hb13⟩ := ka_match_eq c6 ka b13 hka
      have hcnd : ((((((c6.ack_owed || decide (i1 > 0#u64)) || decide ¬ b11 = true) ||
          decide ¬ b12 = true) || b13) || decide (c6.send.next = c6.send.iss))) = tailOwes c6 i1 := by
        rw [hb11, hb12, hb13]; unfold tailOwes
        cases c6.send.fin <;> cases c6.resend <;> cases c6.keep_alive_owed <;> simp
      refine ⟨?_, fun hc => absurd hc hncl, fun _ => ⟨i1, hi1, ?_⟩⟩
      · split at h <;> exact (Prod.mk.inj (ok_inj h)).1.symm
      · split at h
        next hc =>
          rw [hcnd] at hc
          rw [hc, Bool.or_true]
          exact (Prod.mk.inj (ok_inj h)).2.symm
        next hc =>
          rw [hcnd] at hc
          rw [Bool.eq_false_iff.mpr hc, Bool.or_false]
          exact (Prod.mk.inj (ok_inj h)).2.symm
    · rw [hb] at hb10 h
      try rw [ite_t (rfl : true = true)] at h
      have hcl : c6.state = .Closed := hb10.mp rfl
      have e := Prod.mk.inj (ok_inj h)
      exact ⟨e.1.symm, fun _ => e.2.symm, fun hn => absurd hcl hn⟩

/-- `TcpLayerTopCloseArriveClosingGoStep.aogw_go_tail_keep` with the final row exact: for an
acceptable segment or one with the zero-window allowance (RFC 9293 §3.10.7.4, first check:
"special allowance should be made to accept valid ACKs"), unless the text closed the row, no
reply and the final row is the text stage's row but for the ACK owed (an unacceptable segment
owes an ACK) and `owes`; an ACK owed or our FIN queued or sent raises `owes`, and an unacceptable
segment leaves the ACK owed and `owes` raised. -/
theorem aogw_go_tail_shape_full {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ L W isAcc c3 c4 c5 c6,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (isAcc = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((isAcc = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (isAcc = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
      ((isAcc = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (c6.state ≠ .Closed → reply = .None ∧
        c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } ∧
        (c6.incarnation.ack_owed = true →
          c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        (c6.send.fin ≠ .None → c'.owes = true) ∧
        (isAcc = false → c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        ((c6.owes = true ∨
            c6.send.next.val - c6.send.una.val < c6.send_buffer.len.val) → c'.owes = true)) ∧
      (c6.state = .Closed → reply = .None ∧ c' = c6) := by
  have hunsent := TcpLayerSackEcn.syn_ack_unsent_false_of_ack_go iR iM eR eM c c2 sg sack sack_len hgo
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_f hr, hunsent] at h
  simp only [bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  obtain ⟨⟨s_st, b_st⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := stamps_match_eq c s_st b_st hsb
  simp only [uncurry_apply_pair] at h
  rw [ite_f (show ((match c.agreed.stamps with | .On => true | .Off => false) &&
      core.option.Option.is_none sg.stamps) = false from hm)] at h
  obtain ⟨L, hL, h⟩ := bind_ok_inv h
  obtain ⟨P, hP, h⟩ := bind_ok_inv h
  have hPv : P = pawsRejects c sg := by
    rw [paws_rejects_eq] at hP; exact (ok_inj hP).symm
  obtain ⟨W, hW, h⟩ := bind_ok_inv h
  obtain ⟨isAcc, hacc, h⟩ := bind_ok_inv h
  obtain ⟨ls, hls, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨sat, hsat, h⟩ := bind_ok_inv h
  rw [has_syn] at hb3
  rw [has_ack] at hb4
  rw [has_urg] at hb5
  obtain rfl := ok_inj hb3
  obtain rfl := ok_inj hb4
  obtain rfl := ok_inj hb5
  have hsat' : sat = core.num.U64.saturating_add c.recv.next 1#u64 := by
    simp only [lift] at hsat; exact (ok_inj hsat).symm
  subst hsat' hPv
  have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := hW
  have hcond := cond_false_of _ _ _ _ _ _ _ _ hpass.1 (hpass.2 L W isAcc ls hL hW' hacc hls)
  rw [ite_f hcond, ite_f hsyn, ite_t hya] at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨step, c2'⟩, hstep, h⟩ := bind_ok_inv h
  rw [hgo] at hstep
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (ok_inj hstep)
  subst hs1 hs2
  simp only [uncurry_apply_pair] at h
  obtain ⟨b6, hb6, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj hb6
  try rw [ite_t (rfl : true = true)] at h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
  obtain ⟨⟨e0, b7⟩, he0, h⟩ := bind_ok_inv h
  obtain ⟨rfl, hb7⟩ := ecn_match_eq c4 e0 b7 he0
  simp only [uncurry_apply_pair] at h
  obtain ⟨b8, hb8, h⟩ := bind_ok_inv h
  rw [has_cwr] at hb8
  obtain rfl := ok_inj hb8
  obtain ⟨es, hes, h⟩ := bind_ok_inv h
  obtain ⟨b9, hb9, h⟩ := bind_ok_inv h
  obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
  obtain ⟨c6, hc6, h⟩ := bind_ok_inv h
  obtain ⟨c7, hc7, hrest⟩ := bind_ok_inv h
  have hb7' : b7 = ecnB c4.agreed.ecn := ecn_bool_eq hb7
  have hb9' : b9 = ecnB c4.agreed.ecn := by
    cases hx : c4.agreed.ecn <;> simp only [hx] at hb9 <;> exact (ok_inj hb9).symm
  have hes' : es = tailEcn c4 sg := by
    rw [hb7'] at hes
    unfold tailEcn
    cases hc : (ecnB c4.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr)
    · rw [ite_f hc] at hes; exact (ok_inj hes).symm
    · rw [ite_t hc] at hes; exact (ok_inj hes).symm
  subst hes'
  refine ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW', hacc, hc3, fun hA hS => ?_, fun hA => ?_,
    fun hA hce he => ?_, fun hce => ?_, hc6, fun hncl6 => ?_, fun hcl6 => ?_⟩
  · rw [ite_t hA] at hc4
    obtain ⟨⟨s1, b10⟩, hsb, hc4⟩ := bind_ok_inv hc4
    obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 s1 b10 hsb
    simp only [uncurry_apply_pair] at hc4
    change (if (match c3.agreed.stamps with | .On => true | .Off => false) = true then
      arrive.Conn.note_timestamp iR iM eR eM c3 sg else ok c3) = ok c4 at hc4
    rw [hS] at hc4
    exact hc4
  · cases hI : isAcc
    · rw [hI] at hc4; exact (ok_inj hc4).symm
    · have hS := hA hI
      rw [ite_t hI] at hc4
      obtain ⟨⟨s1, b10⟩, hsb, hc4⟩ := bind_ok_inv hc4
      obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 s1 b10 hsb
      simp only [uncurry_apply_pair] at hc4
      change (if (match c3.agreed.stamps with | .On => true | .Off => false) = true then
        arrive.Conn.note_timestamp iR iM eR eM c3 sg else ok c3) = ok c4 at hc4
      rw [hS] at hc4
      exact (ok_inj hc4).symm
  · rw [hb9', ite_t (show (ce && isAcc && ecnB c4.agreed.ecn) = true by
      rw [hce, hA, he]; rfl)] at hc5
    exact hc5
  · have hoff : (ce && isAcc && ecnB c4.agreed.ecn) = false := by
      cases hce' : ce
      · rfl
      · cases hI : isAcc
        · rfl
        · rw [hce hI hce']
          rfl
    rw [hb9', ite_f hoff] at hc5
    exact (ok_inj hc5).symm
  · -- `self7`: an unacceptable segment owes an ACK; the row is otherwise kept.
    have k7 : ∃ ao : Bool, c7 = { c6 with incarnation.ack_owed := ao } ∧
        (c6.incarnation.ack_owed = true → ao = true) ∧ (isAcc = false → ao = true) := by
      cases hA : isAcc
      · rw [ite_f hA] at hc7
        obtain ⟨⟨s1, b10⟩, hs1, hc7⟩ := bind_ok_inv hc7
        obtain ⟨rfl, hb10⟩ := state_match_eq c6 s1 b10 hs1
        try simp only [uncurry_apply_pair] at hc7
        obtain ⟨b11, hb11, hc7⟩ := bind_ok_inv hc7
        obtain rfl := ok_inj hc7
        -- `b11` is the kept `ack_owed` on a CLOSED row and `true` otherwise; the row is not CLOSED.
        cases b10
        · rw [ite_f rfl] at hb11
          have hb : b11 = true := (ok_inj hb11).symm
          exact ⟨b11, rfl, fun _ => hb, fun _ => hb⟩
        · exact absurd (hb10.mp rfl) hncl6
      · rw [ite_t hA] at hc7
        obtain rfl := ok_inj hc7
        exact ⟨c6.incarnation.ack_owed, rfl, fun h => h, fun h => by cases h⟩
    obtain ⟨ao, hk7, hao7, hout7⟩ := k7
    obtain ⟨⟨s1, b10⟩, hs1, h⟩ := bind_ok_inv hrest
    try simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, hb10⟩ := state_match_eq c7 s1 b10 hs1
    have hncl7 : c7.state ≠ .Closed := by rw [hk7]; exact hncl6
    cases hb : b10
    · rw [hb] at hb10 h
      try rw [ite_f (rfl : false = false)] at h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨⟨f, b11⟩, hf, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨⟨r, b12⟩, hrr, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨⟨ka, b13⟩, hka, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, hb11v⟩ := fin_match_eq c7 f b11 hf
      obtain ⟨rfl, -⟩ := resend_match_eq c7 r b12 hrr
      obtain ⟨rfl, -⟩ := ka_match_eq c7 ka b13 hka
      split at h
      · obtain ⟨hr1, hr2⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨hr1.symm, ?_, fun hao => ⟨?_, ?_⟩, fun _ => ?_, fun hI => ⟨?_, ?_⟩, fun _ => ?_⟩
        · rw [← hr2, hk7]
        · rw [← hr2, hk7]; exact hao7 hao
        · rw [← hr2]
        · rw [← hr2]
        · rw [← hr2, hk7]; exact hout7 hI
        · rw [← hr2]
        · rw [← hr2]
      · rename_i hcond
        obtain ⟨hr1, hr2⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨hr1.symm, ?_, fun hao => absurd ?_ hcond, fun hf6 => absurd ?_ hcond,
          fun hI => absurd ?_ hcond, fun hq => ?_⟩
        · rw [← hr2, hk7]
        · rw [hk7]; simp [hao7 hao]
        · -- our FIN queued or sent raises `owes`
          have hf7 : c7.send.fin ≠ .None := by rw [hk7]; exact hf6
          have hb : b11 = false := by
            rw [hb11v]
            cases hx : c7.send.fin with
            | None => exact absurd hx hf7
            | Queued => rfl
            | Sent _ => rfl
          simp [hb]
        · -- a segment outside the window owes an ACK
          rw [hk7]; simp [hout7 hI]
        · -- `owes` already raised stays raised; text not yet sent raises it
          rcases hq with ho | hu
          · rw [← hr2, hk7]; exact ho
          · exfalso
            apply hcond
            obtain ⟨u', hu', huv⟩ := TcpLayerTopDataFast.conn_unsent_spec iR iM eR eM
              { c7 with incarnation := { c7.incarnation with state := c7.state } }
            rw [hi1] at hu'
            have hiu : i1 = u' := ok_inj hu'
            rw [← hiu, hk7] at huv
            dsimp only at huv
            change c6.incarnation.send.next.val - c6.incarnation.send.una.val <
              c6.send_buffer.len.val at hu
            have h0 : (0#u64).val = 0 := rfl
            have hpos : i1 > 0#u64 := by
              show (0#u64).val < i1.val
              omega
            simp [hpos]
    · exact absurd (hb10.mp hb) hncl7
  · -- The text stage closed the row: no ACK is owed for it and the row is returned as it is.
    have k7 : c7 = c6 := by
      cases hA : isAcc
      · rw [ite_f hA] at hc7
        obtain ⟨⟨s1, b10⟩, hs1, hc7⟩ := bind_ok_inv hc7
        obtain ⟨rfl, hb10⟩ := state_match_eq c6 s1 b10 hs1
        try simp only [uncurry_apply_pair] at hc7
        obtain ⟨b11, hb11, hc7⟩ := bind_ok_inv hc7
        obtain rfl := ok_inj hc7
        cases b10
        · exact absurd (hb10.mpr hcl6) (by simp)
        · rw [ite_t rfl] at hb11
          obtain rfl := ok_inj hb11
          rfl
      · rw [ite_t hA] at hc7
        exact (ok_inj hc7).symm
    subst k7
    obtain ⟨⟨s1, b10⟩, hs1, h⟩ := bind_ok_inv hrest
    try simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, hb10⟩ := state_match_eq c7 s1 b10 hs1
    cases hb : b10
    · exact absurd (hb10.mpr hcl6) (by rw [hb]; simp)
    · rw [hb] at hb10 h
      try rw [ite_t (rfl : true = true)] at h
      have e := Prod.mk.inj (ok_inj h)
      exact ⟨e.1.symm, e.2.symm⟩

#print axioms aogw_go_tail_shape_full

/-- `aogw_go_tail_shape_full` without its CLOSED clause. -/
theorem aogw_go_tail_shape {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ L W isAcc c3 c4 c5 c6,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (isAcc = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((isAcc = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (isAcc = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
      ((isAcc = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (c6.state ≠ .Closed → reply = .None ∧
        c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } ∧
        (c6.incarnation.ack_owed = true →
          c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        (c6.send.fin ≠ .None → c'.owes = true) ∧
        (isAcc = false → c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        ((c6.owes = true ∨
            c6.send.next.val - c6.send.una.val < c6.send_buffer.len.val) → c'.owes = true)) := by
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, -⟩ :=
    aogw_go_tail_shape_full iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr hm hpass hsyn hya hgo
  exact ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩

#print axioms aogw_go_tail_shape

/-- The run of a segment the receive test does not accept ignores the CE mark: native
`arrive_open_general_with` honors CE only under `ce & is_acc` (RFC 3168 section 6.1.5: "the TCP
data receiver SHOULD ignore the CE codepoint on out-of-window packets"), so the run with `ce`
is the run with `false`. -/
theorem aogw_ce_untaken {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    {L W : U64}
    (hL : arrive.segment_length sg = ok L)
    (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
    (hacc : arrive.acceptable c.recv.next W sg.seq L = ok false) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len false := by
  -- `receive_window` reads RCV.NXT and the window edge, not the Timestamps setting.
  have hWs : ∀ st, conn.Conn.receive_window iR iM eR eM
      { c with incarnation := { c.incarnation with
        agreed := { c.incarnation.agreed with stamps := st } } } = ok W := by
    intro st
    obtain ⟨W1, h1, h1v⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM
      { c with incarnation := { c.incarnation with
        agreed := { c.incarnation.agreed with stamps := st } } }
    obtain ⟨W0, h0, h0v⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at h0
    obtain rfl := ok_inj h0
    rw [h1]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [h1v, h0v])
  unfold arrive.Conn.arrive_open_general_with
  cases hs : c.incarnation.agreed.stamps <;>
    simp only [hs, hL, hWs, hacc, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and]

#print axioms aogw_ce_untaken

/-- `aogw_go_tail` for any verdict of the receive test (`aogw_go_tail_shape`'s stages, guarded
by `isAcc`): an acceptable segment ends as `aogw_go_tail` reads it; one the zero-window allowance
let through ends, unless the text closed the row, with no reply in the text stage's row with an
ACK owed and `owes` raised. -/
theorem aogw_go_tail_any {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ L W isAcc c3 c4 c5 c6,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (isAcc = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((isAcc = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (isAcc = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
      ((isAcc = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (isAcc = true → reply = .None ∧
        (c6.state = .Closed → c' = c6) ∧
        (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u })) ∧
      (isAcc = false → reply = .None ∧
        (c6.state ≠ .Closed → c' = { c6 with incarnation.ack_owed := true, owes := true }) ∧
        (c6.state = .Closed → c' = c6)) := by
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail,
    hclosed⟩ :=
    aogw_go_tail_shape_full iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr hm hpass hsyn hya hgo
  refine ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, ?_, ?_⟩
  · intro hA
    obtain ⟨L', W', isAcc', c3', c4', c5', c6', hL', hW', hacc', hc3', hc4a', hc4b', hc5a', hc5b',
      hc6', htail'⟩ := aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr hm hpass
        hsyn hya hgo
    rw [hL] at hL'; obtain rfl := ok_inj hL'
    rw [hW] at hW'; obtain rfl := ok_inj hW'
    rw [hacc] at hacc'; obtain rfl := ok_inj hacc'
    rw [hc3] at hc3'; obtain rfl := ok_inj hc3'
    have e4 : c4' = c4 := by
      cases hs : c3.agreed.stamps
      · rw [hc4b' (fun _ => hs), hc4b (fun _ => hs)]
      · have a := hc4a' hA hs
        rw [hc4a hA hs] at a
        exact (ok_inj a).symm
    subst e4
    have e5 : c5' = c5 := by
      by_cases hce : ce = true ∧ c4'.agreed.ecn = .On
      · have a := hc5a' hA hce.1 hce.2
        rw [hc5a hA hce.1 hce.2] at a
        exact (ok_inj a).symm
      · have hoff : ce = true → c4'.agreed.ecn = .Off := by
          intro hc
          cases he : c4'.agreed.ecn
          · rfl
          · exact absurd ⟨hc, he⟩ hce
        rw [hc5b' hoff, hc5b (fun _ => hoff)]
    subst e5
    rw [hc6] at hc6'; obtain rfl := ok_inj hc6'
    exact htail' hA
  · intro hA
    by_cases hcl : c6.state = .Closed
    · exact ⟨(hclosed hcl).1, fun h => absurd hcl h, fun _ => (hclosed hcl).2⟩
    obtain ⟨hrep, hc'eq, -, -, hacked, -⟩ := htail hcl
    obtain ⟨hao, hows⟩ := hacked hA
    refine ⟨hrep, fun _ => ?_, fun h => absurd h hcl⟩
    have e := hc'eq
    rw [hao, hows] at e
    exact e

#print axioms aogw_go_tail_any

end GoTail

#print axioms aogw_go_tail

end TcpLayerTopDataGeneralGo
