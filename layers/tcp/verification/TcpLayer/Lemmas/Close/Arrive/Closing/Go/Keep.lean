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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Alive.HeardOff

/-! # Phase 3 (close): the processed row of a CLOSING or LAST-ACK arrival past the ACK check

RFC 9293 §3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment." LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." Seventh check (segment text), CLOSE-WAIT, CLOSING, LAST-ACK and
TIME-WAIT STATES: "This should not occur since a FIN has been received from
the remote side. Ignore the segment text." Eighth check (FIN), CLOSING and
LAST-ACK STATES: "Remain in the ... state."

The Rust runs the ESTABLISHED processing of the ACK (`arrive_ack_with`:
SND.UNA advance, window update, congestion and loss steps) on these rows; a
CLOSING row whose FIN the ACK covers enters TIME-WAIT there. The rest of the
`Go` tail (`heard`, `note_timestamp`, the ECN steps) runs as on ESTABLISHED,
and `arrive_text` takes no text: a FIN only owes an ACK (CLOSING, LAST-ACK)
or re-enters TIME-WAIT at the row's clock.

* `GoKeep`: what the `Go` tail keeps of the row: the state, the clock, the
  receiving side, the generation, the ends, the reports, the deferred bit and
  the negative advice owed. `heard_keep`, `note_timestamp_keep`,
  `arrive_text_fin_keep` (the text stage after the peer's FIN).
* `close_go_row`: on a CLOSE-WAIT, CLOSING or LAST-ACK row past the ACK check with an
  acceptable segment or one with the zero-window allowance, the row
  `arrive_open_general_with` leaves is CLOSE-WAIT, CLOSING, LAST-ACK or TIME-WAIT and
  keeps the clauses `ProcOut` reads of it.
* `aogw_go_tail_keep`: the `Go` tail of `arrive_open_general_with` for an
  acceptable segment or one with the zero-window allowance, the final row
  keeping what `GoKeep` lists (`TcpLayerTopDataGeneralGo.aogw_go_tail` gives
  the final row for an acceptable segment only).
* `zeroWindow_of_actionOk`: a segment outside the window that is processed
  has the zero-window allowance.
* `close_go_procOut`: the processed decision, with no out-of-order positions
  queued, meets `RecvOk` (`TcpLayerTopDataGeneralGoTextRecv.recvOk_go`), and
  `ProcOut` of the processed row holds given its `ProcRowOk`, through the reads of the receive and its reactions
  (`TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open`) and the host-step
  clauses (`TcpLayerTopDataGeneralGoAdvReact.procOut_of_adv`), the ESTABLISHED
  machinery stated for any open row.
* `closeGoStep_of_inputs`: `TcpLayerTopCloseArriveClosingGo.CloseGoStep` from
  `CloseGoInputs`, the items the Go machinery leaves named on ESTABLISHED too.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralOpenBranch

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoStep

open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

/-! ## What the `Go` tail keeps -/

section Keep

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The clauses of the row the `Go` tail keeps (the retransmission timer up to
re-entering TIME-WAIT). -/
structure GoKeep (x d : conn.Conn B E) : Prop where
  state : d.state = x.state
  now : d.now = x.now
  recv : d.recv = x.recv
  gen : d.generation = x.generation
  ends : d.ends = x.ends
  reports : d.reports = x.reports
  deferred : (d.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (x.cold_mask.val &&& conn.COLD_DEFERRED.val)
  advice : d.retrans.negative_advice_owed = x.retrans.negative_advice_owed
  /-- What the recovery record reads (`RowRecovery.of_tail`). -/
  keep : TcpLayerTopRowRecovery.TailKeep x d
  /-- The retransmission timer is kept, or the row is in TIME-WAIT with it off. -/
  timer : d.timers.retransmit = x.timers.retransmit ∨
    (d.state = .TimeWait ∧ d.timers.retransmit = seq.FAR)

theorem GoKeep.refl (x : conn.Conn B E) : GoKeep x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩

theorem GoKeep.trans {x y z : conn.Conn B E} (h1 : GoKeep x y) (h2 : GoKeep y z) : GoKeep x z :=
  ⟨h2.state.trans h1.state, h2.now.trans h1.now, h2.recv.trans h1.recv, h2.gen.trans h1.gen,
    h2.ends.trans h1.ends, h2.reports.trans h1.reports, h2.deferred.trans h1.deferred,
    h2.advice.trans h1.advice, h1.keep.trans h2.keep, by
      rcases h2.timer with e2 | ⟨t2, f2⟩
      · rcases h1.timer with e1 | ⟨t1, f1⟩
        · exact Or.inl (e2.trans e1)
        · exact Or.inr ⟨h2.state.trans t1, e2.trans f1⟩
      · exact Or.inr ⟨t2, f2⟩⟩

/-- The ECN echo step keeps the ECN timer hold. -/
theorem tailEcn_hold (c : conn.Conn B E) (sg : arrive.Seg) :
    (TcpLayerTopDataGeneralGo.tailEcn c sg).timer_hold = c.ecn.timer_hold := by
  unfold TcpLayerTopDataGeneralGo.tailEcn
  split <;> rfl

theorem heard_keep (x d : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM x now = ok d) : GoKeep x d := by
  obtain ⟨d', h', hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM x now
  rw [h] at h'
  obtain rfl := ok_inj h'
  cases hid : x.idle with
  | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
  | On =>
    obtain ⟨tm, heq, hret, -⟩ := hon hid
    rw [heq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Or.inl hret⟩

theorem note_timestamp_keep (x d : conn.Conn B E) (sg : arrive.Seg)
    (hlim : x.recv.next.val < seq.LIMIT.val)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) : GoKeep x d := by
  obtain ⟨d', h', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec iR iM eR eM x sg hlim
  rw [h] at h'
  obtain rfl := ok_inj h'
  revert hform
  cases sg.stamps with
  | none => intro hform; rw [hform]; exact GoKeep.refl _
  | some q =>
    rcases q with ⟨v, e⟩
    rintro ⟨pos, -, hform⟩
    rw [hform]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
    · exact GoKeep.refl _

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

/-- `arrive_text` on a CLOSE-WAIT, CLOSING, LAST-ACK or TIME-WAIT row after the
peer's FIN (RFC 9293 §3.10.7.4, seventh check: "Ignore the segment text"): no
text is taken, a FIN owes an ACK (and in TIME-WAIT re-enters it at the row's
clock), and the row keeps what `GoKeep` lists. -/
theorem arrive_text_fin_keep (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨
      c.state = .TimeWait)
    (hfin : c.recv.fin = true)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧ GoKeep c final := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rcases hst with h | h | h | h <;> rw [h]
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨position, lifted, positionValue⟩ := ok_of_spec
    (lift_seq_spec c.recv.next seg.seq (by rw [limit] at bounded; omega))
  have positionBound : position.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨textPosition, added, _⟩ := add_ok position
    (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; rw [limit] at bounded; omega)
  have pending : ∃ next : conn.Conn B E,
      (if (seg.flags &&& arrive.FIN) != 0#u8 then
        if c.recv.fin || (c.recv.next < c.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM c
        else ok { c with incarnation.ack_owed := true }
       else ok c) = ok next ∧ GoKeep c next := by
    obtain ⟨c', hrun, hdup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
    have hkeep : GoKeep c c' := by
      by_cases htw : c.incarnation.state = .TimeWait
      · obtain ⟨tm, hc', hret, -⟩ := (hdup hfin).1 htw
        rw [hc']
        exact ⟨htw.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          Or.inr ⟨rfl, hret⟩⟩
      · rw [(hdup hfin).2 htw]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · exact ⟨c', by simp only [fin, hfin, Bool.true_or, ↓reduceIte, hrun], hkeep⟩
    · exact ⟨c, by simp only [fin, Bool.false_eq_true, ↓reduceIte], GoKeep.refl _⟩
  obtain ⟨next, pendingRun, hkn⟩ := pending
  have execute : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if next.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM next else ok next) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (c.state, false))).trans ?_
    · exact stateRead
    simp only [bind_ok, uncurry_apply_pair, lifted, TcpLayerTopCloseArriveSpec.arrive_has_spec, lift,
      added, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have unchanged : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := by
      cases c; rfl
    simp only [unchanged, bind_ok, Bool.and_true, pendingRun]
  have hnr : ¬ (next.recv.next >= seq.LIMIT) := by
    rw [hkn.recv]; intro h
    have : seq.LIMIT.val ≤ c.recv.next.val := h
    omega
  exact ⟨next, by rw [execute]; simp only [hnr, ↓reduceIte], hkn⟩


/-- **`heard`, the Timestamps step and the ECN echo keep what `GoKeep` lists**
(the pre-text steps of the `Go` tail, as `aogw_go_tail_keep` and
`open_tail_frame` give them). -/
theorem pre_text_keep {c2 c3 c4 c5 : conn.Conn B E} {sg : arrive.Seg} {isAcc ce : Bool}
    (hlim : c2.recv.next.val < seq.LIMIT.val)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : isAcc = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : (isAcc = true → c3.agreed.stamps = .Off) → c4 = c3)
    (hc5a : isAcc = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn :=
          { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (isAcc = true → ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) :
    GoKeep c2 c5 := by
  have k3 : GoKeep c2 c3 := heard_keep iR iM eR eM c2 c3 c2.now hc3
  have k4 : GoKeep c3 c4 := by
    by_cases hs : isAcc = true ∧ c3.agreed.stamps = .On
    · exact note_timestamp_keep iR iM eR eM c3 c4 sg
        (by rw [k3.recv]; exact hlim) (hc4a hs.1 hs.2)
    · have hoff : isAcc = true → c3.agreed.stamps = .Off := fun hA => by
        cases he : c3.agreed.stamps with
        | Off => rfl
        | On => exact absurd ⟨hA, he⟩ hs
      rw [hc4b hoff]; exact GoKeep.refl _
  have k5 : GoKeep c4 c5 := by
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm, hmask, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm
      obtain rfl := ok_inj hm
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hmask, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        tailEcn_hold c4 sg⟩, Or.inl rfl⟩
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := fun hA hc => by
        cases he : c4.agreed.ecn with
        | Off => rfl
        | On => exact absurd ⟨hA, hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        tailEcn_hold c4 sg⟩, Or.inl rfl⟩
  exact (k3.trans k4).trans k5

end Keep

#print axioms heard_keep
#print axioms note_timestamp_keep
#print axioms arrive_text_fin_keep
#print axioms pre_text_keep

/-! ## The `Go` tail on any segment past the first checks -/

section Tail

open TcpLayerArrive (bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralGo (tailEcn ecnB tailOwes)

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

/-- `TcpLayerTopDataGeneralGo.aogw_go_tail` for an acceptable segment or one
with the zero-window allowance (RFC 9293 §3.10.7.4, first check: "special
allowance should be made to accept valid ACKs"): the run's steps up to the
text stage, and, unless the text closed the row, no reply and a final row
that keeps what `GoKeep` lists of the text stage's row (an unacceptable
segment owes an ACK, `arrive.rs`: "if !is_acc ... ack_owed = true"; the end
raises `owes`). -/
theorem aogw_go_tail_keep {B E : Type}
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
      (c6.state = .Closed → c'.state = .Closed) ∧
      (c6.state ≠ .Closed → reply = .None ∧ GoKeep c6 c') := by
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
    fun hA hce he => ?_, fun hce => ?_, hc6, fun hcl6 => ?_, fun hncl6 => ?_⟩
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
  · -- a closed text stage leaves the row closed
    have k7 : GoKeep c6 c7 := by
      cases hA : isAcc
      · rw [ite_f hA] at hc7
        obtain ⟨⟨s1, b10⟩, hs1, hc7⟩ := bind_ok_inv hc7
        obtain ⟨rfl, hb10⟩ := state_match_eq c6 s1 b10 hs1
        try simp only [uncurry_apply_pair] at hc7
        obtain ⟨b11, -, hc7⟩ := bind_ok_inv hc7
        obtain rfl := ok_inj hc7
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
      · rw [ite_t hA] at hc7
        obtain rfl := ok_inj hc7
        exact GoKeep.refl _
    obtain ⟨⟨s1, b10⟩, hs1, h⟩ := bind_ok_inv hrest
    try simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, hb10⟩ := state_match_eq c7 s1 b10 hs1
    have hcl7 : c7.state = .Closed := by rw [k7.state]; exact hcl6
    have hb : b10 = true := hb10.mpr hcl7
    subst hb
    try rw [ite_t (rfl : true = true)] at h
    obtain ⟨-, hr2⟩ := Prod.mk.inj (ok_inj h)
    rw [← hr2]
    exact hcl7
  · -- `self7`: an unacceptable segment owes an ACK; the row is otherwise kept.
    have k7 : GoKeep c6 c7 := by
      cases hA : isAcc
      · rw [ite_f hA] at hc7
        obtain ⟨⟨s1, b10⟩, hs1, hc7⟩ := bind_ok_inv hc7
        obtain ⟨rfl, hb10⟩ := state_match_eq c6 s1 b10 hs1
        try simp only [uncurry_apply_pair] at hc7
        obtain ⟨b11, -, hc7⟩ := bind_ok_inv hc7
        obtain rfl := ok_inj hc7
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
      · rw [ite_t hA] at hc7
        obtain rfl := ok_inj hc7
        exact GoKeep.refl _
    obtain ⟨⟨s1, b10⟩, hs1, h⟩ := bind_ok_inv hrest
    try simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, hb10⟩ := state_match_eq c7 s1 b10 hs1
    have hncl7 : c7.state ≠ .Closed := by rw [k7.state]; exact hncl6
    cases hb : b10
    · rw [hb] at hb10 h
      try rw [ite_f (rfl : false = false)] at h
      obtain ⟨i1, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨f, b11⟩, hf, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨⟨r, b12⟩, hrr, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨⟨ka, b13⟩, hka, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, -⟩ := fin_match_eq c7 f b11 hf
      obtain ⟨rfl, -⟩ := resend_match_eq c7 r b12 hrr
      obtain ⟨rfl, -⟩ := ka_match_eq c7 ka b13 hka
      split at h
      · obtain ⟨hr1, hr2⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨hr1.symm, ?_⟩
        rw [← hr2]
        exact k7.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
      · obtain ⟨hr1, hr2⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨hr1.symm, ?_⟩
        rw [← hr2]
        exact k7.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
    · exact absurd (hb10.mp hb) hncl7

end Tail

#print axioms aogw_go_tail_keep

/-! ## The native run on a CLOSING or LAST-ACK row past the ACK check -/

section Row

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem limit_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide

theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- On an open or SYN-RECEIVED row (its log in the synchronized or the
SYN-RECEIVED phase, not in TIME-WAIT), a segment outside the receive window
whose processing is right (`ActionOk` for `.process`) has the zero-window
allowance (RFC 9293 §3.10.7.4, first check: "If the RCV.WND is zero, no
segments will be acceptable, but special allowance should be made to accept
valid ACKs, URGs, and RSTs"). -/
theorem zeroWindow_of_actionOk (rb : Usize) (key : Std.Array U8 32#usize)
    {c : conn.Conn B E} {a : Agreed} {p : List Event}
    (hph : phase a p = .synchronized ∨ phase a p = .synReceived) (htw : timeWait a p = false)
    (t : Nat) (bts : Bytes) (arv : Arrival)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hact : ActionOk (tcpLocalConfigOf rb key) a p (openRx c t bts arv .process ceHon q samp))
    (hv : rxVerd c arv.segment = .outsideWindow)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) :
    rxRcvWnd c = 0 ∧
      ((arv.segment.header.seq = rxRcvNxt c ∧
          (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
       (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)) := by
  have hin : rxInWin c arv.segment = false := by
    cases h0 : rxInWin c arv.segment
    · rfl
    · exfalso
      unfold rxVerd at hv
      simp only [h0, ↓reduceIte] at hv
      split at hv
      · cases hv
      · split at hv <;> cases hv
  rw [TcpLayerTopDataGeneralRxAction.actionOk_sync_iff rb key a p _ hph htw] at hact
  dsimp only [openRx, Rx.seg] at hact
  simp only [hv, hin] at hact
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by rw [hrst]; simp),
    ite_eq_right (by simp)] at hact
  split at hact
  · rename_i hP
    obtain ⟨hw, -, hseq, hru⟩ := hP
    refine ⟨hw, Or.inl ⟨hseq, Or.inr ?_⟩⟩
    rcases hru with h0 | h0
    · rw [hrst] at h0; cases h0
    · exact h0
  · rcases hact with h0 | h0 | ⟨hw, -, hseq, -⟩
    · simp [hrst] at h0
    · rw [hsyn] at h0; cases h0.1
    · refine ⟨hw, ?_⟩
      rcases hseq with h1 | ⟨-, h1⟩
      · exact Or.inl ⟨h1, Or.inl hack⟩
      · exact Or.inr ⟨h1, hack⟩

#print axioms zeroWindow_of_actionOk

end Row

end TcpLayerTopCloseArriveClosingGoStep
