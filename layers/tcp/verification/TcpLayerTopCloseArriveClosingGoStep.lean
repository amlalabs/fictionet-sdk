import TcpLayerTopCloseArriveClosingGo
import TcpLayerTopDataGeneralGoAdvReact
import TcpLayerTopDataGeneralGoRttInputs
import TcpLayerTopDataGeneralGoTake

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
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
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
  | Off => rw [hoff hid]; exact GoKeep.refl _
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
    fun hA hce he => ?_, fun hce => ?_, hc6, fun hncl6 => ?_⟩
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

private theorem limit_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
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

/-- **The row a CLOSE-WAIT, CLOSING or LAST-ACK arrival past the ACK check leaves**
(RFC 9293 §3.10.7.4). On a CLOSE-WAIT, CLOSING or LAST-ACK row (`OpenEnv`, the peer's
FIN received), a segment without <RST> or <SYN>, with <ACK>, that the receive
test accepts (`rxVerd = .accept`) and whose ACK check answered `Go`: the row
`arrive_open_general_with` leaves is CLOSE-WAIT, CLOSING, LAST-ACK or TIME-WAIT, with the
generation, the ends, the clock, the reports, the deferred bit and the
negative advice of the row it ran on. -/
theorem close_go_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    (c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .LastAck ∨ c'.state = .TimeWait) ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now ∧
      c'.reports = c.reports ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [limit_eq] at this; exact this
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- No missing TSopt and no PAWS rejection; acceptable, or the zero-window allowance.
  have hv : rxVerd c s = .accept ∨ rxVerd c s = .outsideWindow := by
    rcases hverd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hmiss : rxMissing c s = false := by
    cases h0 : rxMissing c s
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, hmiss, h0] at hv
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hpass : ChecksPass iR iM eR eM c sg := by
    refine ⟨hp', fun L W isAcc ls hL hW hacc hls => ?_⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rcases hverd with h0 | ⟨-, hw0, hseq⟩
    · have hin : rxInWin c s = true := by
        cases h1 : rxInWin c s
        · simp [rxVerd, hmiss, hrej, h1] at h0
        · rfl
      left
      rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
      exact hin
    · right
      exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_keep iR iM eR eM c sg bytes sack sack_len ce _ c' c2
      hrun hr' hm' hpass hsyn' hack' hgo
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hstate6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len hstate6 env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, hdef2, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, hnow2, hends2, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hgen2,
    -, -, -, -, -, -, -, -,
    -, -, hadv2, -, -, -, -, -, -, -, -, -, hfa⟩ := hin hrange
  -- The ACK check keeps the state, or takes CLOSING to TIME-WAIT; it keeps the reports.
  have hfa' : (c2.state = .CloseWait ∨ c2.state = .Closing ∨ c2.state = .LastAck ∨
      c2.state = .TimeWait) ∧ c2.reports = c.reports := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => ?_) (fun h => ?_)
    · obtain ⟨-, hs, -, -, hrep, -⟩ := hfa.1 h
      rw [hs]
      rcases hst with h' | h' | h'
      · exact ⟨Or.inl h', hrep⟩
      · exact ⟨Or.inr (Or.inl h'), hrep⟩
      · exact ⟨Or.inr (Or.inr (Or.inl h')), hrep⟩
    · rcases hst with h' | h' | h'
      · obtain ⟨-, hs, -, -, hrep, -⟩ := (hfa.2 h).2.2.2 (by rw [h']; intro h0; cases h0)
          (by rw [h']; intro h0; cases h0) (by rw [h']; intro h0; cases h0)
        exact ⟨Or.inl (hs.trans h'), hrep⟩
      · obtain ⟨-, hs, -, -, -, hrep, -⟩ := (hfa.2 h).2.1 h'
        exact ⟨Or.inr (Or.inr (Or.inr hs)), hrep⟩
      · obtain ⟨hdrop, -⟩ := (hfa.2 h).2.2.1 h'
        cases hdrop
  have hnc2 : c2.state ≠ .Closed := by
    rcases hfa'.1 with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hdef2' : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hdef2]
    cases h2 : c2.state <;> first | rfl | exact absurd h2 hnc2
  -- `heard`, the Timestamps step and the ECN steps.
  have k25 : GoKeep c2 c5 := pre_text_keep iR iM eR eM (by rw [hrecv2]; exact env.next_lim)
    hc3 hc4a hc4b hc5a hc5b
  -- The text stage takes no text.
  obtain ⟨final, hrun6, k6⟩ := arrive_text_fin_keep iR iM eR eM c5 sg bytes
    (by rw [k25.state]; exact hfa'.1) (by rw [k25.recv, hrecv2]; exact hrfin)
    (by rw [k25.recv, hrecv2]; exact env.next_lim)
  rw [hc6] at hrun6
  obtain rfl := ok_inj hrun6
  have hnc6 : c6.state ≠ .Closed := by rw [k6.state, k25.state]; exact hnc2
  obtain ⟨-, k7⟩ := htail hnc6
  have k : GoKeep c2 c' := (k25.trans k6).trans k7
  exact ⟨by rw [k.state]; exact hfa'.1, k.gen.trans hgen2, k.ends.trans hends2, k.now.trans hnow2,
    k.reports.trans hfa'.2, k.deferred.trans hdef2', k.advice.trans hadv2⟩

end Row

#print axioms close_go_row

/-! ## The processed decision and the host step -/

section Step

open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest procOut_of_adv)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-- A LAST-ACK row has received the peer's FIN (`lastAck` names the peer's
FIN in the log; `rcv_sync` gives `recv.fin`). -/
theorem lastAck_recv_fin {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .LastAck) :
    row.recv.fin = true := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnss : row.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨_, _, _, _, _, hpf, _⟩ := hm.rcv_sync hft hnss
  have hla : lastAck inc.agreed inc.proto = true := by
    have h := (hm.state_sync hft).2.2.1
    rw [hst] at h
    exact h
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    simp only [lastAck, Bool.and_eq_true] at hla
    exact hla.2
  rw [hpeer] at hpf
  exact hpf.symm

#print axioms lastAck_recv_fin

/-- Read negotiation from the matched row (any synchronized state with a
four-tuple) when the incoming ACK first settles a crossed handshake. The disabled send shift is the native
agreement readback for a peer that did not offer scaling. -/
theorem crossing_settlement_options {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state) (notSynSent : row.state ≠ .SynSent)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (sendShiftOff : row.agreed.scaling = .Off → row.agreed.send_shift.val = 0)
    (crossed : crossingSyns inc.proto = true)
    (unsettled : crossingOptionsSettled inc.proto = false) :
    (windowScaleSeen inc.proto = false → inc.agreed.rcvShift = 0 ∧ inc.agreed.sndShift = 0) ∧
      ((!((peerSyns inc.proto).any (fun o => !o.tsValues.isEmpty) &&
          (ourSyns inc.proto).any (fun o => !o.tsValues.isEmpty))) = true →
        inc.agreed.tsOk = false) := by
  obtain ⟨_, recvShift, sendShift, stamps, _, settled⟩ := matched.agreed_sync four notSynSent
  have notEstablished : established inc.agreed inc.proto = false := by
    cases state : established inc.agreed inc.proto
    · rfl
    · have contradiction := settled state crossed
      rw [unsettled] at contradiction
      cases contradiction
  obtain ⟨ourScale, bothStamps⟩ := offers notEstablished crossed unsettled
  constructor
  · intro noScale
    have scalingOff : row.agreed.scaling = .Off := by
      cases scale : row.agreed.scaling with
      | Off => rfl
      | On =>
        have peerScale := (matched.agreed_scaling_sync four notSynSent).mp scale
        simp [windowScaleSeen, ourScale, peerScale] at noScale
    have recvZero := rows.receive_shift_sync i row slot four
    rw [scalingOff] at recvZero
    cases state : row.state <;> simp [HasFourTuple, state] at four notSynSent
    all_goals exact ⟨recvShift.trans (by simpa [state] using recvZero), sendShift.trans (sendShiftOff scalingOff)⟩
  · intro noStamps
    cases enabled : row.agreed.stamps with
    | Off => simpa [enabled] using stamps
    | On =>
      obtain ⟨peer, ours⟩ := bothStamps enabled
      simp [peer, ours] at noStamps

#print axioms crossing_settlement_options

/-- **The processed row of a CLOSE-WAIT, CLOSING or LAST-ACK arrival past the ACK check**
(RFC 9293 §3.10.7.4, fifth to eighth checks). The selected row `c` is
CLOSE-WAIT (the peer's FIN taken, `hcwfin`), CLOSING or LAST-ACK (`OpenEnv`, the record's
last log `inc`); the segment,
decoded by `Tcp.take_general` from `bytes`, carries <ACK> without <RST> or
<SYN>, the receive test accepts it (`hverd`), the processing action is
right for it (`hact`, the shared classifier's `ackStage`), it is not
discarded at ingress (`hingress`), and its ports and local address are the
pair's. `arrive_ack_with` answered `Go` and `arrive_open_general_with` left
`c'`. The decision `.process`, with no out-of-order positions queued (the
text stage takes no text), the CE mark of a segment in the window taken when
ECN is on (RFC 3168 section 6.1.5: the zero-window allowance takes none) and
the RTT sample `samp`, meets `RecvOk`; the host reads the record's log with the
arrival, the receive's own reactions (`hreact`) and the reactions `rs`
after them (`hstep`); and `c'` meets `ProcOut` given its `ProcRowOk`.

Named inputs, as for ESTABLISHED (`TcpLayerTopDataGeneralGoAdvReact.goStep_adv`):
`hsamp` (the RTT sample is the echoed timestamp's), `hfresh` (the ACK
deadlines of the old log), the reactions and their RFC justifications
(`hreact`, `hrs`, `hstep`). `hoff` is the row's `ShiftOff` (`RowReads.shift_off`),
which settles the send shift of a crossed handshake whose options are not
settled yet (`crossing_settlement_options`). -/
theorem close_go_procOut {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcwfin : c.state = .CloseWait → c.recv.fin = true)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hingress : Lookup.discardsIngress arv = false)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the receive test accepts the segment, or it is outside the window
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    -- named inputs
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp) m optRtt none optCong
      emitCwndRed)
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt none optCong emitCwndRed)
      rs)
    -- the receive's RTT reaction is the run's own (`rttOf` at the lifted ACK)
    (ack : U64) (tv : U32) (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hrttEq : optRtt = TcpLayerTopDataGeneralGoRttInputs.rttOf c sg.stamps ack tv) :
    let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
    let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
    let rest : List (CallsEv Msg) := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
    (c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .LastAck ∨ c'.state = .TimeWait) ∧
    (ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key s' cs l ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m rest inc' none) := by
  intro x es rest inc' l'
  obtain ⟨hseg, -, -, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hft : HasFourTuple c.state := by rcases hst with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases hst with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hrfin : c.recv.fin = true := by
    rcases hst with h0 | h0 | h0
    · exact hcwfin h0
    · exact TcpLayerTopCloseArriveClosingHost.closing_recv_fin hmatch0 h0
    · exact lastAck_recv_fin hmatch0 h0
  obtain ⟨hst', gen, ends, clk, hreports, defbit, adv⟩ :=
    close_go_row (bufLaw laws) (runsLaw laws) env hst hrfin hseg hrst hsyn hack
      (hverd.imp id fun hv => ⟨hv, zeroWindow_of_actionOk config.receive_bytes key
        (Or.inl env.phase) env.time_wait c.now.val bts
        arv _ _ _ (hact (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp) hv hrst hsyn hack⟩) hgo hrun
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  -- `RecvOk` of the decision: the action is the classifier's; nothing is queued.
  have hrq : ReceiveQueueOk inc.agreed inc.proto x := by
    unfold ReceiveQueueOk
    split
    · rfl
    · intro y hy; cases hy
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack (arv.ce && rxInWin c arv.segment)
      (fun h0 => by simp only [Bool.and_eq_true] at h0; exact h0.1)
      (fun h0 hacc _ => by simp [h0, rxInWin_of_accept hacc])
      (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) [] samp (hact _ _ _) hrq hsamp
  -- The log step: the receive and its reactions, read by the host.
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro _
    have h0 := (hmatch0.state_sync hft).2.2.2
    rcases hst with h1 | h1 | h1 <;> rw [h1] at h0 <;> exact h0
  have hcompat : TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto x := by
    intro hcross hunset _
    exact crossing_settlement_options hRows hslot hft hnss
      hmatch0 (hmatch0.crossing_offers hft) (hoff hft hnss) hcross hunset
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    obtain ⟨_, _, _, _, _, hpf, _⟩ := hmatch0.rcv_sync hft hnss
    rw [hpf]; exact hrfin
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    show te ≤ c.now.val
    rw [hnow]; omega
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    constructor <;> intro impossible <;> cases impossible
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  obtain ⟨hreads, -⟩ := TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open_compatible
    config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := none) (rs := rs) hR hcs_nm env hmatch0 hcompat hla
    hnet hrecvx rfl hsyn hchallenge (fun _ h0 => by cases h0)
    (fun _ hnone => absurd hpeer (by
      cases hp : peerFinSeq inc.agreed inc.proto with
      | none => simp
      | some v => rw [hp] at hnone; cases hnone))
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch hreact hrs hstep
  refine ⟨hrecvx, hst', fun hok est => ?_⟩
  have hnc : c'.state ≠ .Closed := by
    rcases hst' with h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnl : c'.state ≠ .Listen := by
    rcases hst' with h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  -- Karn's sample (RFC 6298 section 3): an ACK of new data past the timed segment's end
  have hverdL : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))) :=
    hverd.imp id fun hv => ⟨hv, zeroWindow_of_actionOk config.receive_bytes key
      (Or.inl env.phase) env.time_wait c.now.val bts
      arv _ _ _ (hact (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp) hv hrst hsyn hack⟩
  obtain ⟨ack', _r, hlift', -, s_una, -, -, -, -, -, s_agr, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) env hst hrfin
      (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hmatch0 hrfin) hseg hrst hsyn
      hack hverdL hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hsettle := TcpLayerTopDataGeneralGoRttInputs.settle_of_rttOf hmatch0 hft
    (TcpLayerTopDataGeneralGoRttInputs.entries_time_le_now hrel hR hmatch0 hcs_nm hnow)
    (by rw [s_agr])
    (fun a => by
      rw [s_una] at a ⊢
      by_cases hh : c.send.una.val < ack.val
      · simp only [hh, ↓reduceIte]
      · simp only [hh, ↓reduceIte] at a
        exact absurd a (Nat.lt_irrefl _))
    hrttEq
  exact procOut_of_adv (hsettle := fun off cl act a cov => Or.inl (hsettle off cl act a cov))
    (x := x) (m := m) (optRtt := optRtt) (optUrg := none) (optCong := optCong)
    (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
    hreads gen ends hnc hnl clk defbit adv
    (fun _ => by unfold rowPendingReports; rw [hreports]; exact ⟨rfl, rfl⟩)
    (fun _ h0 => by cases h0) hok est

#print axioms close_go_procOut

end Step

/-! ## The producer of `CloseGoStep` -/

section Producer

open TcpLayerTopCloseArriveClosingGo (CloseGoStep)
open TcpLayerTopDataGeneralGo (ProcOut)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-- What the Phase 2 Go machinery leaves named on an acceptable CLOSING or
LAST-ACK arrival past the ACK check, as on ESTABLISHED
(`TcpLayerTopDataGeneralGoAdvReact.goStep_adv`), the segment acceptable or
outside the window with the zero-window allowance: the receive's own
reactions with their RFC justifications (no reaction after them: `rs = []`),
and the processed row's `ProcRowOk` against the log they make. The decision's
RTT sample is the run's (`TcpLayerTopDataGeneralGoRttInputs.sampOf` at the
lifted ACK `ack` and the run's TSval `tv`), whose timestamp witness is
`TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs`. -/
def CloseGoInputs : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l → NotBeforeInv mem laws s cs l →
    DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    (c.state = .Closing ∨ c.state = .LastAck) →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    (ce = true → arv.ce = true) →
    (arv.ce = true → c.agreed.ecn = .On → ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
    -- the SACK arguments the run hands the ACK check (`runSack_arg`)
    ((sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))) →
    -- the ACK as the run lifts it and the run's TSval: the decision's RTT sample is the run's
    -- (`TcpLayerTopDataGeneralGoRttInputs.sampOf`, RFC 7323 section 4.1)
    ∀ (ack : U64) (tv : U32), seq.lift_seq c.send.una sg.ack = ok ack →
    conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
    ∃ (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
      (rr : List (Entry Msg)),
      let samp := TcpLayerTopDataGeneralGoRttInputs.sampOf c sg.stamps ack tv
      let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rr
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rr
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      -- the receive's RTT reaction is the run's own (`rttOf`, the native sample link)
      optRtt = TcpLayerTopDataGeneralGoRttInputs.rttOf c sg.stamps ack tv ∧
      -- the reactions after the receive's own (a fast retransmit's `lossSuffix`)
      (∀ e ∈ rr, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
        rr ∧
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed ∧
      ProcRowOk mem laws config key s' l' at_ c' inc' ∧
      TcpLayerTopRowRecovery.RtoEst c' inc'

/-- **`ProcOut` of a CLOSE-WAIT, CLOSING or LAST-ACK arrival past the ACK check from the
receive's reactions and the processed row's `ProcRowOk`** (the conclusion of
`CloseGoInputs` at the lifted ACK `ack` and the run's TSval `tv`), through `close_go_procOut`.
The ACK deadlines of the old log (`hfresh`) come from the recoverable log
(`TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable`). A segment past the ACK check
is neither rejected by PAWS nor missing its TSopt, so the receive test accepted it or it is
outside the window with the processing action right for it (the zero-window allowance,
`zeroWindow_of_actionOk`). -/
theorem close_go_procOut_of_parts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (hslot : SlotSome mem s at_ c)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcwfin : c.state = .CloseWait → c.recv.fin = true)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute = none)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hingress : Lookup.discardsIngress arv = false)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (rr : List (Entry Msg))
    (hrttEq : optRtt = TcpLayerTopDataGeneralGoRttInputs.rttOf c sg.stamps ack tv)
    (hrs : ∀ e ∈ rr, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
          (TcpLayerTopDataGeneralGoRttInputs.sampOf c sg.stamps ack tv)) m ::
        burstEs c.now.val optRtt none optCong emitCwndRed)
      rr)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
        (TcpLayerTopDataGeneralGoRttInputs.sampOf c sg.stamps ack tv)) m optRtt none optCong
      emitCwndRed)
    (hok : ProcRowOk mem laws config key s'
      (l ++ procEv (slotRecordId at_ c) inc.pair
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf c sg.stamps ack tv)) m ::
        advRest (slotRecordId at_ c)
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf c sg.stamps ack tv)).t optRtt none optCong emitCwndRed rr) at_ c'
      (procInc inc (Entry.received
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf c sg.stamps ack tv)) m ::
        (burstEs
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf c sg.stamps ack tv)).t
          optRtt none optCong emitCwndRed ++ rr))))
    (est : TcpLayerTopRowRecovery.RtoEst c'
      (procInc inc (Entry.received
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf c sg.stamps ack tv)) m ::
        (burstEs
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf c sg.stamps ack tv)).t
          optRtt none optCong emitCwndRed ++ rr)))) :
    ∃ ceHon q samp rest inc' urg,
      ProcOut mem laws config key s' cs l ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg := by
  -- The decision's RTT sample is the run's; its timestamp witness is `open_rtt_inputs`
  -- (RFC 7323 section 4.1: the echoed timestamp, at an ACK of new data).
  have hseg : SegRel sg arv.segment :=
    (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep).1
  have hrtt := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  -- the ACK deadlines of the old log, from the recoverable log
  have hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r := by
    intro hrec
    have hmem : inc ∈ cs (slotRecordId at_ c) := by
      rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have hhost : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te →
        te ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      omega
    exact (TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable hrec hR hmatch0.in_names
      hcs_nm hmatch0.not_ended (hRows.reopen_no_syn_data _ hmatch0.in_names)
      (hRows.listen_start_clean _ hmatch0.in_names)
      (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR hhost hmatch0.in_names inc
        hmem)).2
  have hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow := by
    cases hv : rxVerd c arv.segment with
    | accept => exact Or.inl rfl
    | outsideWindow => exact Or.inr rfl
    | rejectSendAck => exact absurd hv hv1
    | dropMissingTs => exact absurd hv hv2
  obtain ⟨-, -, hout⟩ := close_go_procOut (s' := s') (m := m) hrel hR hRows hslot hst hcwfin hcs_nm
    hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hnet hloc hdst hsrc
    (fun h => by simp [hret] at h) hv2 hrst hsyn hack hingress hact
    hgo hrun hverd (TcpLayerTopDataGeneralGoRttInputs.sampOf c sg.stamps ack tv)
    (hrtt.1 bts (arv.ce && rxInWin c arv.segment && ecnOn c) []) hfresh hoff
    optRtt optCong emitCwndRed hreact rr hrs hstep ack tv hlift hrttEq
  exact ⟨_, _, _, _, _, _, hout hok est⟩

#print axioms close_go_procOut_of_parts

/-- **The producer of `CloseGoStep`** from the named inputs (`CloseGoInputs`), through
`close_go_procOut_of_parts` at the ACK as the run lifts it and the run's TSval. -/
theorem closeGoStep_of_inputs (inputs : CloseGoInputs) : CloseGoStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRowsP hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hnc hce
    hce_back hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed hstart
    hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat hsackArg
  -- The ACK as the run lifts it, and the run's TSval.
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨ack, hlift, -⟩ := ok_of_spec (lift_seq_spec c.send.una sg.ack
    (by have h1 := env.una_le_max; have h2 := env.max_lim; rw [limit] at h2; omega))
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨optRtt, optCong, emitCwndRed, rs, hrttEq, hrs, hstep, hreact, hok, est⟩ :=
    inputs hrel hR hRowsP hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc
      hnc hce hce_back hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed
      hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat hsackArg ack tv hlift htv
  exact close_go_procOut_of_parts hrel hR hRowsP.rows
    (hRowsP.reads hslot (inc := inc) (by rw [hcs_nm]; simp)).shift_off hslot (Or.inr hst)
    (fun h0 => by rcases hst with h1 | h1 <;> rw [h1] at h0 <;> cases h0) hcs_nm hmatch0 env hnow
    hrecv hdec hsg hbts hrep hdisc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo
    hrun hlift htv optRtt optCong emitCwndRed rs hrttEq hrs hstep hreact hok est

#print axioms closeGoStep_of_inputs

end Producer

end TcpLayerTopCloseArriveClosingGoStep
