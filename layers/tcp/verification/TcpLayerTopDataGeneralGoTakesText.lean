import TcpLayerTopInv
import TcpLayerTopRowReads
import TcpLayerTopDataGeneralClassify
import TcpLayerTopCloseArriveFinAckRfc
import TcpLayerTopCloseArriveAckSyncSpecDeadlines

/-! # The states that take segment text (`TcpLayerTopDataGeneralGoTakesText`)

RFC 9293 section 3.10.7.4, seventh check: segment text is processed "in
ESTABLISHED STATE, FIN-WAIT-1 STATE, FIN-WAIT-2 STATE"; arrive.rs
`arrive_text` reads the same three states as `takes_text`. The ESTABLISHED
receive chain (`TcpLayerTopDataGeneralGo*`) holds in all three: the text stage
is the same code, and the ACK stage differs only in `after_ack`, which moves
FIN-WAIT-1 to FIN-WAIT-2 when the ACK covers our FIN.

This module holds the state predicate the chain is stated over and the facts
that differ by state, proved once:

* `TakesText`: ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2.
* `finAckedBy`, `ackedState`, `takesText_after_ack`: the state `after_ack`
  leaves (FIN-WAIT-2 when a FIN-WAIT-1 row's ACK covers our FIN, else the old
  state), from `arrive_ack_with_sync_total_detail_spec`'s `after_ack` clauses.
* `takesText_recv_fin`: none of the three has taken the peer's FIN
  (ESTABLISHED: `RowsInv.est_recv_fin`; FIN-WAIT-1: `RowReads.recv_fin_state`;
  FIN-WAIT-2: `finWait2_recv_fin`).
* `close_fin_flight`: our FIN, once sent, is in flight on a CLOSING, LAST-ACK or
  FIN-WAIT-1 row (SND.UNA at or below it, SND.MAX just past it).
* `finWait2_una_eq_max`: on FIN-WAIT-2 SND.UNA = SND.MAX, the send buffer is
  empty and our FIN is sent and acknowledged.
* `takesText_una_ne_iss`: outside FIN-WAIT-1 SND.UNA ≠ ISS.
* `ackedState_not_advancing`: an ACK that does not advance SND.UNA leaves the
  state as it was.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralClassify

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoTakesText

/-! ## The predicate -/

/-- The states whose arrival takes segment text: ESTABLISHED, FIN-WAIT-1 and
FIN-WAIT-2 (RFC 9293 section 3.10.7.4, seventh check; arrive.rs `arrive_text`,
`takes_text`). -/
abbrev TakesText (st : conn.State) : Prop :=
  st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2

theorem takesText_established : TakesText .Established := Or.inl rfl
theorem takesText_finWait1 : TakesText .FinWait1 := Or.inr (Or.inl rfl)
theorem takesText_finWait2 : TakesText .FinWait2 := Or.inr (Or.inr rfl)

theorem TakesText.of_established {st : conn.State} (h : st = .Established) : TakesText st :=
  Or.inl h

namespace TakesText

variable {st : conn.State}

theorem hasFourTuple (h : TakesText st) : HasFourTuple st := by
  rcases h with h | h | h <;> subst h <;> trivial

theorem ne_closed (h : TakesText st) : st ≠ .Closed := by
  rcases h with h | h | h <;> subst h <;> intro e <;> cases e

theorem ne_listen (h : TakesText st) : st ≠ .Listen := by
  rcases h with h | h | h <;> subst h <;> intro e <;> cases e

theorem ne_synSent (h : TakesText st) : st ≠ .SynSent := by
  rcases h with h | h | h <;> subst h <;> intro e <;> cases e

theorem ne_synReceived (h : TakesText st) : st ≠ .SynReceived := by
  rcases h with h | h | h <;> subst h <;> intro e <;> cases e

theorem ne_closeWait (h : TakesText st) : st ≠ .CloseWait := by
  rcases h with h | h | h <;> subst h <;> intro e <;> cases e

theorem ne_closing (h : TakesText st) : st ≠ .Closing := by
  rcases h with h | h | h <;> subst h <;> intro e <;> cases e

theorem ne_lastAck (h : TakesText st) : st ≠ .LastAck := by
  rcases h with h | h | h <;> subst h <;> intro e <;> cases e

theorem ne_timeWait (h : TakesText st) : st ≠ .TimeWait := by
  rcases h with h | h | h <;> subst h <;> intro e <;> cases e

/-- The six states `OpenEnv.state` lists. -/
theorem openEnvState (h : TakesText st) :
    st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨
      st = .CloseWait ∨ st = .Closing ∨ st = .LastAck := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

end TakesText

/-! ## The state `after_ack` leaves -/

section conn

variable {B E : Type}

/-- Whether the ACK `ack` acknowledges our FIN (arrive.rs `after_ack`'s
`fin_acked`, with SND.UNA as `advance_una_inner` leaves it). -/
def finAckedBy (c : conn.Conn B E) (ack : U64) : Bool :=
  match c.send.fin with
  | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
  | _ => false

/-- The state `after_ack` leaves a row that takes text in: FIN-WAIT-2 when a
FIN-WAIT-1 row's ACK acknowledges our FIN (RFC 9293 section 3.10.7.4,
FIN-WAIT-1 STATE: "if the FIN segment is now acknowledged, then enter
FIN-WAIT-2 and continue processing in that state"), else the state as it was. -/
def ackedState (c : conn.Conn B E) (ack : U64) : conn.State :=
  match c.state, finAckedBy c ack with
  | .FinWait1, true => .FinWait2
  | st, _ => st

/-- **The state move `after_ack` may make on a row that takes text**: none, or FIN-WAIT-1 to
FIN-WAIT-2 when the ACK covers our FIN (RFC 9293 section 3.10.7.4, FIN-WAIT-1 STATE). -/
def AckMove (st st' : conn.State) : Prop :=
  st' = st ∨ (st = .FinWait1 ∧ st' = .FinWait2)

theorem AckMove.refl (st : conn.State) : AckMove st st := Or.inl rfl

theorem AckMove.takesText {st st' : conn.State} (m : AckMove st st') (h : TakesText st) :
    TakesText st' := by
  rcases m with e | ⟨-, e⟩
  · rw [e]; exact h
  · rw [e]; exact Or.inr (Or.inr rfl)

theorem AckMove.eq_of_ne {st st' : conn.State} (m : AckMove st st') (h : st ≠ .FinWait1) :
    st' = st := by
  rcases m with e | ⟨e, -⟩
  · exact e
  · exact absurd e h

theorem AckMove.eq_of_ne' {st st' : conn.State} (m : AckMove st st') (h : st' ≠ .FinWait2) :
    st' = st := by
  rcases m with e | ⟨-, e⟩
  · exact e
  · exact absurd e h

theorem AckMove.trans_eq {st st' st'' : conn.State} (m : AckMove st st') (e : st'' = st') :
    AckMove st st'' := by
  rw [e]; exact m

theorem AckMove.of_ackedState {c : conn.Conn B E} {ack : U64} {st' : conn.State}
    (e : st' = ackedState c ack) : AckMove c.state st' := by
  rw [e]
  unfold ackedState AckMove
  cases c.state <;> cases finAckedBy c ack <;> simp

theorem ackedState_of_not_finWait1 {c : conn.Conn B E} {ack : U64}
    (h : c.state ≠ .FinWait1) : ackedState c ack = c.state := by
  unfold ackedState
  split <;> simp_all

theorem ackedState_of_not_acked {c : conn.Conn B E} {ack : U64}
    (h : finAckedBy c ack = false) : ackedState c ack = c.state := by
  unfold ackedState
  split <;> simp_all

theorem ackedState_of_acked {c : conn.Conn B E} {ack : U64}
    (hs : c.state = .FinWait1) (h : finAckedBy c ack = true) : ackedState c ack = .FinWait2 := by
  unfold ackedState
  rw [hs, h]

theorem ackedState_established {c : conn.Conn B E} {ack : U64}
    (h : c.state = .Established) : ackedState c ack = .Established := by
  rw [ackedState_of_not_finWait1 (by rw [h]; intro e; cases e), h]

theorem ackedState_eq_established {c : conn.Conn B E} {ack : U64}
    (h : ackedState c ack = .Established) : c.state = .Established := by
  unfold ackedState at h
  cases hs : c.state <;> cases hf : finAckedBy c ack <;> simp_all

theorem takesText_ackedState {c : conn.Conn B E} {ack : U64}
    (h : TakesText c.state) : TakesText (ackedState c ack) := by
  by_cases hs : c.state = .FinWait1
  · cases hf : finAckedBy c ack
    · rw [ackedState_of_not_acked hf]; exact h
    · rw [ackedState_of_acked hs hf]; exact takesText_finWait2
  · rw [ackedState_of_not_finWait1 hs]; exact h

/-- **`after_ack` on a row that takes text** goes on with the state
`ackedState` and keeps the bits and fields the receive chain reads, read from
the `after_ack` clauses of
`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec` (its
CLOSING and LAST-ACK clauses, `closing` and `lastAck`, are not read). -/
theorem takesText_after_ack {c c' : conn.Conn B E} {ack : U64} {step : arrive.Step}
    {closing lastAck : Prop}
    (h : TakesText c.state)
    (afterFin :
      (finAckedBy c ack = false →
        step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
        c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
        c'.keep_alive_owed = c.keep_alive_owed) ∧
      (finAckedBy c ack = true →
        (c.state = .FinWait1 →
          step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
          c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
          c'.keep_alive_owed = c.keep_alive_owed) ∧
        closing ∧ lastAck ∧
        (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
          step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
          c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
          c'.keep_alive_owed = c.keep_alive_owed))) :
    step = .Go ∧ c'.state = ackedState c ack ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
      c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
      c'.keep_alive_owed = c.keep_alive_owed := by
  cases hf : finAckedBy c ack
  · obtain ⟨go, st, rest⟩ := afterFin.1 hf
    exact ⟨go, st.trans (ackedState_of_not_acked hf).symm, rest⟩
  · by_cases hs : c.state = .FinWait1
    · obtain ⟨go, st, -, rest⟩ := (afterFin.2 hf).1 hs
      exact ⟨go, st.trans (ackedState_of_acked hs hf).symm, rest⟩
    · obtain ⟨go, st, rest⟩ := (afterFin.2 hf).2.2.2 hs h.ne_closing h.ne_lastAck
      exact ⟨go, st.trans (ackedState_of_not_finWait1 hs).symm, rest⟩


/-- **On FIN-WAIT-1 an ACK that does not advance SND.UNA leaves our FIN unacknowledged, and on
FIN-WAIT-2 the ACK does not advance SND.UNA** (nothing is in flight there, `finWait2_una_eq_max`).
An advancing FIN-WAIT-1 ACK may cover our FIN and move the row to FIN-WAIT-2 (`ackedState`).
ESTABLISHED satisfies it trivially. It does not say our SYN is acknowledged: a FIN-WAIT-1 row a
CLOSE in SYN-RECEIVED left has SND.UNA = ISS (RFC 9293 section 3.10.4); the stages that read
ISS < SND.UNA take `TextIss`. -/
def TextAckKept (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  c.state ≠ .Established →
    ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      (c.state = .FinWait1 → ¬ c.send.una.val < ack.val → finAckedBy c ack = false) ∧
      (c.state = .FinWait2 → ¬ c.send.una.val < ack.val)

/-- **Outside ESTABLISHED, our SYN is acknowledged (ISS < SND.UNA)**: what the stages that read
an established log (congestion records, RTT samples, duplicate ACK counting) need of a row that
takes text. It fails only on the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left (RFC 9293 section
3.10.4). -/
def TextIss (c : conn.Conn B E) : Prop :=
  c.state ≠ .Established → c.send.iss.val < c.send.una.val

theorem TextIss.of_lt {c : conn.Conn B E} (h : c.send.iss.val < c.send.una.val) : TextIss c :=
  fun _ => h

/-- **No text at RCV.NXT**: the segment carries no text, or its text does not reach RCV.NXT in
order: it starts past RCV.NXT, or all of it lies below (RFC 9293 section 3.10.7.4, seventh check).
On a row keeping a peer FIN (`KeptFin`), a segment whose FIN the run leaves untaken is such a
segment: in-order text either ends at its own FIN, taken (`fin_here`), or reaches the kept FIN
through `join_early_held`, which takes that one. -/
def NoTextAtNext (c : conn.Conn B E) (s : Segment) : Prop :=
  s.data.length = 0 ∨
    c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val s.header.seq.toNat ∨
    TcpLayerAcceptable.lifted c.recv.next.val s.header.seq.toNat + s.data.length ≤ c.recv.next.val

/-- **The run leaves the segment's FIN untaken**: the segment carries no FIN, or the processed
row `c'` has not taken one and the row keeps no peer FIN before it or the segment has no text at
RCV.NXT (RFC 9293 section 3.10.7.4, eighth check: a FIN is processed only once the text before it
is in; the native run holds it out of order, ignores it at the receive edge, at or past a kept
FIN or below RCV.NXT, cuts the held runs at it below a kept FIN, or drops it outside the
window). -/
def FinUntaken (c c' : conn.Conn B E) (s : Segment) : Prop :=
  s.header.flags.fin = false ∨
    (c'.recv.fin = false ∧ (¬ TcpLayerArrive.KeptFin c ∨ NoTextAtNext c s))

theorem FinUntaken.of_false {c c' : conn.Conn B E} {s : Segment}
    (h : s.header.flags.fin = false) : FinUntaken c c' s := Or.inl h

/-- On a kept row, in-order text with new octets: the segment carries no FIN. -/
theorem FinUntaken.false_of_inOrder {c c' : conn.Conn B E} {s : Segment}
    (h : FinUntaken c c' s) (kept : TcpLayerArrive.KeptFin c)
    (hlo : TcpLayerAcceptable.lifted c.recv.next.val s.header.seq.toNat ≤ c.recv.next.val)
    (hhi : c.recv.next.val <
      TcpLayerAcceptable.lifted c.recv.next.val s.header.seq.toNat + s.data.length) :
    s.header.flags.fin = false := by
  rcases h with h | ⟨-, h | h⟩
  · exact h
  · exact absurd kept h
  · exfalso
    rcases h with h | h | h <;> omega

/-- `false_of_inOrder` read on the receive geometry of the kept-join slices: SEG.SEQ lifted at
RCV.NXT (`position`, SYN clear so the text starts there) at or below RCV.NXT, with text past it. -/
theorem FinUntaken.false_of_join {c c' : conn.Conn B E} {s : Segment} {sg : arrive.Seg}
    {position textPosition : U64}
    (h : FinUntaken c c' s) (kept : TcpLayerArrive.KeptFin c) (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg s)
    (hB2 : c.recv.next.val < 2 ^ 62) (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8)
    (hl : seq.lift_seq c.recv.next sg.seq = ok position)
    (ht : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (h1 : textPosition.val ≤ c.recv.next.val) (h2 : c.recv.next.val - textPosition.val < sg.text.val) :
    s.header.flags.fin = false := by
  obtain ⟨p, run0, value0⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  rw [hl] at run0
  obtain rfl := TcpLayerArrive.ok_inj run0
  have hflag : ((sg.flags &&& arrive.SYN) != 0#u8) = false := by rw [hsyn0]; rfl
  rw [hflag] at ht
  have htv := TcpLayerArrive.add_ok _ _ _ ht
  have h0 : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
  rw [h0, Nat.add_zero] at htv
  apply h.false_of_inOrder kept
  · rw [hseg.seq_toNat, ← value0, ← htv]; exact h1
  · rw [hseg.seq_toNat, ← value0, ← hseg.text, ← htv]; omega

/-- **The FIN the kept-join steps take**: one the run leaves untaken (`FinUntaken`), or, on a row
keeping the peer's FIN at `kf` (`KeptFin`), a FIN past `kf`: the text before it ends past `kf`,
so the run cuts it at `kf`, takes the kept FIN and ignores the segment's (RFC 9293 section
3.10.7.4: the earliest FIN ends the stream; arrive.rs `take_text`, `fin_room`). -/
def KeptFinOk (c c' : conn.Conn B E) (sg : arrive.Seg) (s : Segment) : Prop :=
  FinUntaken c c' s ∨
    (s.header.flags.fin = true ∧ c.recv_cold.early_fin.val <
      TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val)

theorem KeptFinOk.of_untaken {c c' : conn.Conn B E} {sg : arrive.Seg} {s : Segment}
    (h : FinUntaken c c' s) : KeptFinOk c c' sg s := Or.inl h

theorem KeptFinOk.of_false {c c' : conn.Conn B E} {sg : arrive.Seg} {s : Segment}
    (h : s.header.flags.fin = false) : KeptFinOk c c' sg s := Or.inl (Or.inl h)

/-- On a row keeping a FIN, with text from at or before RCV.NXT past it (the kept-join receive
geometry), `KeptFinOk` is no FIN or a FIN past the kept one (`FinUntaken.false_of_join`). -/
theorem KeptFinOk.cases_join {c c' : conn.Conn B E} {sg : arrive.Seg} {s : Segment}
    {position textPosition : U64}
    (h : KeptFinOk c c' sg s) (kept : TcpLayerArrive.KeptFin c)
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg s)
    (hB2 : c.recv.next.val < 2 ^ 62) (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8)
    (hl : seq.lift_seq c.recv.next sg.seq = ok position)
    (ht : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (h1 : textPosition.val ≤ c.recv.next.val) (h2 : c.recv.next.val - textPosition.val < sg.text.val) :
    s.header.flags.fin = false ∨ (s.header.flags.fin = true ∧ c.recv_cold.early_fin.val <
      TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) :=
  h.imp (fun u => u.false_of_join kept hseg hB2 hsyn0 hl ht h1 h2) id

theorem TextAckKept.of_established {c : conn.Conn B E} {sg : arrive.Seg}
    (h : c.state = .Established) : TextAckKept c sg :=
  fun e => absurd h e

/-- Under `TextAckKept` an ACK that does not advance SND.UNA leaves the state (`ackedState`). -/
theorem TextAckKept.state_same {c : conn.Conn B E} {sg : arrive.Seg} {ack : U64}
    (k : TextAckKept c sg) (hl : seq.lift_seq c.send.una sg.ack = ok ack)
    (hna : ¬ c.send.una.val < ack.val) : ackedState c ack = c.state := by
  by_cases hs : c.state = .FinWait1
  · exact ackedState_of_not_acked (((k (by rw [hs]; intro h; cases h)) ack hl).1 hs hna)
  · exact ackedState_of_not_finWait1 hs

/-- The ACK check's FIN-acknowledged branch is not FIN-WAIT-1 under `TextAckKept`. -/
theorem TextAckKept.not_finWait1 {c : conn.Conn B E} {sg : arrive.Seg} {ack : U64}
    (k : TextAckKept c sg) (hl : seq.lift_seq c.send.una sg.ack = ok ack)
    (hna : ¬ c.send.una.val < ack.val)
    (hf : finAckedBy c ack = true) : c.state ≠ .FinWait1 := by
  intro e
  rw [((k (by rw [e]; intro h; cases h)) ack hl).1 e hna] at hf
  cases hf

/-- On FIN-WAIT-2 the ACK does not advance SND.UNA under `TextAckKept`. -/
theorem TextAckKept.finWait2_not_advancing {c : conn.Conn B E} {sg : arrive.Seg} {ack : U64}
    (k : TextAckKept c sg) (hl : seq.lift_seq c.send.una sg.ack = ok ack)
    (h : c.state = .FinWait2) : ¬ c.send.una.val < ack.val :=
  ((k (by rw [h]; intro e; cases e)) ack hl).2 h

/-- An advancing ACK under `TextAckKept` is on ESTABLISHED or FIN-WAIT-1, given the row takes
text. -/
theorem TextAckKept.adv_state {c : conn.Conn B E} {sg : arrive.Seg} {ack : U64}
    (k : TextAckKept c sg) (hl : seq.lift_seq c.send.una sg.ack = ok ack)
    (ht : TakesText c.state) (hadv : c.send.una.val < ack.val) :
    c.state = .Established ∨ c.state = .FinWait1 := by
  rcases ht with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hadv (k.finWait2_not_advancing hl h)

/-- Outside ESTABLISHED our SYN is acknowledged under `TextIss`. -/
theorem TextIss.iss_lt_una {c : conn.Conn B E}
    (k : TextIss c) (h : c.state ≠ .Established) : c.send.iss.val < c.send.una.val :=
  k h

/-- **The ACK leaves our FIN unacknowledged on FIN-WAIT-1** (`finAckedBy` false), so `after_ack`
keeps the state (RFC 9293 section 3.10.7.4, FIN-WAIT-1 STATE). -/
def FinKept (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack → c.state = .FinWait1 →
    finAckedBy c ack = false

theorem FinKept.of_established {c : conn.Conn B E} {sg : arrive.Seg}
    (h : c.state = .Established) : FinKept c sg :=
  fun _ _ e => absurd (h.symm.trans e) (by intro e; cases e)

/-- **The FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left (SND.UNA = ISS), at an ACK of our SYN**
(SND.UNA < SEG.ACK; RFC 9293 section 3.10.7.4: FIN-WAIT-1 does the ESTABLISHED processing, and
the ACK synchronizes our side). -/
def IssAdv (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  c.state = .FinWait1 ∧ c.send.una = c.send.iss ∧
    ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack → c.send.una.val < ack.val

/-- **A row whose ACK check may advance SND.UNA**: ESTABLISHED or FIN-WAIT-1 (`TextAckKept`).
RFC 9293 section 3.10.7.4, FIN-WAIT-1 STATE: "In addition to the processing for the ESTABLISHED
state", the row enters FIN-WAIT-2 when the ACK covers our FIN (`ackedState`); FIN-WAIT-2 has no
data in flight. Our SYN is acknowledged (`TextIss`), or this ACK acknowledges it (`IssAdv`). -/
def AdvKept (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  (c.state = .Established ∨ c.state = .FinWait1) ∧ TextAckKept c sg ∧ (TextIss c ∨ IssAdv c sg)

theorem AdvKept.of_established {c : conn.Conn B E} {sg : arrive.Seg}
    (h : c.state = .Established) : AdvKept c sg :=
  ⟨Or.inl h, TextAckKept.of_established h, Or.inl fun e => absurd h e⟩

theorem AdvKept.iss_cases {c : conn.Conn B E} {sg : arrive.Seg} (k : AdvKept c sg) :
    TextIss c ∨ IssAdv c sg := k.2.2

/-- Away from the ACK of our SYN, an `AdvKept` row has its SYN acknowledged outside ESTABLISHED. -/
theorem AdvKept.textIss_of {c : conn.Conn B E} {sg : arrive.Seg} (k : AdvKept c sg)
    (h : ¬ IssAdv c sg) : TextIss c :=
  k.2.2.resolve_right h

theorem IssAdv.not_of_lt {c : conn.Conn B E} {sg : arrive.Seg}
    (h : c.send.iss.val < c.send.una.val) : ¬ IssAdv c sg := fun k => by
  rw [k.2.1] at h; exact Nat.lt_irrefl _ h

/-- An `IssAdv` row's ACK advances SND.UNA. -/
theorem IssAdv.adv {c : conn.Conn B E} {sg : arrive.Seg} (k : IssAdv c sg) {ack : U64}
    (hl : seq.lift_seq c.send.una sg.ack = ok ack) : c.send.una.val < ack.val := k.2.2 ack hl

theorem IssAdv.not_of_established {c : conn.Conn B E} {sg : arrive.Seg}
    (h : c.state = .Established) : ¬ IssAdv c sg := fun k => by
  have h1 := k.1
  rw [h] at h1
  cases h1

/-- Without an advancing ACK the row is not `IssAdv`. -/
theorem IssAdv.not_of_not_adv {c : conn.Conn B E} {sg : arrive.Seg} {ack : U64}
    (hl : seq.lift_seq c.send.una sg.ack = ok ack) (h : ¬ c.send.una.val < ack.val) :
    ¬ IssAdv c sg := fun k => h (k.adv hl)

theorem AdvKept.takesText {c : conn.Conn B E} {sg : arrive.Seg} (k : AdvKept c sg) :
    TakesText c.state :=
  k.1.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))

theorem AdvKept.kept {c : conn.Conn B E} {sg : arrive.Seg} (k : AdvKept c sg) :
    TextAckKept c sg := k.2.1

theorem AdvKept.hasFourTuple {c : conn.Conn B E} {sg : arrive.Seg} (k : AdvKept c sg) :
    HasFourTuple c.state := k.takesText.hasFourTuple

theorem AdvKept.ne_synSent {c : conn.Conn B E} {sg : arrive.Seg} (k : AdvKept c sg) :
    c.state ≠ .SynSent := k.takesText.ne_synSent

theorem AdvKept.ne_finWait2 {c : conn.Conn B E} {sg : arrive.Seg} (k : AdvKept c sg) :
    c.state ≠ .FinWait2 := by
  rcases k.1 with h | h <;> rw [h] <;> intro e <;> cases e

theorem AdvKept.ne_closing {c : conn.Conn B E} {sg : arrive.Seg} (k : AdvKept c sg) :
    c.state ≠ .Closing := k.takesText.ne_closing

theorem AdvKept.ne_lastAck {c : conn.Conn B E} {sg : arrive.Seg} (k : AdvKept c sg) :
    c.state ≠ .LastAck := k.takesText.ne_lastAck

/-- On a FIN-WAIT-1 `AdvKept` row with our FIN sent at `at'`, an advancing ACK stops at or
before it. -/
theorem AdvKept.ack_le_fin {c : conn.Conn B E} {sg : arrive.Seg} {ack at' : U64}
    (hfk : FinKept c sg) (hl : seq.lift_seq c.send.una sg.ack = ok ack)
    (hfw1 : c.state = .FinWait1) (hf : c.send.fin = .Sent at')
    (hadv : c.send.una.val < ack.val) : ack.val ≤ at'.val := by
  have h0 := hfk ack hl hfw1
  unfold finAckedBy at h0
  rw [hf] at h0
  simp only [hadv, ↓reduceIte, decide_eq_false_iff_not] at h0
  omega

/-- Under `TextIss`, SND.UNA = ISS only on ESTABLISHED. -/
theorem TextIss.not_una_iss {c : conn.Conn B E} (k : TextIss c)
    (hE : c.state = .Established → False) (heq : c.send.una = c.send.iss) : False := by
  by_cases h : c.state = .Established
  · exact hE h
  · have hlt := k h
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt

/-- Outside FIN-WAIT-1 and on FIN-WAIT-1 under `AdvKept`, the ACK leaves the state. -/
theorem AdvKept.state_kept {c : conn.Conn B E} {sg : arrive.Seg} {ack : U64}
    (hfk : FinKept c sg) (hl : seq.lift_seq c.send.una sg.ack = ok ack) :
    ackedState c ack = c.state := by
  by_cases hs : c.state = .FinWait1
  · exact ackedState_of_not_acked (hfk ack hl hs)
  · exact ackedState_of_not_finWait1 hs

end conn

#print axioms takesText_after_ack

/-! ## The facts that differ by state -/

section rows

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Our FIN on a CLOSING, LAST-ACK or FIN-WAIT-1 row is in flight**: SND.UNA
is at or below it and SND.MAX is just past it (RFC 9293 section 3.10.7.4: in
these states our FIN, once sent, is not yet acknowledged; its acknowledgment
moves the row on). -/
theorem close_fin_flight
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .FinWait1) :
    ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
  intro at' hsent
  have four : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have := ((hRows.slot_wf at_ c hslot).connected four).edge_lt_limit
  have := ((hRows.slot_wf at_ c hslot).connected four).irs_le_next
  have := ((hRows.slot_wf at_ c hslot).connected four).irs_min
  have := ((hRows.slot_wf at_ c hslot).connected four).keep_alive_from
  have := ((hRows.slot_wf at_ c hslot).connected four).last_heard
  have := ((hRows.slot_wf at_ c hslot).connected four).max_lt_limit
  have := ((hRows.slot_wf at_ c hslot).connected four).max_window_limit
  have := ((hRows.slot_wf at_ c hslot).connected four).next_le_edge
  have := ((hRows.slot_wf at_ c hslot).connected four).outstanding_since
  have := ((hRows.slot_wf at_ c hslot).connected four).receive_shift_le
  have := ((hRows.slot_wf at_ c hslot).connected four).rto_max
  have := ((hRows.slot_wf at_ c hslot).connected four).rto_min
  have := ((hRows.slot_wf at_ c hslot).connected four).send_room
  have := ((hRows.slot_wf at_ c hslot).connected four).send_shift_le
  have := ((hRows.slot_wf at_ c hslot).connected four).send_window_limit
  have := ((hRows.slot_wf at_ c hslot).connected four).una_since
  have := ((hRows.slot_wf at_ c hslot).connected four).window_fits_shift
  have := ((hRows.slot_wf at_ c hslot).connected four).window_limit
  have hiss_le_una := ((hRows.slot_wf at_ c hslot).connected four).iss_le_una
  have huna_le_nxt := ((hRows.slot_wf at_ c hslot).connected four).una_le_next
  have hnxt_le_max := ((hRows.slot_wf at_ c hslot).connected four).next_le_max
  have hfin_wf := ((hRows.slot_wf at_ c hslot).connected four).fin_sent
  obtain ⟨_, -, -, het0⟩ :=
    (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
  have hmax_buf := hRows.send_max_le_buf at_ c hslot four
  obtain ⟨h1, h2, -⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position hmatch0 hst at' hsent het0
      hiss_le_una (Nat.le_trans huna_le_nxt hnxt_le_max) hfin_wf hmax_buf
  exact ⟨h1, h2.symm⟩

#print axioms close_fin_flight

/-- **A FIN-WAIT-2 row has not taken the peer's FIN** (RFC 9293 section 3.10.7.4,
eighth check, FIN-WAIT-2 STATE: "Enter the TIME-WAIT state"): the matched log
has this side's FIN acknowledged (`ourFinAcked`) and is neither TIME-WAIT nor
LAST-ACK (`state_sync`); with the peer's FIN taken (`rcv_sync`), it would be
TIME-WAIT when this side closed first and LAST-ACK otherwise. -/
theorem finWait2_recv_fin {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hfw2 : c.state = .FinWait2) :
    c.recv.fin = false := by
  have hft : HasFourTuple c.state := by rw [hfw2]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hfw2]; intro h; cases h
  obtain ⟨htw, -, hla, hofa⟩ := hmatch0.state_sync hft
  have htw' : TcpProtoSpec.timeWait inc.agreed inc.proto = false := by
    have h0 := htw; rw [hfw2] at h0; exact h0
  have hla' : TcpProtoSpec.lastAck inc.agreed inc.proto = false := by
    have h0 := hla; rw [hfw2] at h0; exact h0
  have hofa' : TcpProtoSpec.ourFinAcked inc.agreed inc.proto = true := by
    have h0 := hofa; rw [hfw2] at h0; exact h0
  have hos : (TcpProtoSpec.ourFinSeq inc.proto).isSome = true := by
    unfold TcpProtoSpec.ourFinAcked at hofa'
    cases h0 : TcpProtoSpec.ourFinSeq inc.proto with
    | none => rw [h0] at hofa'; cases hofa'
    | some _ => rfl
  obtain ⟨-, -, -, -, -, hp, -⟩ := hmatch0.rcv_sync hft hnss
  cases hrf : c.recv.fin with
  | false => rfl
  | true =>
    rw [hrf] at hp
    unfold TcpProtoSpec.timeWait at htw'
    unfold TcpProtoSpec.lastAck at hla'
    rw [hofa', hp] at htw'
    rw [hos, hp] at hla'
    cases hac : TcpProtoSpec.activeClose inc.agreed inc.proto <;> simp [hac] at htw' hla'

#print axioms finWait2_recv_fin

/-- **No row that takes text has taken the peer's FIN**: ESTABLISHED by
`RowsInv.est_recv_fin`, FIN-WAIT-1 by `RowReads.recv_fin_state`, FIN-WAIT-2 by
`finWait2_recv_fin`. -/
theorem takesText_recv_fin {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hreads : TcpLayerTopRowReads.RecvFinState c)
    (ht : TakesText c.state) : c.recv.fin = false := by
  rcases ht with h | h | h
  · exact hRows.est_recv_fin at_ c hslot h
  · exact hreads.2 h
  · exact finWait2_recv_fin hmatch0 h

/-- **Outside FIN-WAIT-1 a row that takes text has SND.UNA ≠ ISS**: SND.UNA = ISS
holds only in SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 and CLOSING
(`RowsInv.syn_una_iss_sync`). -/
theorem takesText_una_ne_iss {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (ht : TakesText c.state) (hnfw1 : c.state ≠ .FinWait1) :
    c.send.una ≠ c.send.iss := by
  intro hu
  rcases (hRows.syn_una_iss_sync at_ c hslot ht.hasFourTuple).2 hu with h0 | h0 | h0 | h0
  · exact ht.ne_synSent h0
  · exact ht.ne_synReceived h0
  · exact hnfw1 h0
  · exact ht.ne_closing h0

/-- On `FinWait2`, `ourFinAcked = true` forces `c.send.una = c.send.max` (hence every incoming
ACK has `ack.val ≤ c.send.una.val` and `c.send.fin = .Sent at'` with `at'.val < c.send.una.val`
and `c.send_buffer.len = 0`). -/
theorem finWait2_una_eq_max {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hfw2 : c.state = .FinWait2) :
    c.send.una = c.send.max ∧ c.send_buffer.len = 0#usize ∧
    ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val < c.send.una.val := by
  have ht : TakesText c.state := Or.inr (Or.inr hfw2)
  have hft : HasFourTuple c.state := ht.hasFourTuple
  have hofa0 : ourFinAcked inc.agreed inc.proto = true := by
    have hss := (hmatch0.state_sync hft).2.2.2; rw [hfw2] at hss; exact hss
  obtain ⟨fs, hof_eq⟩ : ∃ fs, ourFinSeq inc.proto = some fs := by
    unfold ourFinAcked at hofa0
    cases h0 : ourFinSeq inc.proto with
    | none => rw [h0] at hofa0; cases hofa0
    | some fs => exact ⟨fs, rfl⟩
  obtain ⟨at', hsent⟩ : ∃ at' : U64, c.send.fin = .Sent at' := by
    cases hsf : c.send.fin with
    | None => have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inl hsf); rw [hof_eq] at h0; cases h0
    | Queued => have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inr hsf); rw [hof_eq] at h0; cases h0
    | Sent at' => exact ⟨at', rfl⟩
  have hfs_eq : fs = UInt32.ofNat at'.val := by
    have h0 := (hmatch0.fin_sent_iff hft).1 at' hsent; rw [hof_eq] at h0; exact Option.some.inj h0
  have w_iss_una := ((hRows.slot_wf at_ c hslot).connected hft).iss_le_una
  have w_una_next := ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
  have w_next_max := ((hRows.slot_wf at_ c hslot).connected hft).next_le_max
  have w_flight := ((hRows.slot_wf at_ c hslot).connected hft).send_room
  have hfin_wf := ((hRows.slot_wf at_ c hslot).connected hft).fin_sent
  have hmax_buf := hRows.send_max_le_buf at_ c hslot hft
  have hne_iss := takesText_una_ne_iss hRows hslot ht (by rw [hfw2]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := w_iss_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hsnd_una : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val :=
    (hmatch0.snd_sync hft (by omega)).2.1
  have hinc_mem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
  obtain ⟨_, -, -, het0⟩ :=
    (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hwr_le := TcpLayerTopCloseArriveCommon.written_le_sentNew_of_endpoint het0 hof_eq
  have hwr_eq := hmatch0.written_eq hft
  have htext_le : textStart c + c.send_buffer.len.val ≤ max c.send.max.val (textStart c) := by omega
  have hat_lt_una : at'.val < c.send.una.val := by
    by_contra hge
    have hle_at : c.send.una.val ≤ at'.val := by omega
    have hat_eq : at'.val = textStart c + c.send_buffer.len.val := (hfin_wf at' hsent).1 hle_at
    have hdiff_lt : at'.val - c.send.una.val < 2 ^ 31 := by
      have := w_flight; unfold textStart at htext_le hat_eq; omega
    have hlt_false : lt32 (UInt32.ofNat at'.val) (UInt32.ofNat c.send.una.val) = false := by
      simp only [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, decide_eq_false_iff_not]; omega
    unfold ourFinAcked at hofa0
    rw [hof_eq, hfs_eq, hsnd_una] at hofa0; dsimp only at hofa0; rw [hlt_false] at hofa0; cases hofa0
  have hlen0 : c.send_buffer.len.val = 0 := (hfin_wf at' hsent).2 hat_lt_una
  have hmax_le_una : c.send.max.val ≤ c.send.una.val := by
    rw [hsent] at hmax_buf
    have hnotle : ¬ c.send.una.val ≤ at'.val := by omega
    simp only [hnotle, ↓reduceIte, hlen0, textStart, Nat.add_zero] at hmax_buf; omega
  exact ⟨UScalar.eq_of_val_eq (by omega),
    UScalar.eq_of_val_eq hlen0, at', hsent, hat_lt_una⟩

#print axioms finWait2_una_eq_max

/-- **An ACK that does not advance SND.UNA leaves a row that takes text in its
state**: in ESTABLISHED our FIN is not queued (`RowsInv.est_fin_none`); in
FIN-WAIT-1 our FIN, if sent, is at or above SND.UNA (`close_fin_flight`), so
`after_ack` finds it unacknowledged; FIN-WAIT-2 is not FIN-WAIT-1. -/
theorem ackedState_not_advancing {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {ack : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hna : ¬ c.send.una.val < ack.val) :
    ackedState c ack = c.state := by
  by_cases hs : c.state = .FinWait1
  · apply ackedState_of_not_acked
    unfold finAckedBy
    cases hf : c.send.fin with
    | None => rfl
    | Queued => rfl
    | Sent at' =>
      have hle : c.send.una.val ≤ at'.val :=
        (close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inr (Or.inr hs)) at' hf).1
      show decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val) = false
      exact decide_eq_false (by split <;> omega)
  · exact ackedState_of_not_finWait1 hs

#print axioms ackedState_not_advancing


/-- **An ACK that does not advance SND.UNA** satisfies `TextAckKept`: on
FIN-WAIT-1 it leaves our FIN unacknowledged (`ackedState_not_advancing`). -/
theorem textAckKept_of_not_advancing {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {sg : arrive.Seg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hna : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack → ¬ c.send.una.val < ack.val) :
    TextAckKept c sg := by
  intro _
  refine fun ack hl => ⟨fun hs => ?_, fun _ => hna ack hl⟩
  have h := ackedState_not_advancing (ack := ack) hR hRows hslot hcs_nm hmatch0 (hna ack hl)
  cases hf : finAckedBy c ack with
  | false => intro _; rfl
  | true => rw [ackedState_of_acked hs hf, hs] at h; cases h

#print axioms textAckKept_of_not_advancing

end rows


/-! ## The ACK check's non-advancing frame on a row that takes text -/

section stage
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec TcpLayerTopCloseArriveUnaSpec
open TcpLayerTopCloseArriveAckSyncSpec

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **A non-advancing ACK on a row that takes text** keeps what
`arrive_ack_with_sync_total_detail_spec`'s same-ACK clauses state outside
FIN-WAIT-1, CLOSING and LAST-ACK: in ESTABLISHED and FIN-WAIT-2 by those
clauses; in FIN-WAIT-1, where the ACK leaves our FIN unacknowledged
(`TextAckKept`), `after_ack` leaves the ACK stage's row as it is
(`arrive_ack_with_stage_detail_spec`). -/
theorem takesText_ack_same (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (hest : TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hkf1 : TextAckKept c sg) {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hna : ¬ c.send.una.val < ack.val) :
    (c2.rtt = c.rtt ∧ c2.reopen = c.reopen ∧
        (c2.send_cold.urgent = c.send_cold.urgent ∧
          c2.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((c2.timers.retransmit = c.timers.retransmit ∨
           c2.timers.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ c2.timers.retransmit.val)) ∧
        (c2.retrans.una_since = c.retrans.una_since ∨ c2.retrans.una_since = c.now) ∧
        (c2.retrans.probe_since = c.retrans.probe_since ∨ c2.retrans.probe_since = seq.FAR) ∧
        (c2.outstanding_since = c.outstanding_since ∨ c2.outstanding_since = c.now) ∧
        (c.idle = .Off → c2.timers.idle = c.timers.idle ∧ c2.keep_alive_at = c.keep_alive_at ∧
          c2.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → c2.keep_alive_at = keepAliveVal c2 ∧ c2.user_timeout_at = userTimeoutVal c2 ∧
          c2.timers.idle.val = min (keepAliveVal c2).val (userTimeoutVal c2).val)) ∧
    (∃ (mw : U64) (before : conn.Conn B E),
          mw.val = max c.send.max_window.val (sg.window.val * 2 ^ c.agreed.send_shift.val) ∧
          (do
            let initialRow := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
            let (prepared, _) ← if (sack_len > 0#u8) &&
                (match c.agreed.sack with | .Off => false | .On => true) then
              do
                let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initialRow sack sack_len
                  ((ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64))
                ok (next, found)
              else ok (initialRow, false)
            if (match c.agreed.ecn with | .Off => false | .On => true) &&
                ((sg.flags &&& arrive.ECE) != 0#u8) then
              arrive.Conn.handle_ece iR iM eR eM prepared
              else ok prepared) = ok before ∧
          before.send.una = c.send.una ∧ before.send.max = c.send.max ∧
          before.send.iss = c.send.iss ∧
          before.karn = c.karn ∧ before.settings.algorithm = c.settings.algorithm ∧
          before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
          EceAckFrame c.congestion before.congestion ∧
          AckDuplicateOutcome before c2 sg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((sg.flags &&& arrive.ECE) != 0#u8))) := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  by_cases h1 : c.state = .FinWait1
  · obtain ⟨step, c', r, hrun, -, -, -, -, -, -, -, -, -, -, same, dup, -, -, -, fa⟩ :=
      arrive_ack_with_stage_detail_spec iR iM eR eM lwB lwE c sg sack sack_len ack hlift hir
        env.state env.cold env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hrun
    obtain ⟨-, hc'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun)
    have hr : c' = r :=
      (fa.1 (((hkf1 (by rw [h1]; intro h; cases h)) ack hlift).1 h1 hna)).2
    subst hc' hr
    obtain ⟨rtt, reopen, urgent, timer, times, probe, outstanding, idleOff, idleOn⟩ := same hna
    exact ⟨⟨rtt, reopen, urgent, timer,
      times.imp (congrArg Prod.fst) (congrArg Prod.fst), probe, outstanding, idleOff, idleOn⟩, dup hna⟩
  · obtain ⟨ack', step, c', hrun, hlift', -, -, -, -, -, -, -, same, dup, -⟩ :=
      arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
        c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hrun
    obtain ⟨-, hc'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun)
    subst hc'
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    obtain ⟨rtt, reopen, urgent, timer, times, probe, outstanding, idleOff, idleOn⟩ :=
      same h1 hest.ne_closing hest.ne_lastAck hir hna
    exact ⟨⟨rtt, reopen, urgent, timer,
      times.imp (congrArg Prod.fst) (congrArg Prod.fst), probe, outstanding, idleOff, idleOn⟩,
      dup h1 hest.ne_closing hest.ne_lastAck hir hna⟩

#print axioms takesText_ack_same

/-- **An ACK on an `AdvKept` row**: the ACK check's advancing clauses (Karn and the RTT
observation, the retransmission deadline at SND.MAX, the advancing timers) and the persist timer
hold of the row it leaves, on FIN-WAIT-1 as on ESTABLISHED: `after_ack` leaves the ACK stage's
row as it is when our FIN is not acknowledged (`arrive_ack_with_stage_detail_spec`). -/
theorem advKept_ack_adv (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hk : (c.state = .Established ∨ c.state = .FinWait1) ∧ TextAckKept c sg) {ack : U64}
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hiu : c.state = .Established → c.send.iss.val < c.send.una.val) :
    (c.send.iss.val < c.send.una.val → c.send.una.val < ack.val →
      AckAdvancingKarn c c2 ack ∧ AckRttObservation iR iM eR eM c sg.stamps ack c2.rtt env.rtt_valid) ∧
    (c.send.una.val < ack.val → ack = c.send.max →
      ((((match c.agreed.ecn with | .Off => false | .On => true) &&
        ((sg.flags &&& arrive.ECE) != 0#u8)) = false ∧ c.ecn.timer_hold = true) ∨
        c2.ecn.timer_hold = true) →
      (core.num.U64.saturating_add c2.now (connRtoU64 c2)).val ≤ c2.timers.retransmit.val) ∧
    (c.send.una.val < ack.val →
      AckAdvancingTimers c c2 ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
        ((sg.flags &&& arrive.ECE) != 0#u8))) ∧
    c2.timers.persist = c.timers.persist := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  rcases hk.1 with h1 | h1
  · obtain ⟨ack', step, c', hrun, hlift', -, -, -, -, -, -, -, -, -, obs, persist, -⟩ :=
      arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
        c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hrun
    obtain ⟨hstep, hc'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun)
    subst hc' hstep
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    refine ⟨fun hsa hadv => obs h1 hsa hadv rfl, fun hadv full hold => ?_, fun hadv => ?_,
      persist h1⟩
    · exact arrive_ack_with_full_held_deadline iR iM eR eM lwB lwE c sg sack sack_len ack hir
        env.cold env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight c2 h1 (hiu h1) hadv full hlift hgo hold
    · exact arrive_ack_with_advancing_timers iR iM eR eM lwB lwE c sg sack sack_len ack
        env.cold env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight c2 h1 (hiu h1) hadv hir.2 hlift hgo
  · obtain ⟨step, c', r, hrun, -, -, -, -, -, -, -, -, persist, -, -, -, obs, held, advT, fa⟩ :=
      arrive_ack_with_stage_detail_spec iR iM eR eM lwB lwE c sg sack sack_len ack hlift hir
        env.state env.cold env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hrun
    obtain ⟨-, hc'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun)
    cases hfa : finAckedBy c ack
    · have hr : c' = r := (fa.1 hfa).2
      subst hc' hr
      exact ⟨obs, held, advT, persist⟩
    · -- Our FIN acknowledged: `after_ack` moves the stage row to FIN-WAIT-2 and re-arms the idle
      -- timers; the fields read here are the stage row's.
      obtain ⟨ack', step', c2', hrun', hlift', hout', hin', -⟩ :=
        arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
          c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hflight
      rw [hgo] at hrun'
      obtain ⟨-, hc2'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun')
      rw [hlift] at hlift'
      obtain rfl := TcpLayerArrive.ok_inj hlift'
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_idle, -⟩ :=
        hin' hir
      subst hc' hc2'
      obtain ⟨-, hoff, hon⟩ := fa.2.1 hfa h1
      cases hid : r.idle with
      | Off =>
        rw [hoff hid]
        exact ⟨obs, held, advT, persist⟩
      | On =>
        obtain ⟨idl, w, hc, -, -⟩ := hon hid
        rw [hc]
        refine ⟨obs, held, fun hadv => ⟨(advT hadv).1, fun hcoff => ?_, (advT hadv).2.2.1,
          (advT hadv).2.2.2⟩, persist⟩
        rw [hc] at a_idle
        exact absurd (a_idle.trans hcoff) (by simp [hid])

#print axioms advKept_ack_adv

/-- **The state the ACK check leaves on a row that takes text**: `ackedState` (RFC 9293 section
3.10.7.4, FIN-WAIT-1 STATE), from the `after_ack` clauses of
`arrive_ack_with_sync_total_detail_spec` (`takesText_after_ack`). -/
theorem ack_go_state (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (hest : TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack) :
    c2.state = ackedState c ack := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hrun', hlift', hout', hin', -⟩ :=
    arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun'
  obtain ⟨hs1, hc2'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun')
  subst hs1 hc2'
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    cases (hout' (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, afterFin⟩ :=
    hin' hrange
  exact (takesText_after_ack (ack := ack) hest afterFin).2.1

/-- `ack_go_state` as a state move, without naming the ACK. -/
theorem ack_go_move (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (hest : TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    AckMove c.state c2.state := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, -, -, -, hlift, -⟩ :=
    arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  exact AckMove.of_ackedState (ack_go_state lwB lwE env hest hgo hlift)

/-- `ack_go_state` when the ACK leaves our FIN unacknowledged on FIN-WAIT-1 (`FinKept`). -/
theorem ack_go_state_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (hest : TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hfk : FinKept c sg) :
    c2.state = c.state :=
  (ack_go_state lwB lwE env hest hgo hlift).trans (AdvKept.state_kept hfk hlift)

#print axioms ack_go_state
#print axioms ack_go_state_kept
#print axioms ack_go_move

end stage

end TcpLayerTopDataGeneralGoTakesText
