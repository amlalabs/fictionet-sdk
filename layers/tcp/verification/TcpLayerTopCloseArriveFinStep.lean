import TcpLayerTopCloseArriveFinLog
import TcpLayerTopCloseArriveSpec

/-! # Phase 3 (close): the peer's FIN on the row and in the log (`arrive_fin`)

RFC 9293 §3.10.7.4, eighth check (check the FIN bit):

* SYN-RECEIVED, ESTABLISHED: "Enter the CLOSE-WAIT state."
* FIN-WAIT-1: "If our FIN has been ACKed (perhaps in this segment), then
  enter TIME-WAIT, start the time-wait timer, turn off the other timers;
  otherwise, enter the CLOSING state."
* FIN-WAIT-2: "Enter the TIME-WAIT state. Start the time-wait timer, turn off
  the other timers."
* CLOSE-WAIT, CLOSING, LAST-ACK: "Remain in the … state."
* TIME-WAIT: "Remain in the TIME-WAIT state. Restart the 2 MSL time-wait
  timeout."

and for every state: "advance RCV.NXT over the FIN, and send an
acknowledgment for the FIN."

The Rust (`Conn::arrive_fin`, arrive.rs) runs when `arrive_text` found the
FIN in order (all text before it taken) with room for it. Each theorem here
starts from the actual translated `arrive.Conn.arrive_fin` on the row `c`
`arrive_text` hands it (its state already the one the ACK check left), read
through `arrive_fin_spec`, and from the log `p` before the arrival with the
arrival `x` (`FinInOrder`, TcpLayerTopCloseArriveFinLog). It proves, for the
row `c'` the Rust leaves and the log `p ++ [.received x]`:

* the state: `StateSyncAt` (the `RowMatchesInc.state_sync` clause) holds of
  the new state against the new log;
* RCV.NXT over the FIN: `RcvFinAt` (the RCV.NXT, FIN-done and peer-FIN parts
  of `RowMatchesInc.rcv_sync`): the row's RCV.NXT is the old one plus one, and
  equals the log's;
* the owed ACK: `ack_owed` on the row, `needsAck` in the log;
* on TIME-WAIT entry: the 2 MSL timer set from the arrival's time and the
  anchor of the log (`TwExactAt`, the `NotBeforeInv.time_wait_exact`
  clause), and the retransmission, delayed-ACK, persist and idle timers, the
  keep-alive and the user timeout all off (`seq.FAR`);
* on CLOSE-WAIT and CLOSING entry: the 2 MSL timer and its far flag as they
  were (`NotBeforeInv.time_wait_only` carries over).

Theorems, in the order of the RFC cases:

1. `finWait2_fin`: FIN-WAIT-2 -> TIME-WAIT.
2. `established_fin`: ESTABLISHED -> CLOSE-WAIT.
3. `finWait1_fin_closing` (our FIN queued, or sent and not acknowledged) and
   `finWait1_fin_timeWait` (our FIN acknowledged, by this segment or before)
   -> CLOSING or TIME-WAIT; `finWait1_fin_acked_iff` reads which from the log.
4. `stay_fin`: a FIN on CLOSE-WAIT, CLOSING or LAST-ACK keeps the row (the
   peer's FIN is already taken; only the ACK is owed) and the log's receive
   state. TIME-WAIT restarting 2 MSL is `TcpLayerTopCloseArriveTwSpec`'s.

Premises the receive and ACK producers give (named in each theorem):

* `FinInOrder a p x old d` with `hnext : UInt32.ofNat c.recv.next.val =
  old.next + UInt32.ofNat d`: the FIN in order in the log at the row's
  RCV.NXT. For a bare FIN `bare_fin_in_order` gives it; with text, the
  receive producer for the text taken (as `go_slice_recv` gives the
  receive state of a FIN-free segment).
* `hofa`: whether our FIN is acknowledged in the log after the arrival (the
  ACK producer; `TcpLayerTopCloseArriveFinAckRfc.finAcked_snoc_ack` from the
  ACK check's new SND.UNA).
* `hof`/`hac`: our FIN or our CLOSE in the log before the arrival
  (`RowMatchesInc.fin_sent_iff`, `fin_called_iff` of the row before it).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopCloseArriveFinLog TcpLayerTopCloseArriveRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveFinStep

/-- `RowMatchesInc.state_sync` of a row in state `st` against the log `p`. -/
def StateSyncAt (a : Agreed) (p : List Event) (st : conn.State) : Prop :=
  timeWait a p = (match st with | .TimeWait => true | _ => false) ∧
  closing a p = (match st with | .Closing => true | _ => false) ∧
  lastAck a p = (match st with | .LastAck => true | _ => false) ∧
  ourFinAcked a p = (match st with | .FinWait2 | .TimeWait => true | _ => false)

/-- The RCV.NXT, FIN-done and peer-FIN parts of `RowMatchesInc.rcv_sync` of
row `c` against the log `p`. -/
def RcvFinAt {B E : Type} (a : Agreed) (p : List Event) (c : conn.Conn B E) : Prop :=
  ∃ rs, receiveState a p = some rs ∧
    rs.next = UInt32.ofNat c.recv.next.val ∧
    rs.finDone = c.recv.fin ∧
    (peerFinSeq a p).isSome = c.recv.fin

/-- `NotBeforeInv.time_wait_exact` of row `c` against the log `p`. -/
def TwExactAt {B E : Type} (a : Agreed) (p : List Event) (c : conn.Conn B E) : Prop :=
  c.timers.time_wait.val = min (twAnchor a p + 2 * mslMs) seq.FAR.val ∧
  c.reopen.tw_at_far = decide (twAnchor a p + 2 * mslMs = seq.FAR.val)

/-- TIME-WAIT entry on the row: "start the time-wait timer, turn off the
other timers". -/
structure TwEntered {B E : Type} (c c' : conn.Conn B E) : Prop where
  state : c'.state = .TimeWait
  retransmit : c'.timers.retransmit = seq.FAR
  ack : c'.timers.ack = seq.FAR
  persist : c'.timers.persist = seq.FAR
  idle : c'.timers.idle = seq.FAR
  time_wait : c'.timers.time_wait.val = min (c.now.val + 2 * mslMs) seq.FAR.val
  wake : c'.timers.wake = c'.timers.time_wait
  keep_alive : c'.keep_alive_at = seq.FAR
  user_timeout : c'.user_timeout_at = seq.FAR
  far : c'.reopen.tw_at_far = decide (c.now.val + 2 * mslMs = seq.FAR.val)

/-- What the FIN step leaves on the row in every receiving state: RCV.NXT over
the FIN, the FIN taken, the ACK owed, the sender and the clock as they were. -/
structure FinTaken {B E : Type} (c c' : conn.Conn B E) : Prop where
  next : c'.recv.next.val = c.recv.next.val + 1
  fin : c'.recv.fin = true
  ack_owed : c'.ack_owed = true
  send : c'.send = c.send
  now : c'.now = c.now

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## The log after the FIN -/

private theorem rcvFin_of {B E : Type} {a : Agreed} {p : List Event} {x : Rx} {old : ReceiveState}
    {d : Nat} (c c' : conn.Conn B E) (hin : FinInOrder a p x old d)
    (hnext : UInt32.ofNat c.recv.next.val = old.next + UInt32.ofNat d)
    (hn' : c'.recv.next.val = c.recv.next.val + 1) (hf' : c'.recv.fin = true) :
    RcvFinAt a (p ++ [.received x]) c' := by
  obtain ⟨rs, hrs, hrn, -, hdone⟩ := receiveState_fin hin
  have hpf := (peerFinSeq_fin hin).2
  refine ⟨rs, hrs, ?_, by rw [hdone, hf'], by rw [hpf, hf']; rfl⟩
  rw [hrn, hn', ← add_succ, ← hnext]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
  have h1 : UInt32.toNat 1 = 1 := rfl
  rw [h1]
  simp only [Nat.reducePow]
  omega

/-- `activeClose` holds of a log with our CLOSE in it and no peer FIN: the
first close event (`.closeRequested` or a FIN sent) comes before any peer
FIN. -/
theorem activeClose_of_closeRequested (a : Agreed) (p : List Event) {t : Nat}
    (hcr : Event.closeRequested t ∈ p) (hpf : peerFinSeq a p = none) :
    activeClose a p = true := by
  have hmem_wp : ∃ k, (p.take k, Event.closeRequested t) ∈ withPrefix p := by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hcr
    have haux : ∀ acc xs j e, xs[j]? = some e → (acc ++ xs.take j, e) ∈ withPrefixAux acc xs := by
      intro acc xs
      induction xs generalizing acc with
      | nil => intro _ _ h; cases h
      | cons u v ihv =>
        intro j e hj
        cases j with
        | zero => simp at hj; subst hj; simp [withPrefixAux]
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hj
          simp only [withPrefixAux, List.mem_cons, List.take_succ_cons]
          right; simpa [List.append_assoc] using ihv (acc ++ [u]) j' e hj
    exact ⟨k, by simpa [withPrefix] using haux [] p k (.closeRequested t) hk⟩
  unfold activeClose
  split
  · rename_i pe hfind
    have hpe_mem := List.mem_of_find?_eq_some hfind
    have hex_k : ∃ k, pe.1 = p.take k := by
      have haux : ∀ acc xs q, q ∈ withPrefixAux acc xs → ∃ k, q.1 = acc ++ xs.take k := by
        intro acc xs
        induction xs generalizing acc with
        | nil => intro _ h; cases h
        | cons u v ihv =>
          intro q hq
          simp only [withPrefixAux, List.mem_cons] at hq
          rcases hq with rfl | hr
          · exact ⟨0, by simp⟩
          · obtain ⟨k, hk⟩ := ihv (acc ++ [u]) q hr
            exact ⟨k + 1, by simpa [List.take_succ_cons, List.append_assoc] using hk⟩
      obtain ⟨k, hk⟩ := haux [] p pe hpe_mem
      exact ⟨k, by simpa using hk⟩
    obtain ⟨k, hk⟩ := hex_k
    rw [hk, peerFinSeq_prefix_none a p k hpf]; rfl
  · rename_i hfind
    obtain ⟨k, hk⟩ := hmem_wp
    have h0 := List.find?_eq_none.mp hfind _ hk
    exact absurd rfl h0

/-! ## 1. FIN-WAIT-2 -> TIME-WAIT -/

/-- **FIN-WAIT-2 -> TIME-WAIT** (RFC 9293 §3.10.7.4, eighth check): "Enter
the TIME-WAIT state. Start the time-wait timer, turn off the other timers."
The row `arrive_fin` leaves is in TIME-WAIT with the 2 MSL timer at the
arrival's time plus 2 MSL and every other timer off; RCV.NXT is over the
FIN and an ACK is owed. The log with the arrival is in TIME-WAIT, its
anchor is the arrival's time, and its RCV.NXT is the row's.

Premises: `hin`, `hnext` (the receive producer: the FIN in order at the
row's RCV.NXT); `hof` (our FIN in the log before: `fin_sent_iff`);
`hofa` (the ACK producer: our FIN acknowledged in the log after the
arrival, as the ACK check left FIN-WAIT-2). -/
theorem finWait2_fin (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (x : Rx)
    (old : ReceiveState) (d : Nat) {fs : UInt32}
    (hrun : arrive.Conn.arrive_fin iR iM eR eM c = ok c')
    (hst : c.state = .FinWait2) (hfresh : c.recv.fin = false)
    (hlim : c.recv.next.val < seq.LIMIT.val)
    (hin : FinInOrder a p x old d)
    (hnext : UInt32.ofNat c.recv.next.val = old.next + UInt32.ofNat d)
    (hof : ourFinSeq p = some fs)
    (hofa : ourFinAcked a (p ++ [.received x]) = true)
    (hxt : x.t = c.now.val) :
    FinTaken c c' ∧ TwEntered c c' ∧
      StateSyncAt a (p ++ [.received x]) c'.state ∧
      RcvFinAt a (p ++ [.received x]) c' ∧
      needsAck a p x = true ∧
      twAnchor a (p ++ [.received x]) = x.t ∧
      TwExactAt a (p ++ [.received x]) c' := by
  obtain ⟨cR, run, -, fresh⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c hlim
  rw [hrun] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  obtain ⟨next1, hnv, cm, -, -, -, -, wait2, -⟩ := fresh hfresh
  obtain ⟨tm, same, h1, h2, h3, h4, h5, h6⟩ := wait2 hst
  have htk : FinTaken c c' := ⟨by rw [same]; exact hnv, by rw [same], by rw [same],
    by rw [same], by rw [same]⟩
  have htw : TwEntered c c' := ⟨by rw [same], by rw [same]; exact h1, by rw [same]; exact h2,
    by rw [same]; exact h3, by rw [same]; exact h4, by rw [same]; exact h5, by rw [same]; exact h6,
    by rw [same], by rw [same], by rw [same]⟩
  obtain ⟨hpf0, hpf1⟩ := peerFinSeq_fin hin
  obtain ⟨tw1, cl1, la1, fa1, anc⟩ := arrive_fin_to_timeWait a p x hof hpf0 hpf1 hofa
  refine ⟨htk, htw, ?_, rcvFin_of c c' hin hnext htk.next htk.fin, needsAck_fin hin, anc, ?_⟩
  · rw [htw.state]; exact ⟨tw1, cl1, la1, fa1⟩
  · unfold TwExactAt; rw [anc, hxt]; exact ⟨htw.time_wait, htw.far⟩

/-! ## 2. ESTABLISHED -> CLOSE-WAIT -/

/-- **ESTABLISHED -> CLOSE-WAIT** (RFC 9293 §3.10.7.4, eighth check:
"Enter the CLOSE-WAIT state"). The row `arrive_fin` leaves is in
CLOSE-WAIT with RCV.NXT over the FIN and an ACK owed; the retransmission,
persist, delayed-ACK and 2 MSL timers and the far flag are as they were
(only the idle timer is re-armed when the idle probe is on). The log with the
arrival is in neither TIME-WAIT, CLOSING nor LAST-ACK, and our FIN is not
acknowledged in it.

Premises: `hin`, `hnext` (the receive producer); `hof` (no FIN of ours in the
log: `fin_sent_iff` with `send.fin = None`); `hncr` (no CLOSE in the log:
`fin_called_iff` with `send.fin = None`, read on the protocol log). -/
theorem established_fin (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (x : Rx)
    (old : ReceiveState) (d : Nat)
    (hrun : arrive.Conn.arrive_fin iR iM eR eM c = ok c')
    (hst : c.state = .Established) (hfresh : c.recv.fin = false)
    (hlim : c.recv.next.val < seq.LIMIT.val)
    (hin : FinInOrder a p x old d)
    (hnext : UInt32.ofNat c.recv.next.val = old.next + UInt32.ofNat d)
    (hof : ourFinSeq p = none)
    (hncr : ∀ t, Event.closeRequested t ∉ p) :
    FinTaken c c' ∧ c'.state = .CloseWait ∧
      c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.ack = c.timers.ack ∧
      c'.timers.persist = c.timers.persist ∧ c'.timers.time_wait = c.timers.time_wait ∧
      c'.reopen = c.reopen ∧
      StateSyncAt a (p ++ [.received x]) c'.state ∧
      RcvFinAt a (p ++ [.received x]) c' ∧
      needsAck a p x = true := by
  obtain ⟨cR, run, -, fresh⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c hlim
  rw [hrun] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  obtain ⟨next1, hnv, cm, -, -, est, -, -, -⟩ := fresh hfresh
  obtain ⟨off, on⟩ := est hst
  obtain ⟨tw1, cl1, la1, fa1⟩ := arrive_fin_to_closeWait a p x hof hncr
  have hsync : ∀ st : conn.State, st = .CloseWait →
      StateSyncAt a (p ++ [.received x]) st := by
    rintro st rfl; exact ⟨tw1, cl1, la1, fa1⟩
  cases hid : c.idle with
  | Off =>
    have same := off hid
    have htk : FinTaken c c' := ⟨by rw [same]; exact hnv, by rw [same], by rw [same],
      by rw [same], by rw [same]⟩
    refine ⟨htk, by rw [same], by rw [same], by rw [same], by rw [same], by rw [same],
      by rw [same], hsync _ (by rw [same]), rcvFin_of c c' hin hnext htk.next htk.fin,
      needsAck_fin hin⟩
  | On =>
    obtain ⟨idl, w, same, -, -⟩ := on hid
    have htk : FinTaken c c' := ⟨by rw [same]; exact hnv, by rw [same], by rw [same],
      by rw [same], by rw [same]⟩
    refine ⟨htk, by rw [same], by rw [same], by rw [same], by rw [same], by rw [same],
      by rw [same], hsync _ (by rw [same]), rcvFin_of c c' hin hnext htk.next htk.fin,
      needsAck_fin hin⟩

/-! ## 3. FIN-WAIT-1 -> CLOSING or TIME-WAIT -/

/-- Which way FIN-WAIT-1 goes, read from the log: with our FIN sent at
`at'` (`fin_sent_iff`), the Rust's test `SND.UNA > at'` on the row after the
ACK check is the log's `ourFinAcked` after the arrival, when the ACK check's
new SND.UNA is the log's (`snd_sync` after the ACK, the ACK producer). -/
theorem finWait1_fin_acked_iff (c : conn.Conn B E) (a : Agreed) (p : List Event) (x : Rx)
    (at' : U64)
    (hof : ourFinSeq p = some (UInt32.ofNat at'.val))
    (huna : (sndState a (p ++ [.received x])).una = UInt32.ofNat c.send.una.val)
    (hle : at'.val ≤ c.send.una.val) (hle2 : c.send.una.val ≤ at'.val + 1) :
    ourFinAcked a (p ++ [.received x]) = decide (c.send.una.val > at'.val) := by
  unfold ourFinAcked
  rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received, hof, huna]
  dsimp only
  rw [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
  have h1 := at'.hBounds
  have h2 := c.send.una.hBounds
  simp only [UScalar.size, UScalarTy.numBits] at h1 h2
  rcases (show c.send.una.val = at'.val ∨ c.send.una.val = at'.val + 1 by omega) with h | h
  · rw [h]; simp only [decide_eq_decide]; omega
  · rw [h]; simp only [decide_eq_decide]; omega

/-- **FIN-WAIT-1 -> CLOSING** (RFC 9293 §3.10.7.4, eighth check:
"otherwise, enter the CLOSING state"): our FIN is not acknowledged — still
queued, or sent at `at'` with SND.UNA not past it. The row `arrive_fin`
leaves is in CLOSING with RCV.NXT over the FIN and an ACK owed, the
retransmission, persist, delayed-ACK and 2 MSL timers and the far flag as
they were. The log with the arrival is in CLOSING.

Premises: `hin`, `hnext` (the receive producer); `hac` (we closed first:
`activeClose_of_closeRequested` from our CLOSE in the log, or
`activeClose_of_ourFinSeq_some_peerFinSeq_none` from our FIN);
`hofa` (the ACK producer: our FIN not acknowledged in the log after the
arrival, `finWait1_fin_acked_iff`). -/
theorem finWait1_fin_closing (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (x : Rx)
    (old : ReceiveState) (d : Nat)
    (hrun : arrive.Conn.arrive_fin iR iM eR eM c = ok c')
    (hst : c.state = .FinWait1) (hfresh : c.recv.fin = false)
    (hlim : c.recv.next.val < seq.LIMIT.val)
    (hnot : ∀ at', c.send.fin = .Sent at' → ¬ (c.send.una.val > at'.val))
    (hin : FinInOrder a p x old d)
    (hnext : UInt32.ofNat c.recv.next.val = old.next + UInt32.ofNat d)
    (hac : activeClose a p = true)
    (hofa : ourFinAcked a (p ++ [.received x]) = false) :
    FinTaken c c' ∧ c'.state = .Closing ∧
      c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.ack = c.timers.ack ∧
      c'.timers.persist = c.timers.persist ∧ c'.timers.time_wait = c.timers.time_wait ∧
      c'.reopen = c.reopen ∧
      StateSyncAt a (p ++ [.received x]) c'.state ∧
      RcvFinAt a (p ++ [.received x]) c' ∧
      needsAck a p x = true := by
  obtain ⟨cR, run, -, fresh⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c hlim
  rw [hrun] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  obtain ⟨next1, hnv, cm, -, -, -, wait1, -, -⟩ := fresh hfresh
  obtain ⟨unsent, sent⟩ := wait1 hst
  obtain ⟨hpf0, hpf1⟩ := peerFinSeq_fin hin
  have hac' : activeClose a (p ++ [.received x]) = true := by
    rw [TcpLayerTopCloseArriveRfc.activeClose_snoc_received]; exact hac
  have hsync : ∀ st : conn.State, st = .Closing → StateSyncAt a (p ++ [.received x]) st := by
    rintro st rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold timeWait; simp [hofa]
    · unfold closing; simp [hac', hpf1, hofa]
    · unfold lastAck; simp [hac']
    · exact hofa
  have hboth : ((c.idle = .Off → c' = { c with
          cold_mask := cm,
          recv := { c.recv with next := next1, fin := true, early := { c.recv.early with len := 0#usize } },
          state := .Closing, ack_owed := true, changed := true }) ∧
        (c.idle = .On → ∃ idl w : U64,
          c' = { c with
            cold_mask := cm,
            recv := { c.recv with next := next1, fin := true, early := { c.recv.early with len := 0#usize } },
            state := .Closing, ack_owed := true, changed := true,
            timers := { c.timers with idle := idl, wake := w },
            keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal
              { c with
                cold_mask := cm,
                recv := { c.recv with next := next1, fin := true, early := { c.recv.early with len := 0#usize } },
                state := .Closing, ack_owed := true, changed := true },
            user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal
              { c with
                cold_mask := cm,
                recv := { c.recv with next := next1, fin := true, early := { c.recv.early with len := 0#usize } },
                state := .Closing, ack_owed := true, changed := true } })) := by
    cases hfin : c.send.fin with
    | None =>
      obtain ⟨off, on⟩ := unsent (Or.inl hfin)
      exact ⟨off, fun h => by obtain ⟨idl, w, s, -, -⟩ := on h; exact ⟨idl, w, s⟩⟩
    | Queued =>
      obtain ⟨off, on⟩ := unsent (Or.inr hfin)
      exact ⟨off, fun h => by obtain ⟨idl, w, s, -, -⟩ := on h; exact ⟨idl, w, s⟩⟩
    | Sent at' =>
      obtain ⟨-, pend⟩ := sent at' hfin
      obtain ⟨off, on⟩ := pend (hnot at' hfin)
      exact ⟨off, fun h => by obtain ⟨idl, w, s, -, -⟩ := on h; exact ⟨idl, w, s⟩⟩
  obtain ⟨off, on⟩ := hboth
  cases hid : c.idle with
  | Off =>
    have same := off hid
    have htk : FinTaken c c' := ⟨by rw [same]; exact hnv, by rw [same], by rw [same],
      by rw [same], by rw [same]⟩
    exact ⟨htk, by rw [same], by rw [same], by rw [same], by rw [same], by rw [same],
      by rw [same], hsync _ (by rw [same]), rcvFin_of c c' hin hnext htk.next htk.fin,
      needsAck_fin hin⟩
  | On =>
    obtain ⟨idl, w, same⟩ := on hid
    have htk : FinTaken c c' := ⟨by rw [same]; exact hnv, by rw [same], by rw [same],
      by rw [same], by rw [same]⟩
    exact ⟨htk, by rw [same], by rw [same], by rw [same], by rw [same], by rw [same],
      by rw [same], hsync _ (by rw [same]), rcvFin_of c c' hin hnext htk.next htk.fin,
      needsAck_fin hin⟩

/-- **FIN-WAIT-1 -> TIME-WAIT** (RFC 9293 §3.10.7.4, eighth check: "If our
FIN has been ACKed (perhaps in this segment), then enter TIME-WAIT, start the
time-wait timer, turn off the other timers"): our FIN was sent at `at'` and
SND.UNA after the ACK check is past it. The row `arrive_fin` leaves is in
TIME-WAIT with the 2 MSL timer at the arrival's time plus 2 MSL and every
other timer off; RCV.NXT is over the FIN and an ACK is owed. The log with
the arrival is in TIME-WAIT with its anchor at the arrival.

Premises: `hin`, `hnext` (the receive producer); `hof` (our FIN in the log:
`fin_sent_iff`); `hofa` (the ACK producer: our FIN acknowledged in the log
after the arrival, `finWait1_fin_acked_iff`). -/
theorem finWait1_fin_timeWait (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (x : Rx)
    (old : ReceiveState) (d : Nat) (at' : U64) {fs : UInt32}
    (hrun : arrive.Conn.arrive_fin iR iM eR eM c = ok c')
    (hst : c.state = .FinWait1) (hfresh : c.recv.fin = false)
    (hlim : c.recv.next.val < seq.LIMIT.val)
    (hsent : c.send.fin = .Sent at') (hacked : c.send.una.val > at'.val)
    (hin : FinInOrder a p x old d)
    (hnext : UInt32.ofNat c.recv.next.val = old.next + UInt32.ofNat d)
    (hof : ourFinSeq p = some fs)
    (hofa : ourFinAcked a (p ++ [.received x]) = true)
    (hxt : x.t = c.now.val) :
    FinTaken c c' ∧ TwEntered c c' ∧
      StateSyncAt a (p ++ [.received x]) c'.state ∧
      RcvFinAt a (p ++ [.received x]) c' ∧
      needsAck a p x = true ∧
      twAnchor a (p ++ [.received x]) = x.t ∧
      TwExactAt a (p ++ [.received x]) c' := by
  obtain ⟨cR, run, -, fresh⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c hlim
  rw [hrun] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  obtain ⟨next1, hnv, cm, -, -, -, wait1, -, -⟩ := fresh hfresh
  obtain ⟨-, sent⟩ := wait1 hst
  obtain ⟨acked, -⟩ := sent at' hsent
  obtain ⟨tm, same, h1, h2, h3, h4, h5, h6⟩ := acked hacked
  have htk : FinTaken c c' := ⟨by rw [same]; exact hnv, by rw [same], by rw [same],
    by rw [same], by rw [same]⟩
  have htw : TwEntered c c' := ⟨by rw [same], by rw [same]; exact h1, by rw [same]; exact h2,
    by rw [same]; exact h3, by rw [same]; exact h4, by rw [same]; exact h5, by rw [same]; exact h6,
    by rw [same], by rw [same], by rw [same]⟩
  obtain ⟨hpf0, hpf1⟩ := peerFinSeq_fin hin
  obtain ⟨tw1, cl1, la1, fa1, anc⟩ := arrive_fin_to_timeWait a p x hof hpf0 hpf1 hofa
  refine ⟨htk, htw, ?_, rcvFin_of c c' hin hnext htk.next htk.fin, needsAck_fin hin, anc, ?_⟩
  · rw [htw.state]; exact ⟨tw1, cl1, la1, fa1⟩
  · unfold TwExactAt; rw [anc, hxt]; exact ⟨htw.time_wait, htw.far⟩

/-! ## 4. CLOSE-WAIT, CLOSING, LAST-ACK: stay -/

/-- **A FIN on CLOSE-WAIT, CLOSING or LAST-ACK** (RFC 9293 §3.10.7.4,
eighth check: "Remain in the … state"): the peer's FIN is already taken
(`recv.fin`), so `arrive_fin` only owes the ACK; the row is otherwise the
one it was given. In the log, a FIN already done keeps the receive state's
RCV.NXT and FIN, and the peer's FIN where it was
(`receiveState_finDone_snoc_received`).

Premise: `hrs` (the row before it meets `rcv_sync`: a done FIN in the log). -/
theorem stay_fin (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (x : Rx)
    {rs : ReceiveState}
    (hrun : arrive.Conn.arrive_fin iR iM eR eM c = ok c')
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hdone : c.recv.fin = true) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hrs : receiveState a p = some rs) (hrsd : rs.finDone = true) :
    c' = { c with ack_owed := true } ∧
      ∃ rs', receiveState a (p ++ [.received x]) = some rs' ∧
        rs'.next = rs.next ∧ rs'.fin = rs.fin ∧ rs'.finDone = true ∧
        peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
  obtain ⟨cR, run, dup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c hlim
  rw [hrun] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  have hne : c.state ≠ .TimeWait := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨rs', hrs', hn, hf, hd⟩ := receiveState_finDone_snoc_received a p x hrs hrsd
  refine ⟨(dup hdone).2 hne, rs', hrs', hn, hf, hd, ?_⟩
  unfold peerFinSeq
  rw [hrs', hrs]
  simp [hd, hrsd, hf]

end conn

end TcpLayerTopCloseArriveFinStep

#print axioms TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested
#print axioms TcpLayerTopCloseArriveFinStep.finWait2_fin
#print axioms TcpLayerTopCloseArriveFinStep.established_fin
#print axioms TcpLayerTopCloseArriveFinStep.finWait1_fin_acked_iff
#print axioms TcpLayerTopCloseArriveFinStep.finWait1_fin_closing
#print axioms TcpLayerTopCloseArriveFinStep.finWait1_fin_timeWait
#print axioms TcpLayerTopCloseArriveFinStep.stay_fin
