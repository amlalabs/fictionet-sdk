import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Join
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

/-! # TcpLayerTopCloseArriveTextSpec: tail frames, OpenTailState, OpenTextStep and KeepTextStep -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- FIN retains the sender, clock and RTT. Entering TIME-WAIT clears the timers. -/
theorem arrive_fin_open_timer_frame (c final : conn.Conn B E)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (fresh : c.recv.fin = false) (bounded : c.recv.next.val < seq.LIMIT.val)
    (called : arrive.Conn.arrive_fin iR iM eR eM c = ok final) :
    final.send = c.send ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) := by
  obtain ⟨actual, run, _, completed⟩ := arrive_fin_spec iR iM eR eM c bounded
  rw [called] at run
  rw [Result.ok.injEq] at run
  obtain rfl := run
  obtain ⟨next, nextValue, mask, deferred, sound, established, wait1, wait2, other⟩ := completed fresh
  rcases state with state | state | state
  · obtain ⟨off, on⟩ := established state
    cases idle : c.idle with
    | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
    | On =>
      obtain ⟨timer, wake, same, _, _⟩ := on idle
      exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
  · obtain ⟨unsent, sent⟩ := wait1 state
    cases fin : c.send.fin with
    | None =>
      obtain ⟨off, on⟩ := unsent (Or.inl fin)
      cases idle : c.idle with
      | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
      | On =>
        obtain ⟨timer, wake, same, _, _⟩ := on idle
        exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
    | Queued =>
      obtain ⟨off, on⟩ := unsent (Or.inr fin)
      cases idle : c.idle with
      | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
      | On =>
        obtain ⟨timer, wake, same, _, _⟩ := on idle
        exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
    | Sent position =>
      obtain ⟨acked, pending⟩ := sent position fin
      by_cases done : c.send.una.val > position.val
      · obtain ⟨timers, same, retransmit, _, clear, _⟩ := acked done
        exact ⟨by rw [same], Or.inr (by rw [same]; exact clear),
          by rw [same], by rw [same], Or.inr ⟨by rw [same], by rw [same]; exact retransmit⟩⟩
      · obtain ⟨off, on⟩ := pending done
        cases idle : c.idle with
        | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
        | On =>
          obtain ⟨timer, wake, same, _, _⟩ := on idle
          exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
  · obtain ⟨timers, same, retransmit, _, clear, _⟩ := wait2 state
    exact ⟨by rw [same], Or.inr (by rw [same]; exact clear),
          by rw [same], by rw [same], Or.inr ⟨by rw [same], by rw [same]; exact retransmit⟩⟩

/-- The row `x` is `c` with only what `arrive_text` writes on a row that takes
text, a FIN included, changed: `TextFrame`'s fields, the peer's FIN taken, the
state, the keep-alive and user-timeout deadlines and the TIME-WAIT flag
(`arrive_fin`). Everything else (the send side, the generation, the
agreement, the clock, the ends, the settings, the RTT and retransmission
state, the ECN state) is `c`'s. -/
def TailFrame (c x : conn.Conn B E) : Prop :=
  x = { c with
    incarnation.ack_owed := x.ack_owed
    changed := x.changed
    incarnation.cold_mask := x.cold_mask
    incarnation.timers := x.timers
    reports := x.reports
    incarnation.recv_cold := x.recv_cold
    incarnation.recv := { c.recv with
      next := x.recv.next
      urgent := x.recv.urgent
      unacknowledged := x.recv.unacknowledged
      fin := x.recv.fin }
    recv_buffer := x.recv_buffer
    early := x.early
    incarnation.state := x.state
    incarnation.keep_alive_at := x.keep_alive_at
    incarnation.user_timeout_at := x.user_timeout_at
    incarnation.tw_at_far := x.tw_at_far }

theorem tailFrame_refl (c : conn.Conn B E) : TailFrame c c := rfl

theorem tailFrame_trans {a b c : conn.Conn B E} (h1 : TailFrame a b) (h2 : TailFrame b c) :
    TailFrame a c := by
  unfold TailFrame at h1 h2 ⊢
  conv_lhs => rw [h2]
  conv_lhs => rw [h1]

/-- Text and peer-FIN processing keep the sender's flight bounds. -/
theorem TailFrame.planning_flight {before after : conn.Conn B E}
    {runsRef : core.convert.AsRef E (Slice assemble.Run)}
    {runsMut : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful runsRef runsMut}
    (h : TailFrame before after) (flight : PlanningFlightWf law before) :
    PlanningFlightWf law after := by
  unfold TailFrame at h
  rw [h]
  exact flight.kept rfl rfl rfl

/-- **`arrive_fin` changes only `TailFrame`'s fields**, from ESTABLISHED,
FIN-WAIT-1 or FIN-WAIT-2 with RCV.NXT below the limit, whatever the peer's FIN
and ours (`TcpLayerTopCloseArriveSpec.arrive_fin_spec`): the cold mask,
RCV.NXT, the FIN taken, the held runs, the state, the ACK and changed bits,
the timers, the keep-alive and user-timeout deadlines and the TIME-WAIT flag. -/
theorem arrive_fin_tailFrame {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) : TailFrame x c6 := by
  obtain ⟨c', run', again, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := TcpLayerArrive.ok_inj run'
  cases hf : x.recv.fin
  · obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hf
    rcases hst with hE | hW | h2
    · obtain ⟨off, on⟩ := est hE
      cases idle : x.idle
      · rw [off idle]; rfl
      · obtain ⟨_, _, e, -⟩ := on idle
        rw [e]; rfl
    · obtain ⟨unsent, sent⟩ := wait1 hW
      cases hxf : x.send.fin with
      | Sent at' =>
        obtain ⟨acked, pending⟩ := sent at' hxf
        by_cases done : x.send.una.val > at'.val
        · obtain ⟨_, e, -⟩ := acked done
          rw [e]; rfl
        · obtain ⟨off, on⟩ := pending done
          cases idle : x.idle
          · rw [off idle]; rfl
          · obtain ⟨_, _, e, -⟩ := on idle
            rw [e]; rfl
      | None =>
        obtain ⟨off, on⟩ := unsent (Or.inl hxf)
        cases idle : x.idle
        · rw [off idle]; rfl
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; rfl
      | Queued =>
        obtain ⟨off, on⟩ := unsent (Or.inr hxf)
        cases idle : x.idle
        · rw [off idle]; rfl
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; rfl
    · obtain ⟨_, e, -⟩ := wait2 h2
      rw [e]; rfl
  · have hntw : x.incarnation.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> (change x.incarnation.state = _ at h; rw [h]; intro h'; cases h')
    rw [(again hf).2 hntw]; rfl

/-- **`arrive_fin` empties the held runs when it takes the peer's FIN** (`early.clear()`,
RFC 9293 section 3.10.7.4, eighth check), from ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2
(`TcpLayerTopCloseArriveSpec.arrive_fin_spec`). -/
theorem arrive_fin_fresh_early {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hf : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) :
    c6.early = { x.early with len := 0#usize, dropped := 0#u64 } := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := TcpLayerArrive.ok_inj run'
  obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hf
  rcases hst with hE | hW | h2
  · obtain ⟨off, on⟩ := est hE
    cases idle : x.idle
    · rw [off idle]
    · obtain ⟨_, _, e, -⟩ := on idle
      rw [e]
  · obtain ⟨unsent, sent⟩ := wait1 hW
    cases hxf : x.send.fin with
    | Sent at' =>
      obtain ⟨acked, pending⟩ := sent at' hxf
      by_cases done : x.send.una.val > at'.val
      · obtain ⟨_, e, -⟩ := acked done
        rw [e]
      · obtain ⟨off, on⟩ := pending done
        cases idle : x.idle
        · rw [off idle]
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]
    | None =>
      obtain ⟨off, on⟩ := unsent (Or.inl hxf)
      cases idle : x.idle
      · rw [off idle]
      · obtain ⟨_, _, e, -⟩ := on idle
        rw [e]
    | Queued =>
      obtain ⟨off, on⟩ := unsent (Or.inr hxf)
      cases idle : x.idle
      · rw [off idle]
      · obtain ⟨_, _, e, -⟩ := on idle
        rw [e]
  · obtain ⟨_, e, -⟩ := wait2 h2
    rw [e]

/-- `hold_fin` keeps the held runs or cuts them at the FIN (`TcpLayerTier1.hold_fin_cases`). -/
theorem hold_fin_early_le {x y : conn.Conn B E} {at_ : U64}
    (run : arrive.Conn.hold_fin iR iM eR eM x at_ = ok y) :
    y.early.len.val ≤ x.early.len.val := by
  rcases TcpLayerTier1.hold_fin_cases iR iM eR eM x y at_ run with rfl | ⟨_, _, rfl, _, le⟩ |
    ⟨_, _, -, rfl, lt⟩
  · exact Nat.le_refl _
  · exact le
  · exact Nat.le_of_lt lt

/-- ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2: the states that take text (`arrive_text`'s
`takes_text`). -/
def TakesText (s : conn.State) : Prop := s = .Established ∨ s = .FinWait1 ∨ s = .FinWait2

/-- **The state `arrive_text` leaves on an open row** (RFC 9293 section
3.10.7.4, eighth check): the row's state, or, on the peer's FIN taken in
order, CLOSE-WAIT from ESTABLISHED ("Enter the CLOSE-WAIT state"), CLOSING
from FIN-WAIT-1 with our FIN not acknowledged, TIME-WAIT from FIN-WAIT-1 with
our FIN acknowledged ("If our FIN has been ACKed ... enter TIME-WAIT"), and
TIME-WAIT from FIN-WAIT-2 ("Enter the TIME-WAIT state"). -/
def OpenTailState (a b : conn.Conn B E) : Prop :=
  b.state = a.state ∨
  (a.state = .Established ∧ b.state = .CloseWait) ∨
  (a.state = .FinWait1 ∧ b.state = .Closing) ∨
  (a.state = .FinWait1 ∧ b.state = .TimeWait ∧
    ∃ at' : U64, a.send.fin = .Sent at' ∧ at'.val < a.send.una.val) ∨
  (a.state = .FinWait2 ∧ b.state = .TimeWait)

/-- **`arrive_fin` from ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2** leaves one of
`OpenTailState`'s states (`TcpLayerTopCloseArriveSpec.arrive_fin_spec`, the
arms of `arrive_fin_tailFrame`). -/
theorem arrive_fin_open_state {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) : OpenTailState x c6 := by
  obtain ⟨c', run', again, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := TcpLayerArrive.ok_inj run'
  cases hf : x.recv.fin
  · obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hf
    rcases hst with hE | hW | h2
    · obtain ⟨off, on⟩ := est hE
      cases idle : x.idle
      · rw [off idle]; exact Or.inr (Or.inl ⟨hE, rfl⟩)
      · obtain ⟨_, _, e, -⟩ := on idle
        rw [e]; exact Or.inr (Or.inl ⟨hE, rfl⟩)
    · obtain ⟨unsent, sent⟩ := wait1 hW
      cases hxf : x.send.fin with
      | Sent at' =>
        obtain ⟨acked, pending⟩ := sent at' hxf
        by_cases done : x.send.una.val > at'.val
        · obtain ⟨_, e, -⟩ := acked done
          rw [e]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hW, rfl, at', hxf, done⟩)))
        · obtain ⟨off, on⟩ := pending done
          cases idle : x.idle
          · rw [off idle]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
          · obtain ⟨_, _, e, -⟩ := on idle
            rw [e]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
      | None =>
        obtain ⟨off, on⟩ := unsent (Or.inl hxf)
        cases idle : x.idle
        · rw [off idle]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
      | Queued =>
        obtain ⟨off, on⟩ := unsent (Or.inr hxf)
        cases idle : x.idle
        · rw [off idle]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
    · obtain ⟨_, e, -⟩ := wait2 h2
      rw [e]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, rfl⟩)))
  · have hntw : x.incarnation.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> (change x.incarnation.state = _ at h; rw [h]; intro h'; cases h')
    rw [(again hf).2 hntw]; exact Or.inl rfl

#print axioms arrive_fin_open_state

/-- A row with the state and the send side of `a` stands in for `a` in
`OpenTailState`. -/
theorem openTailState_of_same {a x b : conn.Conn B E} (h : OpenTailState x b)
    (hs : x.state = a.state) (hsend : x.send = a.send) : OpenTailState a b := by
  rcases h with e | ⟨h1, e⟩ | ⟨h1, e⟩ | ⟨h1, e, at', hf, hlt⟩ | ⟨h1, e⟩
  · exact Or.inl (e.trans hs)
  · exact Or.inr (Or.inl ⟨hs.symm.trans h1, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hs.symm.trans h1, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs.symm.trans h1, e, at', (by rw [← hsend]; exact hf), (by rw [← hsend]; exact hlt)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs.symm.trans h1, e⟩)))

/-- What `TailFrame` keeps: the receive edge, the send side, the clock and the
RTT estimator. -/
theorem tailFrame_facts {c d : conn.Conn B E} (h : TailFrame c d) :
    d.recv.edge = c.recv.edge ∧ d.send = c.send ∧ d.now = c.now ∧ d.rtt = c.rtt :=
  ⟨by rw [h], by rw [h], by rw [h], by rw [h]⟩

/-- A row in the state of `b` stands in for `b` in `OpenTailState`. -/
theorem openTailState_restate {a b b' : conn.Conn B E} (h : OpenTailState a b)
    (hs : b'.state = b.state) : OpenTailState a b' := by
  unfold OpenTailState at h ⊢
  rw [hs]
  exact h

/-- A row that takes text after an `OpenTailState` move came from a row that takes text. -/
theorem OpenTailState.takes {a b : conn.Conn B E} (h : OpenTailState a b)
    (hb : TakesText b.state) : TakesText a.state := by
  rcases h with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · rw [← e]; exact hb
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)

/-- An `OpenTailState` move that leaves the state ends in CLOSE-WAIT, CLOSING or TIME-WAIT,
which take no text. -/
theorem OpenTailState.left_takes {a b : conn.Conn B E} (h : OpenTailState a b)
    (ne : b.state ≠ a.state) : ¬ TakesText b.state := by
  rcases h with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, e⟩
  · exact absurd e ne
  all_goals (rw [e]; intro t; rcases t with t | t | t <;> cases t)

theorem OpenTailState.finWait2_state {a b : conn.Conn B E} (h : OpenTailState a b)
    (waiting : b.state = .FinWait2) : b.state = a.state := by
  by_contra different
  exact h.left_takes different (Or.inr (Or.inr waiting))

/-- **One step of the text stage on a row that takes text** (`arrive_text`
and its parts on ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2 rows, RFC 9293
section 3.10.7.4, seventh and eighth checks): only `TailFrame`'s fields
change; the state moves only as `OpenTailState` allows; the retransmission
timer is kept, or off in TIME-WAIT; the state and the receive FIN bit are
kept, or the peer's FIN is taken with its ACK owed and the state left; an
owed ACK stays owed; the cold summary is sound; RCV.NXT is at most the old
receive edge. -/
structure OpenTextStep (c d : conn.Conn B E) : Prop where
  frame : TailFrame c d
  state : OpenTailState c d
  timer : d.timers.retransmit = c.timers.retransmit ∨
    (d.state = .TimeWait ∧ d.timers.retransmit = seq.FAR)
  fin : (d.state = c.state ∧ d.recv.fin = c.recv.fin) ∨
    (d.recv.fin = true ∧ d.ack_owed = true ∧ d.state ≠ c.state)
  owed : c.ack_owed = true → d.ack_owed = true
  sound : ColdMaskSound d
  next : d.recv.next.val ≤ c.recv.edge.val
  /-- The held runs grow only on a row that takes text (`hold_early`). -/
  early : TakesText c.state ∨ d.early.len.val ≤ c.early.len.val
  /-- A step that leaves the state took the peer's FIN, which empties the held runs. -/
  cleared : d.state ≠ c.state → d.early.len = 0#usize
  finWait2_timer : d.state = .FinWait2 →
    d.timers.time_wait = c.timers.time_wait ∧ d.tw_at_far = c.tw_at_far

/-- **A step of the text stage that keeps the state** (`note_urgent`,
`hold_early`, in-order text before a held FIN, `text_taken`, `hold_fin`): an
`OpenTextStep` with the state, the receive FIN bit and the retransmission
timer kept. -/
structure KeepTextStep (c d : conn.Conn B E) : Prop where
  frame : TailFrame c d
  state : d.state = c.state
  fin : d.recv.fin = c.recv.fin
  timer : d.timers.retransmit = c.timers.retransmit
  owed : c.ack_owed = true → d.ack_owed = true
  sound : ColdMaskSound d
  next : d.recv.next.val ≤ c.recv.edge.val
  /-- The held runs grow only on a row that takes text (`hold_early`). -/
  early : TakesText c.state ∨ d.early.len.val ≤ c.early.len.val
  closing_timer : d.state = .FinWait2 →
    d.timers.time_wait = c.timers.time_wait ∧ d.tw_at_far = c.tw_at_far

theorem KeepTextStep.trans {a b c : conn.Conn B E} (h1 : KeepTextStep a b)
    (h2 : KeepTextStep b c) : KeepTextStep a c := by
  refine ⟨tailFrame_trans h1.frame h2.frame, h2.state.trans h1.state, h2.fin.trans h1.fin,
    h2.timer.trans h1.timer, fun h => h2.owed (h1.owed h), h2.sound,
    by rw [← (tailFrame_facts h1.frame).1]; exact h2.next, ?_,
    fun waiting =>
      let first := h1.closing_timer (h2.state.symm.trans waiting)
      let second := h2.closing_timer waiting
      ⟨second.1.trans first.1, second.2.trans first.2⟩⟩
  rcases h1.early with s | le1
  · exact Or.inl s
  · rcases h2.early with s | le2
    · exact Or.inl (by rw [← h1.state]; exact s)
    · exact Or.inr (Nat.le_trans le2 le1)

theorem openTextStep_of_keep {c d : conn.Conn B E} (h : KeepTextStep c d) : OpenTextStep c d :=
  ⟨h.frame, Or.inl h.state, Or.inl h.timer, Or.inl ⟨h.state, h.fin⟩, h.owed, h.sound, h.next,
    h.early, fun ne => absurd h.state ne, h.closing_timer⟩

/-- An `OpenTextStep` that kept the state and the receive FIN bit from an
ESTABLISHED / FIN-WAIT row kept its timer too. -/
theorem OpenTextStep.toKeep {c d : conn.Conn B E} (h : OpenTextStep c d)
    (hs : d.state = c.state) (hf : d.recv.fin = c.recv.fin) (hc : c.state ≠ .TimeWait) :
    KeepTextStep c d := by
  refine ⟨h.frame, hs, hf, ?_, h.owed, h.sound, h.next, h.early, h.finWait2_timer⟩
  rcases h.timer with t | ⟨tw, -⟩
  · exact t
  · exact absurd (hs.symm.trans tw) hc

theorem OpenTextStep.keep {a b c : conn.Conn B E} (h1 : OpenTextStep a b)
    (h2 : KeepTextStep b c) : OpenTextStep a c := by
  refine ⟨tailFrame_trans h1.frame h2.frame, openTailState_restate h1.state h2.state, ?_, ?_,
    fun h => h2.owed (h1.owed h), h2.sound, by rw [← (tailFrame_facts h1.frame).1]; exact h2.next,
    ?_, ?_, fun waiting =>
      let first := h1.finWait2_timer (h2.state.symm.trans waiting)
      let second := h2.closing_timer waiting
      ⟨second.1.trans first.1, second.2.trans first.2⟩⟩
  · rw [h2.timer, h2.state]
    exact h1.timer
  · rw [h2.state, h2.fin]
    rcases h1.fin with ⟨e, f⟩ | ⟨f, o, ne⟩
    · exact Or.inl ⟨e, f⟩
    · exact Or.inr ⟨f, h2.owed o, ne⟩
  · rcases h1.early with s | le1
    · exact Or.inl s
    · rcases h2.early with s | le2
      · exact Or.inl (h1.state.takes s)
      · exact Or.inr (Nat.le_trans le2 le1)
  · intro ne
    have left : b.state ≠ a.state := by rw [← h2.state]; exact ne
    have zero := h1.cleared left
    rcases h2.early with s | le2
    · exact absurd s (h1.state.left_takes left)
    · rw [zero] at le2
      scalar_tac

theorem KeepTextStep.then_open {a b c : conn.Conn B E} (h1 : KeepTextStep a b)
    (h2 : OpenTextStep b c) : OpenTextStep a c := by
  refine ⟨tailFrame_trans h1.frame h2.frame,
    openTailState_of_same h2.state h1.state (tailFrame_facts h1.frame).2.1, ?_, ?_,
    fun h => h2.owed (h1.owed h), h2.sound, by rw [← (tailFrame_facts h1.frame).1]; exact h2.next,
    ?_, (fun ne => h2.cleared (by rw [h1.state]; exact ne)), fun waiting =>
      let first := h1.closing_timer ((h2.state.finWait2_state waiting).symm.trans waiting)
      let second := h2.finWait2_timer waiting
      ⟨second.1.trans first.1, second.2.trans first.2⟩⟩
  · rw [← h1.timer]
    exact h2.timer
  · rw [← h1.state, ← h1.fin]
    exact h2.fin
  · rcases h1.early with s | le1
    · exact Or.inl s
    · rcases h2.early with s | le2
      · exact Or.inl (by rw [← h1.state]; exact s)
      · exact Or.inr (Nat.le_trans le2 le1)

/-- **`arrive_fin` on a row that has not taken the peer's FIN** (ESTABLISHED,
FIN-WAIT-1, FIN-WAIT-2; RFC 9293 section 3.10.7.4, eighth check): it takes the
FIN (`recv.fin`), owes its ACK, and leaves the state for CLOSE-WAIT, CLOSING or
TIME-WAIT (`arrive_fin_spec`). -/
theorem arrive_fin_fresh {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) :
    c6.recv.fin = true ∧ c6.ack_owed = true ∧ c6.state ≠ x.state := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  have hc : c6 = c' := TcpLayerArrive.ok_inj run'
  rw [hc]
  obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hfresh
  rcases hst with hE | hW | h2
  · rw [hE]
    cases idle : x.idle
    · rw [(est hE).1 idle]
      exact ⟨rfl, rfl, by show conn.State.CloseWait ≠ conn.State.Established; intro h; cases h⟩
    · obtain ⟨_, _, e, -⟩ := (est hE).2 idle
      rw [e]
      exact ⟨rfl, rfl, by show conn.State.CloseWait ≠ conn.State.Established; intro h; cases h⟩
  · rw [hW]
    have closing : ∀ (h : x.send.fin = .None ∨ x.send.fin = .Queued),
        c'.recv.fin = true ∧ c'.ack_owed = true ∧ c'.state ≠ .FinWait1 := by
      intro h
      cases idle : x.idle
      · rw [((wait1 hW).1 h).1 idle]
        exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
      · obtain ⟨_, _, e, -⟩ := ((wait1 hW).1 h).2 idle
        rw [e]
        exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
    cases hf : x.send.fin with
    | None => exact closing (Or.inl hf)
    | Queued => exact closing (Or.inr hf)
    | Sent at' =>
      by_cases hu : x.send.una.val > at'.val
      · obtain ⟨tm, e, -⟩ := ((wait1 hW).2 at' hf).1 hu
        rw [e]
        exact ⟨rfl, rfl, by show conn.State.TimeWait ≠ conn.State.FinWait1; intro h; cases h⟩
      · cases idle : x.idle
        · rw [(((wait1 hW).2 at' hf).2 hu).1 idle]
          exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
        · obtain ⟨_, _, e, -⟩ := (((wait1 hW).2 at' hf).2 hu).2 idle
          rw [e]
          exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
  · obtain ⟨tm, e, -⟩ := wait2 h2
    rw [h2, e]
    exact ⟨rfl, rfl, by show conn.State.TimeWait ≠ conn.State.FinWait2; intro h; cases h⟩

/-- **`arrive_fin` keeps the cold summary sound** on a row that has not taken
the peer's FIN: the summary refreshed over the cleared runs
(`arrive_fin_spec`), the state moved between synchronized states (the
summary reads the state only to tell CLOSED, LISTEN and SYN-SENT apart). -/
theorem arrive_fin_open_sound {x y : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok y) : ColdMaskSound y := by
  obtain ⟨actual, eq, -, first⟩ := arrive_fin_spec iR iM eR eM x hlim
  rw [run] at eq
  obtain rfl := TcpLayerArrive.ok_inj eq
  obtain ⟨_, _, _, _, sound, est, wait1, wait2, -⟩ := first hfresh
  rcases hst with hE | hW | h2
  · change x.incarnation.state = .Established at hE
    cases idle : x.idle
    · rw [(est hE).1 idle]
      simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hE] using sound
    · obtain ⟨_, _, e, -⟩ := (est hE).2 idle
      rw [e]
      simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hE] using sound
  · change x.incarnation.state = .FinWait1 at hW
    cases hf : x.send.fin with
    | None =>
      cases idle : x.idle
      · rw [((wait1 hW).1 (Or.inl hf)).1 idle]
        simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
      · obtain ⟨_, _, e, -⟩ := ((wait1 hW).1 (Or.inl hf)).2 idle
        rw [e]
        simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
    | Queued =>
      cases idle : x.idle
      · rw [((wait1 hW).1 (Or.inr hf)).1 idle]
        simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
      · obtain ⟨_, _, e, -⟩ := ((wait1 hW).1 (Or.inr hf)).2 idle
        rw [e]
        simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
    | Sent at' =>
      by_cases hu : x.send.una.val > at'.val
      · obtain ⟨tm, e, -⟩ := ((wait1 hW).2 at' hf).1 hu
        rw [e]
        simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
      · cases idle : x.idle
        · rw [(((wait1 hW).2 at' hf).2 hu).1 idle]
          simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
        · obtain ⟨_, _, e, -⟩ := (((wait1 hW).2 at' hf).2 hu).2 idle
          rw [e]
          simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
  · change x.incarnation.state = .FinWait2 at h2
    obtain ⟨tm, e, -⟩ := wait2 h2
    rw [e]
    simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, h2] using sound

/-- **`arrive_fin` as a text-stage step** from ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2: a first FIN (RCV.NXT below the edge) is taken (`arrive_fin_fresh`,
`arrive_fin_tailFrame`, `arrive_fin_open_state`, `arrive_fin_open_timer_frame`,
`arrive_fin_open_sound`); a repeated one only owes an ACK. -/
theorem arrive_fin_open_step {x y : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hle : x.recv.next.val ≤ x.recv.edge.val)
    (hlt : x.recv.fin = false → x.recv.next.val < x.recv.edge.val)
    (hlim : x.recv.next.val < seq.LIMIT.val) (mask : ColdMaskSound x)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok y) : OpenTextStep x y := by
  cases hf : x.recv.fin
  · obtain ⟨r6, o6, s6⟩ := arrive_fin_fresh iR iM eR eM hst hf hlim run
    have timer := (arrive_fin_open_timer_frame iR iM eR eM x y hst hf hlim run).2.2.2.2
    have next := (TcpLayerArrive.arrive_fin_next iR iM eR eM x y run).1
    have early := arrive_fin_fresh_early iR iM eR eM hst hf hlim run
    have state := arrive_fin_open_state iR iM eR eM hst hlim run
    refine ⟨arrive_fin_tailFrame iR iM eR eM hst hlim run,
      state, timer, Or.inr ⟨r6, o6, s6⟩, fun _ => o6,
      arrive_fin_open_sound iR iM eR eM hst hf hlim run, ?_, Or.inl hst,
      (fun _ => by rw [early]), fun waiting => (s6 (state.finWait2_state waiting)).elim⟩
    have lt := hlt hf
    change y.incarnation.recv.next.val ≤ x.recv.edge.val
    rw [next]
    change x.recv.next.val + (if x.recv.fin = true then 0 else 1) ≤ x.recv.edge.val
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · obtain ⟨y', run', again, -⟩ := arrive_fin_spec iR iM eR eM x hlim
    have hy : y = y' := TcpLayerArrive.ok_inj (run.symm.trans run')
    have hntw : x.incarnation.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> (change x.incarnation.state = _ at h; rw [h]; intro h'; cases h')
    rw [hy, (again hf).2 hntw]
    exact openTextStep_of_keep ⟨rfl, rfl, rfl, rfl, fun _ => rfl, mask, hle, Or.inl hst, fun _ => ⟨rfl, rfl⟩⟩

/-- **`arrive_fin` again after the peer's FIN was taken** (the segment's own
FIN after held text reached a kept FIN): in TIME-WAIT the 2 MSL timer
restarts (`enter_time_wait`, the retransmission timer off), elsewhere only an
ACK is owed; the step from `c` stays an `OpenTextStep`. -/
theorem OpenTextStep.repeat_fin {c x y : conn.Conn B E} (h : OpenTextStep c x)
    (hf : x.recv.fin = true) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok y) : OpenTextStep c y := by
  obtain ⟨y', run', again, -⟩ := arrive_fin_spec iR iM eR eM x hlim
  have hy : y = y' := TcpLayerArrive.ok_inj (run.symm.trans run')
  have hxe : x.recv.edge = c.recv.edge := (tailFrame_facts h.frame).1
  by_cases htw : x.incarnation.state = .TimeWait
  · obtain ⟨tm, e0, far, -⟩ := (again hf).1 htw
    have e := hy.trans e0
    have ys : y.state = x.state := by rw [e]; exact htw.symm
    have ystw : y.state = .TimeWait := by rw [e]
    have yo : y.ack_owed = true := by rw [e]
    have yf : y.recv.fin = x.recv.fin := by rw [e]
    have ye : y.early = x.early := by rw [e]
    refine ⟨tailFrame_trans h.frame (by rw [e]; rfl), openTailState_restate h.state ys,
      Or.inr ⟨ystw, by rw [e]; exact far⟩, ?_, fun _ => yo, ?_, ?_, by rw [ye]; exact h.early,
      (fun ne => by rw [ye]; exact h.cleared (by rw [← ys]; exact ne)),
      fun waiting => by rw [ystw] at waiting; cases waiting⟩
    · rcases h.fin with ⟨s, f⟩ | ⟨f, -, ne⟩
      · exact Or.inl ⟨ys.trans s, yf.trans f⟩
      · exact Or.inr ⟨yf.trans f, yo, by rw [ys]; exact ne⟩
    · rw [e]
      simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, htw] using h.sound
    · rw [e]
      exact h.next
  · rw [hy, (again hf).2 htw]
    exact h.keep ⟨rfl, rfl, rfl, rfl, fun _ => rfl, h.sound, by rw [hxe]; exact h.next,
      Or.inr (Nat.le_refl _), fun _ => ⟨rfl, rfl⟩⟩

/-- **Joining held text as a text-stage step** from ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2: the join keeps the state (`join_early_held_before_fin_spec`); if
RCV.NXT reaches a kept FIN below the edge, `arrive_fin` takes it
(`arrive_fin_open_step`). -/
theorem join_early_held_open_frame (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM) {c final : conn.Conn B E} (lo : Nat)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (sound : ColdMaskSound c) (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (lower : lo ≤ c.recv.next.val) (window : c.recv.next.val ≤ c.recv.edge.val)
    (bounded : c.recv.edge.val ≤ seq.LIMIT.val)
    (run : arrive.Conn.join_early_held iR iM eR eM c = ok final) :
    OpenTextStep c final := by
  obtain ⟨mask, next, buffer, early, joined, _, upper, _, _, _, _, _, _, _, assembled, _, -⟩ :=
    join_early_held_before_fin_spec iR iM eR eM lwB lwE c lo sound ring runs lower window
  let beforeFin := { c with
    incarnation.ack_owed := true, incarnation.cold_mask := mask,
    incarnation.recv.next := next, recv_buffer := buffer, early := early }
  have keep : KeepTextStep c beforeFin :=
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, assembled, (Nat.le_min.mp upper).1, Or.inl state, fun _ => ⟨rfl, rfl⟩⟩
  change arrive.Conn.join_early_held iR iM eR eM c =
    (if next = c.recv_cold.early_fin ∧ next < c.recv.edge
      then arrive.Conn.arrive_fin iR iM eR eM beforeFin else ok beforeFin) at joined
  rw [run] at joined
  by_cases reached : next = c.recv_cold.early_fin ∧ next < c.recv.edge
  · rw [ite_eq_left reached] at joined
    have nextLimit : beforeFin.recv.next.val < seq.LIMIT.val := Nat.lt_of_lt_of_le reached.2 bounded
    exact keep.then_open (arrive_fin_open_step iR iM eR eM (x := beforeFin) state
      (Nat.le_of_lt reached.2) (fun _ => reached.2) nextLimit assembled joined.symm)
  · rw [ite_eq_right reached] at joined
    obtain rfl := TcpLayerArrive.ok_inj joined
    exact openTextStep_of_keep keep

/-- The accepted portion of an in-order segment ends before the run
that backs the active peer FIN. -/
def CappedTextBeforeFinRun (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (seg : arrive.Seg) (position : U64) : Prop :=
  ∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
    held.2 = c.recv_cold.early_fin.val ∧
    c.recv.next.val + min
      (min (min (seg.text.val - (c.recv.next.val - position.val))
        (c.recv.edge.val - c.recv.next.val))
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
      (c.recv_cold.early_fin.val - c.recv.next.val) < held.1

/-- Exact receive-ring and run-table readback for in-order text that
stops before consuming a backed FIN. -/
def PendingFinReceiveBytes (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM) (c final : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8) (position : U64) : Prop :=
  let board := TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len
  let remaining := TcpLayerSackInv.boardOf (lwE.view final.early.rows) final.early.len
  c.recv.next.val ≤ final.recv.next.val ∧
  final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs ∧
  final.recv_buffer.len.val = c.recv_buffer.len.val + (final.recv.next.val - c.recv.next.val) ∧
  RingWf lwB final.recv_buffer ∧
  TcpLayerSackInv.RunsInv lwE final.early final.recv.next.val c.recv.edge.val ∧
  (∀ q, c.recv.next.val ≤ q → q < final.recv.next.val →
    inBoard board q ∨
      (max position.val c.recv.next.val ≤ q ∧ q < min (position.val + seg.text.val) c.recv.edge.val)) ∧
  ¬ inBoard board final.recv.next.val ∧
  (c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val →
    ¬ (max position.val c.recv.next.val ≤ final.recv.next.val ∧
      final.recv.next.val < min (position.val + seg.text.val) c.recv.edge.val)) ∧
  (∀ q, inBoard remaining q ↔ inBoard board q ∧ final.recv.next.val ≤ q) ∧
  (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB final.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
  (∀ k, k < final.recv.next.val - c.recv.next.val →
    let q := c.recv.next.val + k
    ringByteAt lwB final.recv_buffer (c.recv_buffer.len.val + k) =
      if inBoard board q then ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)
      else UInt8.ofNat (bytes.val.getD (seg.at.val + (q - position.val)) 0#u8).val) ∧
  (∀ q, inBoard remaining q →
    ringByteAt lwB final.recv_buffer (final.recv_buffer.len.val + (q - final.recv.next.val)) =
      ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val))) ∧
  (lwB.view final.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
  (lwE.view final.early.rows).length = (lwE.view c.early.rows).length

#print axioms arrive_fin_open_step

#print axioms join_early_held_open_frame

end ConnText

#print axioms arrive_fin_open_timer_frame

end TcpLayerTopCloseArriveTextSpec
