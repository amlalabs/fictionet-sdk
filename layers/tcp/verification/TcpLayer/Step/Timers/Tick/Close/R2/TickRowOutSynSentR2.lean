import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseR2Row
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseR2

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem tick_row_out_r2_with_reads
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (rel : TcpTopRel mem laws config key cookieKey s l h) (clock : s.clock = now)
    (slot : SlotSome mem s at_ row)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (notIdle : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (reached : R2Hit row now)
    (retry : R2RetryMatches laws l at_ row now)
    (direct : ¬ (row.state = .SynReceived ∧
      TcpLayerReturnsToListen.returnsToListen row = true))
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    [noCookie : NoCookieKey cookieKey] :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨out, es, holds, atNow, own, cs', reads, rows, notBefore, due, other, _⟩ :=
    tick_row_out_r2_with_timing hR hRows oldNotBefore oldDue rel clock slot wake notIdle
      retransmit outstanding reached retry direct tick
  exact ⟨out, es, holds, atNow, own, cs', reads, rows, notBefore, due, other⟩

theorem tick_row_out_r2
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey s l h) (clock : s.clock = now)
    (slot : SlotSome mem s at_ row)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (notIdle : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (reached : R2Hit row now)
    (retry : R2RetryMatches laws l at_ row now)
    (direct : ¬ (row.state = .SynReceived ∧
      TcpLayerReturnsToListen.returnsToListen row = true))
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    [noCookie : NoCookieKey cookieKey] :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey s l h at_ row now closed s'  := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, hR, hRows, oldNotBefore, oldDue⟩ := rel.witness
  exact (tick_row_out_r2_with_reads hR hRows oldNotBefore oldDue rel clock slot wake notIdle retransmit outstanding reached retry direct tick).1

#print axioms tick_row_out_r2_with_reads

/-- Before SYN acknowledgment, the R2 clock and limit come from the actual SYN send fold. -/
theorem tick_row_out_syn_r2
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey s l h) (clock : s.clock = now)
    (slot : SlotSome mem s at_ row)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (notIdle : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (syn : row.send.una = row.send.iss)
    (elapsed : row.retrans.retry_since.val < seq.FAR.val ∧
      180000 ≤ now.val - row.retrans.retry_since.val)
    (counted : conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val)
    (retry : R2RetryMatches laws l at_ row now)
    (direct : ¬ (row.state = .SynReceived ∧
      TcpLayerReturnsToListen.returnsToListen row = true))
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    [noCookie : NoCookieKey cookieKey] :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey s l h at_ row now closed s' := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, _, rows, notBefore, due⟩ := rel.witness
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot
  have limit := inv.retrans_limits_wf
  apply tick_row_out_r2 rel clock slot wake notIdle retransmit outstanding ?_ retry direct tick
  simp only [R2Hit, syn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    limit, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true]
  exact ⟨elapsed.1, counted, by rw [seq.FAR_val]; decide, elapsed.2⟩

/-- A SYN-SENT R2 expiry closes directly; its invariant supplies the unacknowledged SYN. -/
theorem tick_row_out_syn_sent_r2
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey s l h) (clock : s.clock = now)
    (slot : SlotSome mem s at_ row) (state : row.state = .SynSent)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (notIdle : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (elapsed : row.retrans.retry_since.val < seq.FAR.val ∧
      180000 ≤ now.val - row.retrans.retry_since.val)
    (counted : conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val)
    (retry : R2RetryMatches laws l at_ row now)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    [noCookie : NoCookieKey cookieKey] :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey s l h at_ row now closed s' := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, _, rows, notBefore, due⟩ := rel.witness
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot
  have live : HasFourTuple row.state := by rw [state]; trivial
  have syn := (inv.syn_una_iss_sync live).1 (Or.inl state)
  apply tick_row_out_syn_r2 rel clock slot wake notIdle retransmit outstanding syn elapsed counted retry ?_ tick
  rintro ⟨same, _⟩
  rw [state] at same
  cases same

end

end TcpLayerTopTimersTickCloseR2

#print axioms TcpLayerTopTimersTickCloseR2.tick_row_out_r2
#print axioms TcpLayerTopTimersTickCloseR2.tick_row_out_syn_r2
#print axioms TcpLayerTopTimersTickCloseR2.tick_row_out_syn_sent_r2
