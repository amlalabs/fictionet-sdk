import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Lemmas.NothingLeft.PutOff
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # The hold of a row after an ECN-Echo, read in the log

RFC 3168 6.1.2: after an ECN-Echo at a congestion window of one segment new data waits for the retransmission
timer. A row that holds has that echo in its log (`HoldStart`), and with nothing in flight the timer runs out when
the hold ends. So once `prepare` gives no segment, the timeout after the echo is still ahead, under every reading of
the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerEcnEcho TcpLayerNothingLeft

set_option autoImplicit false

namespace TcpLayerLate

/-- The echo that holds new data in one log holds it in the other, for as long. -/
theorem held_alike {Message : Type} {a₁ a₂ : Agreed} {front₁ front₂ tail : List (Entry Message)} {p : RtoProfile}
    {ends : Rat} (one : Uniq.Front front₁)
    (along : ∀ n, SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
      SameView a₁ a₂ (front₁ ++ tail.take n) (front₂ ++ tail.take n))
    (held : EchoHoldsUntil p a₁ (front₁ ++ tail) ends) : EchoHoldsUntil p a₂ (front₂ ++ tail) ends := by
  obtain ⟨k, x, m, at_, echo, bound, none_⟩ := held
  by_cases early : k < front₁.length
  · rw [List.getElem?_append_left early] at at_
    rw [List.take_append_of_le_length early.le] at echo
    exact absurd (.inr (.inl echo)) (no_start_in_front (y := 0) one at_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp early)
  have there (j : Nat) : (front₂ ++ tail)[front₂.length + j]? = (front₁ ++ tail)[front₁.length + j]? := by
    simp [List.getElem?_append_right]
  refine ⟨front₂.length + n, x, m, (there n).trans at_, ?_, bound.trans_eq (by rw [whole_alike along]), fun j after => ?_⟩
  · rw [List.take_length_add_append] at echo ⊢
    exact ((along n).2.firstEcho (along n).1 x).mp echo
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt after
    rw [Nat.add_assoc, Nat.add_assoc, there]
    exact none_ _ (by omega)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {own cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
  {h h' : List LayerEv} {now : U64}

/-- A connection with nothing in flight whose row holds after a `prepare` with no segment was put off by the layer
below at this time, or its log has the echo, and the timeout after it is not over. -/
theorem put_off_or_held (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu s' l' h')
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l') own (tcpCookieTags cookieKey))
    (rows : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s' own l')
    (notBefore : NotBeforeInv deviceMtu mem laws s' own l')
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l') cs (tcpCookieTags cookieKey))
    {i : Usize} {row : conn.Conn Bf Rn} {inc₀ inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s' own l' i row inc₀)
    (named : slotRecordId i row ∈ names (toHostLog l')) (member : inc ∈ cs (slotRecordId i row))
    (live : ended inc.proto = false) (tcb : Uniq.tcbsOf inc ≠ []) (tcb₀ : Uniq.tcbsOf inc₀ ≠ [])
    (same : inc₀.proto = inc.proto)
    (scale : windowScaleSeen inc₀.proto = true → inc₀.agreed.sndShift = inc.agreed.sndShift)
    (four : HasFourTuple row.state) (timed : row.state ≠ .TimeWait) (idle : row.send.una = row.send.max)
    (hold : row.ecn.timer_hold = true) :
    (Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred (max s.clock.val (callTime now)) (slotRecordId i row) ∈ l') ∨
      EchoHoldsUntil tcpEndpointConfig.rto inc.agreed (entries inc.log)
        ((max s.clock.val (callTime now) + 1 : Nat) : Rat) := by
  refine (put_off_or_ahead rel run rel'.host_queue active.1 active.2.1).imp_right fun ahead => ?_
  have start := (rows.recovery active.1 active.2.2.1).hold_start
  have wake := notBefore.timers_wake_eq i row active.1
  rw [start.timer ⟨four, timed⟩ hold idle] at wake
  obtain ⟨front₁, front₂, tail, log₁, log₂, one, along⟩ :=
    log_alike_of_row rel' reads₀ rows.rows reads named member live tcb active rfl tcb₀ same scale
  obtain ⟨k, x, m, at_, echo, bound, none_⟩ := start.held ⟨four, timed⟩ hold
  have ends : ((max s.clock.val (callTime now) + 1 : Nat) : Rat) ≤ row.ecn.hold_end.val := by
    exact_mod_cast (by omega : max s.clock.val (callTime now) + 1 ≤ row.ecn.hold_end.val)
  rw [log₂]
  exact held_alike one along (log₁ ▸ ⟨k, x, m, at_, echo, ends.trans bound, none_⟩)

end TcpLayerLate
