import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Lemmas.Late.RowWake
import TcpLayer.Lemmas.Late.UserTimeout

/-! # The wake comes no later than a user timeout

Under every reading of the log that has the window scale the host took. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {w : U64}
  {cs : Nat → List (Inc Msg)}

/-- A row in SYN-RECEIVED with SND.NXT at ISS plans its SYN,ACK. -/
theorem plans_syn_ack {row : conn.Conn Bf Rn} (state : row.state = .SynReceived)
    (atIss : row.send.next = row.send.iss) : Plans mem row := by
  intro p plan
  change output.Conn.plan _ _ _ _ row = ok p at plan
  rw [TcpEffect.plan_of_synReceived _ _ _ _ state, TcpEffect.plan_syn_received_at_iss _ _ _ _ atIss] at plan
  cases TcpLayerScoreboard.ok_inj plan
  nofun

/-- A user timeout that has run out by `t` is not before the wake, or not before the host's clock. -/
theorem wake_before_user_timeout_over (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) {t : Nat}
    (over : userTimeoutExpiredAt inc.agreed (entries inc.log) t = true) :
    w.val ≤ max s.clock.val t := by
  by_contra later
  have near : max s.clock.val t < seq.FAR.val := by
    have : w.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
    omega
  obtain ⟨at_, isAt⟩ : ∃ at_ : U64, at_.val = max s.clock.val t :=
    ⟨U64.ofNatCore (max s.clock.val t) (by have := seq.FAR_val; scalar_tac), by simp⟩
  rw [← isAt] at later near
  refine absurd over (Bool.not_eq_true _ ▸ unexpired_before (u := at_.val) ?_ (by omega))
  refine unexpired_in_readings rel reads named member live first took
    fun own reads₀ rows notBefore due i row inc₀ active four _ =>
      user_timeout_row rel.toRel (by omega) near reads₀ rows notBefore due active four
        (fun (armed : row.user_timeout_at.val < seq.FAR.val) => ?_)
        fun state atIss owes stays => ?_
  all_goals have row_ := wake_row rows.1 rel.toRel.host_queue active.1 active.2.1 run
  · change _ < row.user_timeout_at.val
    have wakes := notBefore.timers_wake_eq i row active.1
    have idle := (notBefore.idle_deadlines_exact i row active.1).1
    by_cases putOff : RowPutOff s row
    · obtain ⟨timers, now⟩ := row_.2 putOff
      rw [← putOff.2] at timers
      by_contra reached
      have ahead : ¬ row.user_timeout_at.val ≤ s.clock.val := fun over => by have := now over; omega
      omega
    · have := (row_.1 putOff).1
      omega
  · have := (row_.1 fun putOff => putOff.1 stays).2 (.inl ⟨plans_syn_ack state atIss, owes⟩)
    omega

/-- While a user timeout runs the host has a wake: what is outstanding has a retransmission timer. The clock is
before the middle of its range, as in the progress clause of `MeetsRfc`. -/
theorem wake_set_by_user_timeout (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) (early : s.clock.val < U64.max / 2)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) {t : Nat}
    (over : userTimeoutExpiredAt inc.agreed (entries inc.log) t = true) : w.val ≠ U64.max := by
  intro unset
  refine absurd over (Bool.not_eq_true _ ▸ unexpired_in_readings rel reads named member live first took
    fun own reads₀ rows notBefore due i row inc₀ active four _ =>
      unexpired_of_acked rel.toRel rows active four (fun sent => ?_) t)
  have far := seq.FAR_val_max
  have armed : row.timers.retransmit.val < seq.FAR.val := by
    rcases due.unacked_retransmit_armed i row inc₀ active sent with set | progress | listens
    · have : row.timers.retransmit.val ≠ seq.FAR.val := fun same => set (UScalar.eq_of_val_eq same)
      scalar_tac
    · have := progress.near_max ((rows.1.slot_wf i row active.1).connected four).rto_max
      omega
    · exact absurd four (by rw [listens]; exact id)
  have wakes := notBefore.timers_wake_eq i row active.1
  have row_ := wake_row rows.1 rel.toRel.host_queue active.1 active.2.1 run
  by_cases putOff : RowPutOff s row
  · have := (row_.2 putOff).1
    rw [← putOff.2] at this
    omega
  · have := (row_.1 putOff).1
    omega

end TcpLayerLetGo
