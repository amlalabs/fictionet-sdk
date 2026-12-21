import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Base

/-!
# The seated row's timer, idle and send-bound premises

`SeatedTimers c` collects the premises of `synRecv_go_procRowOk` on the old
row's timers, idle deadlines, clocks and SND.MAX, word for word with `c` for
the old row; `seated_timers` proves them for the row a cookie confirmation
seats (RFC 4987 §3.6). The accept leaves every timer stopped
(`AcceptedSynTimers`), the idle deadlines FAR and the RTT configuration the
default; the seat changes none of them, and SND.MAX = ISS + 1 with nothing
queued.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}

/-- The timer, idle, clock and SND.MAX premises of `synRecv_go_procRowOk`
for the old row `c` (the persist wake for every host clock). -/
structure SeatedTimers (c : conn.Conn Bf Rn) : Prop where
  old_smb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
    (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0)
  old_cfg : 1000 ≤ c.rtt_config.minimum.val ∧
    c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  old_persist_floor : c.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ c.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c.timers.persist.val
  old_persist_wake : ∀ clk : U64, PersistWake clk c
  old_tw_only : c.timers.time_wait = seq.FAR ∧ c.incarnation.tw_at_far = false
  old_idle : c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val ∧
    (c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No) ∧
    (c.idle = conn.Idle.Off →
      c.keep_alive_at = seq.FAR ∧ c.user_timeout_at = seq.FAR ∧
      c.keep_alive_owed = conn.KeepAlive.No)
  old_wake : c.timers.wake.val =
    min c.timers.retransmit.val
      (min c.timers.ack.val (min c.timers.time_wait.val
        (min c.timers.persist.val c.timers.idle.val)))
  old_kam : c.keep_alive_ms = seq.FAR ∨
    (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4)
  old_utm : c.user_timeout_ms = seq.FAR ∨
    (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4)
  old_iff : c.idle = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR)
  old_kaf : c.keep_alive_from.val ≤ c.now.val
  old_us : c.retrans.una_since.val ≤ c.now.val
  old_os : c.outstanding_since.val ≤ c.now.val
  old_lh : c.last_heard.val ≤ c.now.val
  old_ps : c.retrans.probe_since = seq.FAR ∨ c.retrans.probe_since.val ≤ c.now.val
  hsynmax : c.send.max.val ≤ c.send.iss.val + 1

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {host : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64}

/-- The seated row meets the timer, idle, clock and SND.MAX premises. -/
theorem seated_timers
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    SeatedTimers (TcpEffect.cookieSynAckSent seatedRow sent eff) := by
  obtain ⟨start, _, hsent, heq⟩ := run.closed
  rw [heq]
  have acc := run.acceptedFacts
  obtain ⟨_, t2, t3, _, t5, t6, t7, t8, t9, _, _, _, t13, t14, t15⟩ := acc.facts.timers
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a21, a22, a23, a24, _, _,
      _, _, a29⟩ := acc.facts.liveBounds
  exact
    { old_smb := by
        rw [seatRow_send_max, seatRow_textStart, seatRow_send_buffer, seatRow_send_fin, acc.fin]
        dsimp only
        omega
      old_cfg := ⟨t13, t14⟩
      old_persist_floor := fun h => absurd t2 h
      old_persist_wake := fun _ h => absurd t2 h
      old_tw_only := ⟨t3, t9⟩
      old_idle := by
        refine ⟨?_, fun _ => t8, fun _ => ⟨t6, t7, t8⟩⟩
        show accepted.timers.idle.val = min accepted.keep_alive_at.val accepted.user_timeout_at.val
        rw [t5, t6, t7, Nat.min_self]
      old_wake := TcpEffect.wakeOf_val _
      old_kam := acc.facts.keepAliveBound
      old_utm := acc.facts.userTimeoutBound
      old_iff := acc.facts.idlePolicy
      old_kaf := a21
      old_us := a22
      old_os := a23
      old_lh := a24
      old_ps := a29
      hsynmax := by
        show sent.val ≤ start.val + 1
        omega }

#print axioms seated_timers

end TcpLayerCookieSeatedPremises
