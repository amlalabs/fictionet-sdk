import TcpLayer.Top.Wake.RowWakes
import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Top.Calls.AnswerTimer
import TcpLayer.Top.Wake.InTime

/-! # While the first text after an answered SYN waits, TCP's wake comes no later than the timeout of the last segment with it

"When the segment is put on the retransmission queue, a timer is started" (RFC 9293 3.4). The wake is no later than the
timeout after the last segment that took the octet after our SYN, and no timeout came since; or an expiry waits for its
segment and the wake is at once; or the layer below put the connection off (`PutOff`); or R2 stopped the octet
(`StoppedByR2`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64}

theorem wake_by_text (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {iss : UInt32} {window : Nat}
    (answers : Answers c.agreed (proj (entries log)) iss window) (some_ : sentNew c.agreed (entries log) ≠ 0)
    {t : Nat} (later : s.clock.val ≤ t) :
    (∃ before x more after, entries log = before ++ .sent x more :: after ∧
        (x.seg.header.seq = iss + 1 ∧ x.seg.header.flags.ack = true ∧ x.seg.header.flags.rst = false ∧ x.seg.data ≠ [] ∧
          x.seg.data <+: sendStream (entries log)) ∧ (∀ at_, .timerExpired at_ ∉ after) ∧
        (w.val : Rat) ≤ x.t + TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto c.agreed (entries log)) ∨
      w.val = 0 ∨ PutOff mem s nm ∨
        ∃ y, earliestRtoPosition c.agreed (entries log) = some y ∧ StoppedByR2 c.agreed (entries log) y t := by
  obtain ⟨member, rfl⟩ := open_now reads named now_
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  have waits : earliestRtoPosition c.agreed (entries c.log) = some (iss + 1) := by
    rw [earliestRtoPosition, answers.text_waits trace.1 trace.events_ok some_]; rfl
  by_cases answered : RetransmittedOnExpiry c.agreed (entries c.log)
  · have bare : ∀ y ∈ ourSyns c.proto, y.data = [] := by
      obtain ⟨-, _, inv, -⟩ := rel
      obtain ⟨own, reads₀, plus, -⟩ := inv.witness
      have past : phase c.agreed (proj (entries c.log)) ≠ .start := by
        rw [phase_synchronized_of_established answers.reads.2.2.1]; exact nofun
      obtain ⟨_, _, _, active, -, -, -, same, -⟩ := TcpLayerLate.row_same_events inv.toRel reads₀ plus.rows reads named
        member live (TcpLayerNothingLeft.holds_tcb live (.inl past)) first took
      exact (congrArg (∀ y ∈ ourSyns ·, y.data = []) same).mp active.2.2.2.our_syns_ws.2.2.2
    obtain ⟨before, x, more, after, split, text, quiet, starts⟩ := answers.last_text_starts trace.1 trace.2.1
      trace.events_ok trace.send_data trace.2.2.2.2.2.2.2.2.1 answered live bare some_
    refine (wake_by_resend rel (row_wakes rel run) reads named now_ live waits first took).imp
      (fun ⟨k, e, at_, is_, on, by_⟩ => ?_) (.inr ∘ .inl)
    obtain ⟨time, timeout⟩ := starts k e at_ is_ on
    exact ⟨before, x, more, after, split, text, quiet, by_.trans (add_le_add (by exact_mod_cast time) timeout)⟩
  · exact .inr ((wake_by_expired rel (row_wakes rel run) reads named now_ live answered waits first took later).imp_right
      (.imp_right fun stopped => ⟨_, waits, stopped⟩))

end TcpTop
