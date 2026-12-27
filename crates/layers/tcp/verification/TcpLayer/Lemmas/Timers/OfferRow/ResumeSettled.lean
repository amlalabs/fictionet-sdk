import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Effect.Output.SendableUnsent
import TcpLayer.Lemmas.Timers.Quiet.TextFitsFrame

/-! # Rows `resume_wait` does not change

`resume_wait` moves the persist timer to a time that depends on nothing it writes. Run again on the row it
leaves, it finds the timer at that time already (`resume_wait_settled`). It does not read the row's clock
(`resume_wait_at`), and it leaves a row whose SYN is not acknowledged and was not put off
(`resume_wait_unacked`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem waitedFrom_settled (self : conn.Conn B E) (since : U64) :
    TcpEffect.waitedFrom (TcpEffect.waitedFrom self since) since = TcpEffect.waitedFrom self since := by
  rcases TcpEffect.waitTimersFrom_cases self since with same | ⟨-, -, -, -, moved⟩
  · have stays : TcpEffect.waitedFrom self since = self := by unfold TcpEffect.waitedFrom; rw [same]
    rw [stays, stays]
  · have stays : TcpEffect.waitTimersFrom (TcpEffect.waitedFrom self since) since =
        TcpEffect.waitTimersFrom self since := by
      unfold TcpEffect.waitedFrom
      rw [moved]
      exact ite_eq_right fun again => lt_irrefl _ again.2.2.2
    unfold TcpEffect.waitedFrom at stays ⊢
    rw [stays]

private theorem sendable_unsent_kept {self : conn.Conn B E} {now unsent mss count : U64} {timers : conn.Timers}
    (run : TcpEffect.SendableUnsentRun self unsent mss count) :
    TcpEffect.SendableUnsentRun { self with now := now, incarnation.timers := timers } unsent mss count := by
  cases run with
  | fast guard cwnd out => exact .fast guard cwnd out
  | allowed fast win edge usable both twice allow fits left out =>
    exact .allowed fast win edge usable both twice allow fits left out
  | held fast win edge usable both twice deny => exact .held fast win edge usable both twice deny

theorem resume_wait_settled {self out : conn.Conn B E}
    (run : output.Conn.resume_wait iR iM eR eM self = ok out) :
    output.Conn.resume_wait iR iM eR eM out = ok out := by
  have effect := (TcpEffect.resume_wait_effect iR iM eR eM self out).mp run
  cases effect with
  | nothing | fits => exact run
  | closed window =>
    have again : TcpEffect.ResumeWaitRun iR iM eR eM (TcpEffect.waitedFrom self self.incarnation.retrans.una_since)
        (TcpEffect.waitedFrom (TcpEffect.waitedFrom self self.incarnation.retrans.una_since)
          self.incarnation.retrans.una_since) := .closed window
    exact (TcpEffect.resume_wait_effect ..).mpr (by rwa [waitedFrom_settled] at again)
  | @held mss window put_off mss_ok count_ok =>
    have again : TcpEffect.ResumeWaitRun iR iM eR eM (TcpEffect.waitedFrom self self.incarnation.retrans.retry_since)
        (TcpEffect.waitedFrom (TcpEffect.waitedFrom self self.incarnation.retrans.retry_since)
          self.incarnation.retrans.retry_since) := .held window put_off
      (TcpLayerTopTimersQuiet.data_mss_frame iR iM eR eM self _ mss rfl rfl rfl mss_ok)
      ((TcpEffect.sendable_unsent_effect ..).mpr
        (sendable_unsent_kept ((TcpEffect.sendable_unsent_effect ..).mp count_ok)))
    exact (TcpEffect.resume_wait_effect ..).mpr (by rwa [waitedFrom_settled] at again)

theorem resume_wait_at {self out : conn.Conn B E} (now : U64)
    (run : output.Conn.resume_wait iR iM eR eM self = ok out) :
    output.Conn.resume_wait iR iM eR eM { self with now := now } = ok { out with now := now } := by
  have mss_at {mss : U64} : output.Conn.data_mss iR iM eR eM self = ok mss →
      output.Conn.data_mss iR iM eR eM { self with now := now } = ok mss :=
    TcpLayerTopTimersQuiet.data_mss_frame iR iM eR eM self _ mss rfl rfl rfl
  have count_at {mss count : U64}
      (count_ok : output.Conn.sendable_unsent iR iM eR eM self (TcpEffect.unsentOf self) mss = ok count) :
      output.Conn.sendable_unsent iR iM eR eM { self with now := now } (TcpEffect.unsentOf self) mss = ok count :=
    (TcpEffect.sendable_unsent_effect ..).mpr
      (sendable_unsent_kept ((TcpEffect.sendable_unsent_effect ..).mp count_ok))
  refine (TcpEffect.resume_wait_effect ..).mpr ?_
  cases (TcpEffect.resume_wait_effect ..).mp run with
  | closed window => exact .closed window
  | nothing window none_ => exact .nothing window none_
  | fits window put_off mss_ok count_ok some_ => exact .fits window put_off (mss_at mss_ok) (count_at count_ok) some_
  | held window put_off mss_ok count_ok => exact .held window put_off (mss_at mss_ok) (count_at count_ok)

theorem resume_wait_unacked {self : conn.Conn B E} (unacked : self.incarnation.send.una = self.incarnation.send.iss)
    (none_ : self.incarnation.retrans.first_handoff = .None) :
    output.Conn.resume_wait iR iM eR eM self = ok self := by
  refine (TcpEffect.resume_wait_effect ..).mpr ?_
  by_cases window : self.incarnation.send.window = 0#u64
  · have run := TcpEffect.ResumeWaitRun.closed (iR := iR) (iM := iM) (eR := eR) (eM := eM) window
    rcases TcpEffect.waitTimersFrom_cases self self.incarnation.retrans.una_since with same | ⟨-, past, -⟩
    · unfold TcpEffect.waitedFrom at run
      rwa [same] at run
    · rw [unacked] at past
      exact absurd past (lt_irrefl _)
  · exact .nothing window (by unfold TcpEffect.textPutOff; rw [none_])

end TcpLayerTopTimersOfferRow
