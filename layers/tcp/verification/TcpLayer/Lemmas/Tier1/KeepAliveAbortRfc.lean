import FictionetLayerTcp
import TcpProtoSpec.Endpoint
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard

/-! # Keep-alive probe limit abort and user-timeout precedence

Tier 1 contract lemmas for `alive.Conn.keep_alive_due`:
1. `keep_alive_user_timeout_precedence_rfc`: a finite user timeout
   (`user_timeout_ms < FAR`, `userTimeoutNow q = some _`) prevents the
   keep-alive probe limit from aborting the connection, even past
   `keep_alive_probes` unanswered probes.
2. `keep_alive_probe_abort_rst_rfc`: with no user timeout (`user_timeout_ms = FAR`,
   `userTimeoutNow q = none`) on an eligible synchronized post-SYN row with
   nothing outstanding, `keep_alive_due` aborts iff `keep_alive_probes ≤
   probes_unanswered`, queueing `<SEQ=SND.NXT><CTL=RST>`, clearing buffers,
   setting the `Aborted` report, and moving the row to `Closed`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTier1

theorem keep_alive_user_timeout_precedence_rfc {B E Msg : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row out : conn.Conn B E) (now : U64) (closed : Bool)
    (q : List (TcpProtoSpec.Entry Msg))
    (utFinite : row.settings.user_timeout_ms.val < seq.FAR.val)
    (hutNow : TcpProtoSpec.userTimeoutNow q = some row.settings.user_timeout_ms.val)
    (eligible : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨
      row.incarnation.state = .FinWait2)
    (flightEmpty : row.incarnation.send.max = row.incarnation.send.una)
    (_probesReached : row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val)
    (h : alive.Conn.keep_alive_due iR iM eR eM row now = ok (closed, out)) :
    closed = false ∧ out.incarnation.state = row.incarnation.state ∧
      out.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧
      TcpProtoSpec.userTimeoutNow q ≠ none := by
  cases (TcpEffect.keep_alive_due_effect iR iM eR eM row now (closed, out)).mp h with
  | abort _ _ hab =>
    exact absurd hab.1 (fun heq => by rw [heq] at utFinite; exact Nat.lt_irrefl _ utFinite)
  | owed => exact ⟨rfl, rfl, rfl, by rw [hutNow]; intro h0; cases h0⟩
  | owedAck => exact ⟨rfl, rfl, rfl, by rw [hutNow]; intro h0; cases h0⟩
  | restart hnot => exact absurd ⟨eligible, flightEmpty⟩ hnot

theorem keep_alive_probe_abort_rst_rfc {B E Msg : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row out : conn.Conn B E) (now : U64) (closed : Bool)
    (a : TcpProtoSpec.Agreed) (q : List (TcpProtoSpec.Entry Msg))
    (noUt : row.settings.user_timeout_ms = seq.FAR)
    (hutNone : TcpProtoSpec.userTimeoutNow q = none)
    (eligible : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨
      row.incarnation.state = .FinWait2)
    (flightEmpty : row.incarnation.send.max = row.incarnation.send.una)
    (postSyn : row.incarnation.send.iss.val < row.incarnation.send.max.val)
    (sndNxt : UInt32.ofNat (row.incarnation.send.max.val % 4294967296) =
      (TcpProtoSpec.sndState a (TcpProtoSpec.proj q)).nxt)
    (h : alive.Conn.keep_alive_due iR iM eR eM row now = ok (closed, out)) :
    (closed = true ↔ row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val) ∧
    (closed = true →
      TcpProtoSpec.userTimeoutNow q = none ∧
      out.incarnation.state = .Closed ∧
      out.reports.close = .Aborted ∧
      out.reports.pending = true ∧
      out.send_buffer.len = 0#usize ∧
      out.recv_buffer.len = 0#usize ∧
      out.early.len = 0#usize ∧
      out.sacked.len = 0#usize ∧
      ∃ ends rstSeq tos hop tsPresent tsVal tsEcr,
        out.reset = .Owed ends rstSeq tos hop tsPresent tsVal tsEcr ∧
        ends = row.incarnation.ends ∧
        seq.wire row.incarnation.send.max = ok rstSeq ∧
        UInt32.ofNat rstSeq.val = (TcpProtoSpec.sndState a (TcpProtoSpec.proj q)).nxt) ∧
    (closed = false →
      out.incarnation.state = row.incarnation.state ∧
      out.incarnation.keep_alive_owed = conn.KeepAlive.Owed) := by
  cases (TcpEffect.keep_alive_due_effect iR iM eR eM row now (closed, out)).mp h with
  | abort _ _ hab hqueue hdelete =>
    obtain ⟨rstSeq, tv, seqValue, _, queue⟩ :=
      TcpLayerTopCloseSpec.queue_active_reset_spec iR iM eR eM row
    rw [queue] at hqueue
    obtain rfl := ok_inj hqueue
    unfold alive.Conn.delete_timed_out at hdelete
    rw [TcpEffect.discard_and_close_eq, TcpLayerTopCloseSpec.close_row_spec] at hdelete
    obtain rfl := ok_inj hdelete
    rw [ite_eq_left postSyn] at seqValue
    obtain ⟨wire, wireRun, wireValue⟩ := TcpLayerArrive.wire_val row.incarnation.send.max
    have sameWire : wire = rstSeq := by
      apply UScalar.eq_of_val_eq
      rw [wireValue, seqValue]
    subst wire
    refine ⟨⟨fun _ => hab.2, fun _ => rfl⟩, fun _ => ?_, fun hfalse => Bool.noConfusion hfalse⟩
    refine ⟨hutNone, rfl, rfl, rfl, rfl, rfl, rfl, rfl, row.incarnation.ends, rstSeq, _, _, _, _, _,
      rfl, rfl, wireRun, ?_⟩
    rw [seqValue, sndNxt]
  | owed _ _ hna =>
    have hnot : ¬ row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val :=
      fun hle => hna ⟨noUt, hle⟩
    exact ⟨⟨fun htrue => False.elim (Bool.false_ne_true htrue), fun hle => absurd hle hnot⟩,
      fun htrue => False.elim (Bool.false_ne_true htrue), fun _ => ⟨rfl, rfl⟩⟩
  | owedAck _ _ hna =>
    have hnot : ¬ row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val :=
      fun hle => hna ⟨noUt, hle⟩
    exact ⟨⟨fun htrue => False.elim (Bool.false_ne_true htrue), fun hle => absurd hle hnot⟩,
      fun htrue => False.elim (Bool.false_ne_true htrue), fun _ => ⟨rfl, rfl⟩⟩
  | restart hnot => exact absurd ⟨eligible, flightEmpty⟩ hnot

#print axioms keep_alive_user_timeout_precedence_rfc
#print axioms keep_alive_probe_abort_rst_rfc

end TcpLayerTier1
