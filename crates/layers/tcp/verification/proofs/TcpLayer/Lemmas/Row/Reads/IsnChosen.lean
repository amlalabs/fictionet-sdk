import FictionetLayerTcp
import RfcFormTcpReading
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Effect.Tcp.SeatSynIss

/-! # When a connection's initial sequence number was chosen

RFC 9293 section 3.4.1 chooses the number when the connection is created. Until our first SYN goes, the row's log
still holds the entry that created the connection, and a number already chosen is one of a microsecond between that
entry and the row's clock. The row keeps that microsecond in 64 bits, so it is known up to a multiple of 2^64. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowReads

variable {Bf Rn : Type}

/-- A microsecond from the millisecond `created` to the row's clock that the row keeps in `isn_chosen_at`. -/
def ChosenSince (row : conn.Conn Bf Rn) (created : Nat) : Prop :=
  ∃ chosen, created ≤ chosen / 1000 ∧ chosen / 1000 ≤ row.now.val ∧ chosen % 2 ^ 64 = row.incarnation.isn_chosen_at.val

/-- The log `inc` holds the entry that created the connection of `row`, not after the row's clock, and the number was
chosen since. -/
def IsnChosen (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss → row.reopen.from_tw = false →
    ∃ e ∈ entries inc.log, e.creates = true ∧ e.time ≤ row.now.val ∧ (row.isn = .Seated → ChosenSince row e.time)

/-- A SYN without an ACK that we process creates the connection. -/
theorem created_of_syn {rx : Rx} {more : RecvMore} (process : rx.d.action = .process) (syn : rx.seg.header.flags.syn = true)
    (ack : rx.seg.header.flags.ack = false) : (Entry.received rx more : Entry Msg).creates = true := by
  simp [Entry.creates, Segment.isInitialSyn, process, syn, ack]

/-- A step that keeps the log's creating entries and the choice. -/
theorem IsnChosen.of_step {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} (old : IsnChosen row inc)
    (waits : (row'.state = .SynSent ∨ row'.state = .SynReceived) → row'.send.max = row'.send.iss →
      row'.reopen.from_tw = false →
      (row.state = .SynSent ∨ row.state = .SynReceived) ∧ row.send.max = row.send.iss ∧ row.reopen.from_tw = false)
    (isn : row'.isn = row.isn) (chosen : row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at)
    (clock : row.now.val ≤ row'.now.val)
    (kept : ∀ e ∈ entries inc.log, e.creates = true → e ∈ entries inc'.log) : IsnChosen row' inc' := by
  intro opening unsent fresh
  obtain ⟨opening, unsent, fresh⟩ := waits opening unsent fresh
  obtain ⟨e, there, creates, le, since⟩ := old opening unsent fresh
  refine ⟨e, kept e there creates, creates, le.trans clock, fun seated => ?_⟩
  obtain ⟨m, after, before, same⟩ := since (isn ▸ seated)
  exact ⟨m, after, before.trans clock, chosen ▸ same⟩

/-- Appending entries keeps the creating entries. -/
theorem created_of_append {inc inc' : Inc Msg} (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ es) :
    ∀ e ∈ entries inc.log, e.creates = true → e ∈ entries inc'.log :=
  fun _ there _ => hlog ▸ List.mem_append_left es there

/-- A step that keeps the row's side. -/
theorem IsnChosen.of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} (old : IsnChosen row inc)
    (state : row'.state = row.state) (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (fresh : row'.reopen.from_tw = row.reopen.from_tw) (isn : row'.isn = row.isn)
    (chosen : row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at) (clock : row.now.val ≤ row'.now.val)
    (kept : ∀ e ∈ entries inc.log, e.creates = true → e ∈ entries inc'.log) : IsnChosen row' inc' :=
  old.of_step (fun o m f => ⟨state ▸ o, max ▸ iss ▸ m, fresh ▸ f⟩) isn chosen clock kept

/-- Once our SYN has gone nothing is asked. -/
theorem IsnChosen.of_sent {row : conn.Conn Bf Rn} {inc : Inc Msg} (sent : row.send.max ≠ row.send.iss) : IsnChosen row inc :=
  fun _ unsent => (sent unsent).elim

/-- A number that is still to be chosen asks only for the creating entry. -/
theorem IsnChosen.of_due {row : conn.Conn Bf Rn} {inc : Inc Msg} {e : Entry Msg} (due : row.isn = .Due)
    (there : e ∈ entries inc.log) (creates : e.creates = true) (le : e.time ≤ row.now.val) : IsnChosen row inc :=
  fun _ _ _ => ⟨e, there, creates, le, fun seated => nomatch due.symm.trans seated⟩

/-- Choosing the number at the call's clock `now`, which the row's clock has come to. -/
theorem IsnChosen.of_seat {row seated : conn.Conn Bf Rn} {inc : Inc Msg} {now micros : U64} (old : IsnChosen row inc)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived) (unsent : row.send.max = row.send.iss)
    (fresh : seated.reopen.from_tw = row.reopen.from_tw) (before : row.now.val ≤ now.val) (clock : seated.now = now)
    (chosen : seated.incarnation.isn_chosen_at = TcpEffect.isnTime now micros) : IsnChosen seated inc := by
  intro _ _ notTw
  obtain ⟨e, there, creates, le, _⟩ := old opening unsent (fresh ▸ notTw)
  obtain ⟨m, ms, kept⟩ := TcpEffect.isnTime_shows now micros
  exact ⟨e, there, creates, by rw [clock]; exact le.trans before, fun _ =>
    ⟨m, by omega, by rw [clock, ms], by rw [chosen, kept]⟩⟩

end TcpLayerTopRowReads
