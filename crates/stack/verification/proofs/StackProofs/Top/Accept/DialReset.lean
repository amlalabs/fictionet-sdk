import StackProofs.Top.Accept.DialInPoll
import StackProofs.Top.Accept.PolledRecords
import TcpLayer.Top.Calls.ResetCloses

/-! # The reset that comes first since a dial, in a poll

`StandsWith.reset_polled`: after a poll whose first frame resets a dial that no frame came for before, TCP's record has
the end of the dial's connection. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {s : Settings} {n : Nat}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g : Program} {r : Records}
  {step : Step}

/-- **After a poll whose first frame resets a dial**, for which none came before, the connection of the dial is over. -/
theorem StandsWith.reset_polled (stands : StandsWith codeOffsets s n before m g r)
    (finished : FinishesPoll (shownBy call)) (valid : call.Valid p m next seen)
    (reached : PublicReached p after next) (ran : RunStepOf call step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    {d : Dial} (dialled : d ∈ g.dials) (came : ResetCame s g step d) :
    ConnectionNow codeOffsets s (r.and (recordsSeen seen items)) d.nm fun _ log => OverAs .reset log := by
  obtain ⟨ip, takes, none_, _, _, _, _, _, went, brought, fits, resets⟩ := came
  have on := stands.dial_on dialled went (k := 0) (by simp [none_])
  obtain ⟨frames, _, _, is, run⟩ := frames_read stands.reached ran finished (by rw [brought]; nofun)
  obtain ⟨frame, _, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp (is.symm.trans brought)
  cases run with | frame here synced delivered rest =>
  obtain ⟨_, x, found, brought, bytes⟩ :=
    stands.brought finished ran dialled went takes (stands.hands_bare ip fits resets.1.2.2.1 here) List.prefix_rfl resets.1
      resets.2.1 here synced delivered
  obtain ⟨rst, ack, noSyn, acks⟩ := reset_header resets
  rw [← bytes] at rst ack noSyn acks
  have closed := TcpTop.reset_closes found.rel (found.dial_on (here.dial_on stands.reached on)) brought rst ack noSyn acks
  obtain ⟨_, moved⟩ := rest.moved
  refine connectionNow_of_log ((TcpTop.unheld_connectionLog (tcpRel_of_reached reached (stands.records.step valid read)
    (stands.holds.follows valid.follows reached)) (named_after rfl (stands.records.tcpLog ▸ on.named))
    ((stands.name_since finished.setsTcpClock (stands.dials.each d dialled).nm moved).closed closed)).mono fun _ _ => Or.inl)

end StackAccept
