import StackProofs.Top.Accept.DialNow
import TcpLayer.Top.Calls.HeardFirst
import TcpLayer.Top.Calls.TimedOut

/-! # When a dial that heard nothing is over

Then TCP logged its end, and only then (`StandsWith.over_iff_closes`), and that end is a timeout
(`StandsWith.closed_by_timeout`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial}

theorem StandsWith.over_iff_closes (stands : StandsWith codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    (unheard : ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Heard x.ev) :
    Over codeOffsets s r d.nm ↔ ∃ x ∈ recordOf r (tcpNameId d.nm), TcpTop.Closes x.ev := by
  unfold recordOf at unheard ⊢
  rw [stands.records.tcpLog] at unheard ⊢
  constructor
  · rintro ⟨_, _, _, named, reads, now, -, over⟩
    obtain ⟨named, reads, now⟩ := reads_at_model stands.holds stands.records named reads now
    obtain ⟨member, rfl⟩ := TcpTop.open_now reads named now
    exact TcpTop.closes_of_over reads named unheard member over
  · rintro ⟨x, there, closes⟩
    obtain ⟨cs, c, log, named, reads, now, took, over | ⟨-, begun⟩⟩ := stands.dial_now dialled
    · exact ⟨cs, c, log, named, reads, now, took, over⟩
    refine ⟨cs, c, log, named, reads, now, took, ?_⟩
    obtain ⟨named, reads, now⟩ := reads_at_model stands.holds stands.records named reads now
    obtain ⟨-, rfl⟩ := TcpTop.open_now reads named now
    obtain ⟨_, _, _, _, opened⟩ := stands.syns.opened dialled
    rw [stands.records.tcpLog] at opened
    obtain ⟨t, cause, is⟩ := closes.closed
    rw [TcpTop.dial_log stands.reached.tcp.1 opened
      ((List.countP_eq_zero.mpr fun x there => by simpa using unheard x there).le.trans zero_le_one) reads now begun]
    exact TcpTop.ended_of_closed (is ▸ List.mem_map_of_mem there)

theorem StandsWith.closed_by_timeout (stands : StandsWith codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    (unheard : ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Heard x.ev)
    {x : Tagged fictionet_interface_datagrams.IcmpMessage} (there : x ∈ recordOf r (tcpNameId d.nm)) {t : Nat}
    {cause : CloseCause} (is : x.ev = .entry (.wire (.closed t cause))) : cause = .timeout := by
  obtain ⟨_, _, _, named, reads, -⟩ := stands.dial_now dialled
  exact TcpTop.closed_by_timeout (tcpHost_code s ▸ reads) named unheard (stands.notLeft d dialled)
    (stands.records.tcpLog ▸ stands.reached.tcp.1.heard_first _) there is

#print axioms StandsWith.over_iff_closes
#print axioms StandsWith.closed_by_timeout

end StackAccept
