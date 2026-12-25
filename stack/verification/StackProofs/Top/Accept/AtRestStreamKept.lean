import StackProofs.Top.Accept.AtRestStreamGives
import StackProofs.Top.Accept.RecordOf
import TcpLayer.Top.Calls.SentEntry

/-! # The octets that the program gave are the SENDs of TCP's record

`SendsKept g r`, for every connection that the ledger names: TCP's record has it, no two handles have it, and the SENDs on
its record have the octets of `gave`. `SendsKept.start` is the start; `SendsKept.step`: every call keeps it, when what it
put on record are the SENDs that TCP took and a new name for each OPEN (`CallRecorded`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

/-- What a call put on record: the SENDs that TCP took from the user, and for each OPEN a name that was not there. -/
structure CallRecorded (r more : Records) : Prop where
  sends : ∀ nm, TcpTop.sendsOf (recordOf more nm) = (sentIn nm (userCalls more.tcpEvents)).map tcpOcts
  opened : ∀ call nm, .opened call nm ∈ userCalls more.tcpEvents →
    recordOf r (tcpNameId nm) = [] ∧ recordOf more (tcpNameId nm) ≠ []

/-- Each connection of the ledger is on record under its name alone, with the octets that the program gave it. -/
structure SendsKept (g : Program) (r : Records) : Prop where
  named : ∀ h nm, g.nm h = some nm → recordOf r (tcpNameId nm) ≠ []
  once : ∀ h k nm, g.nm h = some nm → g.nm k = some nm → h = k
  gave : ∀ h nm, g.nm h = some nm → (TcpTop.sendsOf (recordOf r (tcpNameId nm))).flatten = tcpOcts (g.gave h)

theorem SendsKept.start (s : Settings) : SendsKept { limit := s.receiveLimit, now := s.started } {} :=
  ⟨nofun, nofun, nofun⟩

theorem tcpOcts_append (a b : List U8) : tcpOcts (a ++ b) = tcpOcts a ++ tcpOcts b := List.map_append

/-- The SENDs of one connection, as its octets; another connection has none of them. -/
theorem SendsOf.sentIn {calls : List UserCall} {nm : TcpName} {octets : List U8} (sends : SendsOf calls nm octets)
    (n : Nat) : ((sentIn n calls).map tcpOcts).flatten = if tcpNameId nm = n then tcpOcts octets else [] := by
  obtain ⟨parts, rfl, rfl⟩ := sends
  rw [StackAccept.sentIn, List.filterMap_map]
  change ((parts.filterMap fun octets => if tcpNameId nm = n then some octets else none).map tcpOcts).flatten = _
  split
  · rw [List.filterMap_some, tcpOcts, List.map_flatten]
    rfl
  · simp

/-- **Every call keeps it.** -/
theorem SendsKept.step {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (kept : SendsKept g r) (tells : Tells o s (r.and more) more g told step) (recorded : CallRecorded r more)
    (tcpNow : Nat) : SendsKept (told.after o s step (r.and more) more tcpNow) (r.and more) := by
  have went (nm : Nat) : (TcpTop.sendsOf (recordOf (r.and more) nm)).flatten =
      (TcpTop.sendsOf (recordOf r nm)).flatten ++ ((sentIn nm (userCalls more.tcpEvents)).map tcpOcts).flatten := by
    rw [recordOf_and, TcpTop.sendsOf_append, List.flatten_append, recorded.sends]
  have stays {nm : Nat} (is : recordOf r nm ≠ []) : recordOf (r.and more) nm ≠ [] := by simp [recordOf_and, is]
  suffices SendsKept told (r.and more) from ⟨this.named, this.once, this.gave⟩
  cases tells.gives with
  | neither silent same =>
    refine ⟨fun h nm has => stays (kept.named h nm (same h nm has).1),
      fun h k nm has has' => kept.once h k nm (same h nm has).1 (same k nm has').1, fun h nm has => ?_⟩
    rw [went, silent, (same h nm has).2, kept.gave h nm (same h nm has).1]
    exact List.append_nil _
  | opened h nm named silent now gave same =>
    obtain ⟨call, opened⟩ := named
    obtain ⟨fresh, there⟩ := recorded.opened call nm opened
    have alone (k : sockets.TcpHandle) (has : told.nm k = some nm) : k = h := by
      by_contra other
      exact kept.named k nm (same k other nm has).1 fresh
    refine ⟨fun k n has => ?_, fun j k n has has' => ?_, fun k n has => ?_⟩
    · by_cases is : k = h
      · obtain rfl : nm = n := Option.some.inj (now.symm.trans (is ▸ has))
        simp [recordOf_and, there]
      · exact stays (kept.named k n (same k is n has).1)
    · by_cases is : n = nm
      · exact (alone j (is ▸ has)).trans (alone k (is ▸ has')).symm
      · have other {i} (has : told.nm i = some n) : i ≠ h := fun at_ => is (Option.some.inj ((at_ ▸ has).symm.trans now))
        exact kept.once j k n (same j (other has) n has).1 (same k (other has') n has').1
    · rw [went, silent]
      by_cases is : k = h
      · obtain rfl : nm = n := Option.some.inj (now.symm.trans (is ▸ has))
        rw [fresh, is, gave]
        rfl
      · rw [(same k is n has).2, kept.gave k n (same k is n has).1]
        exact List.append_nil _
  | sent h nm octets now sends names gave =>
    refine ⟨fun k n has => stays (kept.named k n (names ▸ has)),
      fun j k n has has' => kept.once j k n (names ▸ has) (names ▸ has'), fun k n has => ?_⟩
    rw [names] at has
    rw [went, kept.gave k n has, sends.sentIn, gave]
    by_cases is : k = h
    · obtain rfl : nm = n := Option.some.inj (now.symm.trans (is ▸ has))
      simp [is, put, tcpOcts_append]
    · have other : tcpNameId nm ≠ tcpNameId n := fun same =>
        is (kept.once k h n has (tcpNameId_inj same ▸ now))
      simp [is, put, other]

end StackAccept
