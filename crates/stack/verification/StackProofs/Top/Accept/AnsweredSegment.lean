import StackProofs.Top.Accept.PutOffLeftBehind
import StackProofs.Top.Accept.TcpLocalNonZero
import StackProofs.Top.Accept.WakeSpacedTcp4

/-! # A segment of a connection left behind had no link address to go to

After the poll the stack is at rest, so the connection that could send was put off (`segment_put_off`), and so it was where
the poll had nothing more to send (`QuietAt.put_off_lacks`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {begun mid after : p.State} {m mb mm next : PublicModel p}
  {seen received quiet rest : List (PublicObservation p)} {g : Program} {before more : Records} {clock : Int}

/-- **A segment that Link's lookups left behind had no link address to go to** where the poll had nothing more to send. -/
theorem segment_left_behind (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (hops : HopsKept mid.ifaceState.stack.ip after.ifaceState.stack.ip)
    (stood : Stood codeOffsets s n after next g (before.and more)) (settled : AtRest after (msOf clock))
    (time : after.ifaceState.stack.last_now.val = msOf clock) {addressing : iface.Addressing} {a : _root_.Link.Nd.Ip6}
    {nm : fictionet_interface_streams.tcp.TcpName}
    (left : LeftBehind codeOffsets s before g more addressing (msOf clock) a (.connection nm)) :
    HopLacks mid.ifaceState.stack a := by
  cases left.still with
  | segment _ may =>
    obtain ⟨cs, c, log, named, reads, now_, took, mayGo, noTick, noHold, source, goes⟩ := may
    have put := segment_put_off stood settled ⟨cs, c, log, named, reads, now_, took, mayGo, noTick, noHold⟩
    have current : ConnectionNow codeOffsets s (before.and more) nm fun c' _ => c' = c :=
      ⟨cs, c, log, named, reads, now_, took, rfl⟩
    have held : ¬ NotHeld s (before.and more) (connectionPath (before.and more) nm c).source :=
      source.resolve_right fun zero =>
        connection_source stood ⟨cs, c, log, named, reads, now_, took, rfl, mayGo⟩ zero.1
    have unique hop goes' := left.noOther hop
      (.segment nm ⟨cs, c, log, named, reads, now_, took, mayGo, noTick, noHold, source, goes'⟩)
    rw [← time] at goes unique
    exact at_.put_off_lacks hops stood current put held goes unique

end StackAccept
