import StackProofs.Top.Accept.PutOffLeftBehind
import StackProofs.Top.Accept.TcpLocalNonZero
import StackProofs.Top.Accept.WakeSpacedTcp4

/-! # The SYN of a dial left behind had no link address to go to

After the poll the stack is at rest, so the SYN that could go was put off (`syn_put_off`), and so it was where the poll had
nothing more to send (`QuietAt.put_off_lacks`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {begun mid after : p.State} {m mb mm next : PublicModel p}
  {seen received quiet rest : List (PublicObservation p)} {g : Program} {before more : Records} {clock : Int}

/-- **A SYN that Link's lookups left behind had no link address to go to** where the poll had nothing more to send. -/
theorem syn_left_behind (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (hops : HopsKept mid.ifaceState.stack.ip after.ifaceState.stack.ip)
    (stood : Stood codeOffsets s n after next g (before.and more)) (settled : AtRest after (msOf clock))
    (time : after.ifaceState.stack.last_now.val = msOf clock) {addressing : iface.Addressing} {a : _root_.Link.Nd.Ip6}
    {d : Dial} (left : LeftBehind codeOffsets s before g more addressing (msOf clock) a (.syn d)) :
    HopLacks mid.ifaceState.stack a := by
  cases left.still with
  | syn _ dialled source goes none_ =>
    obtain ⟨put, _, current, path⟩ := syn_put_off stood settled dialled none_
    have unique hop goes := left.noOther hop (.syn d dialled source goes none_)
    rw [← time, ← path] at goes unique
    exact at_.put_off_lacks hops stood current put
      (path ▸ source.resolve_right fun zero => dial_source stood dialled zero.1) goes unique

end StackAccept
