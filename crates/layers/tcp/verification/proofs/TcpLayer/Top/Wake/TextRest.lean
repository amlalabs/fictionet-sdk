import TcpLayer.Top.Wake.Rests
import TcpLayer.Top.Wake.TextWaited

/-! # Text that waits on a host at rest

A host at rest owes no text, so the persist timer runs for the text that waits, a row put off too. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm t : Nat}

/-- Text that waits now, on a host at rest, has waited since the host's time at the latest. -/
theorem TextSince.of_rest (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (rests : RestsAt mem s t)
    (waited : WaitedOn config key cookieKey deviceMtu l [] nm) : TextSince mem s nm s.clock.val := by
  obtain ⟨cs, reads, named, c, _, _, -, now_, live, ⟨option, first, took⟩, stood⟩ := waited
  rw [List.append_nil] at reads named now_
  refine (text_since_or_owed rel reads named now_ live first took stood.now).resolve_right
    fun ⟨i, row, slot, _, open_, _, _, owes, _⟩ => ?_
  rcases (rests.rows i row slot).1 with idle | ⟨closed, -⟩
  · exact nomatch owes.symm.trans idle
  · exact open_ closed

end TcpTop
