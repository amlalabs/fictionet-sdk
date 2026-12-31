import TcpLayer.Top.Join.StrictForm

/-! # A step with no call of the program in it keeps the names -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {settled : Nat → Nat → Prop}

/-- A step with no call of the program in it, from who holds its rows after it. -/
theorem WithNames.of_quiet {Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop}
    (toRel : ∀ {s l h}, Rel s l h → TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (lasting : Lasting settled) {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h xs : List LayerEv} (before : WithNames mem settled Rel s l h) (after : Rel s' (l ++ es) (h ++ xs))
    (none_ : ∀ a ∈ tookAbove tcpReading h xs, a = .call 0 .abort) (rows : HoldersKept mem s s')
    (free : TcpLayerTopRowsInvPlus.PairsFree mem s') {t : Nat}
    (timed : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t es) :
    WithNames mem settled Rel s' (l ++ es) (h ++ xs) :=
  ⟨after, before.2.1.of_quiet lasting (toRel before.1).kept (toRel after).kept (toRel after).only_logged
    none_ rows (before.2.1.opened.of_quiet (toRel before.1).kept (toRel after) none_ timed), free⟩

end TcpLayerTopJoin
