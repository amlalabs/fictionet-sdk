import TcpLayer.Top.Calls.HeardInCall
import TcpLayer.Top.Calls.QuietCall
import TcpLayer.Top.Calls.SynGoesDown

/-! # A call that hands nothing down, for the log with the settlements -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow}
  {l es : List TcpSettleEv} {h xs : List LayerEvSettle}

theorem TimedAt.of_project {t : Nat} (at_ : (tcpForm config key cookieKey deviceMtu).At t es) : TimedAt t (project es) :=
  fun e member => (TcpLayerReceiveGives.mem_project member).symm.imp_right fun base => at_ (.base e) base

/-- What a call that hands nothing down adds to a record. -/
theorem quietCall_of_rel (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (one : (belows xs).length ≤ 1)
    (quiet : NoneDown xs) {t : Nat} (at_ : (tcpForm config key cookieKey deviceMtu).At t es) (nm : Nat) :
    QuietCall t (subLog nm (toHostLog (project es))) := by
  obtain ⟨-, _, base, -⟩ := id rel'
  rw [project_append] at base
  exact quietCall_of_inv base (List.flatMap_eq_nil_iff.mp (no_down_of_quiet_call rel.1 rel'.1 quiet))
    ((heard_in_call rel.1.below rel'.1 nm).trans (List.countP_le_length.trans one)) (.of_project at_)

end TcpTop
