import StackProofs.Top.Glue.PollTcpFreshMemory
import StackProofs.Top.Glue.PollTcpHostRanRelated
import TcpLayer.Top.Calls.MemoryAsked
import TcpLayer.Top.Calls.OpenWithoutMemory

/-! # A row without memory had none before the calls either, where they bring none -/

open Aeneas Aeneas.Std Result
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerTopJoin (LayerEvSettle TcpSettleAnswer TcpSettleCall TcpSettleEv)
open TcpProtoSpec.HostCalls (TcpHostConfig tcpNameId)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M Bf Rn Rw Ow : Type} {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {mtu : U32} {opens : Usize → Prop} {now : U64}
  {host last : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {calls : List (TcpSettleCall × TcpSettleAnswer)}
  {log : List TcpSettleEv} {events : List LayerEvSettle} {nm : TcpName}

theorem TcpHostRan.bare_before (ran : TcpHostRan mem laws mtu opens now host calls last)
    (rel : TcpTop.TcpRel mem laws config key cookieKey mtu host log events) (none_ : BringNone calls)
    (bare : TcpTop.Bare mem last nm) : ¬ ((config.after log).places (tcpNameId nm)).HasMemory := by
  obtain ⟨steps, after, _, onRecord, -⟩ := ran.stepped rel
  have quiet : config.after (log ++ steps) = config.after log :=
    TcpLayerTopJoin.after_append_quiet config fun e member slot =>
      Option.eq_none_iff_forall_ne_some.mpr fun memory fitted =>
        have ⟨at_, _, came⟩ := onRecord.fitted e member slot memory fitted
        none_ _ came at_ memory rfl
  exact quiet ▸ bare.on_record after

end StackGlue.Poll
