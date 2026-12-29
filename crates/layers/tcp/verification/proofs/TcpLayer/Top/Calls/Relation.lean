import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # The relation every published TCP call keeps

`TcpRel mem laws config key cookieKey deviceMtu s log h`: the host `s` is the one the RFC log
`log` describes, and `h` is every call that crossed TCP's boundary, with its answer. `s` was made
by `Tcp::new` for the layout `config` and the ISN key `key`, with the cookie key `cookieKey`, on a
device of IP MTU `deviceMtu`. The relation carries `Kept`: RFC 9293's form allows `log`, and the
events of `log` read as exactly the inputs and outputs in `h`, in order. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- The host `s` stands for the RFC log `log`, with `h` across its boundary. -/
def TcpRel (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M Bf Rn Rw Ow) (log : List TcpSettleEv) (h : List LayerEvSettle) : Prop :=
  OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h

/-- RFC 9293's form for a host of this start, with the settlement of closed rows and the pull of
owed reports among its calls. -/
noncomputable abbrev tcpForm (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) :=
  openResolutionFormWithSettle config deviceMtu key cookieKey

end TcpTop
