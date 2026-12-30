import TcpLayer.Lemmas.ReceiveGives.NoReopen
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.OpenNamesLocal

/-! # What this host's log keeps beyond the rules

RFC 9293 lets a SYN reopen a connection from TIME-WAIT (3.6.1), and an OPEN leave the local address open (3.9.1.1). This host does
neither, and gives the OPEN a name of its own. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpTop

/-- An OPEN is the first event of its name, no segment opens a connection of the name again, and an active OPEN names the local
address. -/
structure RecordRules {Message : Type} (log : List (HostEv Message)) : Prop where
  first : ∀ nm, OpenFirst (subLog nm log)
  stays : ∀ nm, Stays (subLog nm log)
  named : ∀ nm x t here b route, .conn nm x ∈ log → x.ev = .entry (.user t (.openActive here b route)) → here.isSome = true

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem TcpRel.record_rules (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) : RecordRules (toHostLog (project l)) := by
  obtain ⟨kept, _, base, -⟩ := rel
  obtain ⟨_, own, -⟩ := base.witness
  refine ⟨base.opened.first, stays_of_logged own base.only_logged, ?_⟩
  rintro nm ⟨pair, opens, _⟩ t here b route inside rfl
  obtain ⟨la, rfl⟩ := active_open_names_local kept (TcpLayerCookie.mem_subLog_of_conn_mem' inside)
  rfl

end TcpTop
