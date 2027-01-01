import StackProofs.Top.Glue.PollNetTraceTcpSince
import StackProofs.Top.Glue.PollPublicPollJoinTimed
import TcpLayer.Top.Calls.SynsPass

/-! # TCP prepares one segment and writes it

The step keeps `TcpSinceRel` on the clock, and what a SYN passed in the queue of replies had been put off when it began
(`TcpTop.SynsPass`). -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleEv LayerEvSettle)
open TcpProtoSpec.HostCalls (TcpHostConfig)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {start ready next : fictionet_layer_tcp.Tcp TM B G C O} {log : List TcpSettleEv} {events : List LayerEvSettle}

theorem TcpLeftRel.emits (live : TcpLeftRel mem laws config key cookieKey deviceMtu start log events) {now : U64}
    {hd : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} {out out' : Slice U8}
    (prepare : (TcpLayerTopInv.tcpTakes mem).LayerInst.prepare start now = ok (some hd, ready)) (len : out.length = hd.len.val)
    (emit : (TcpLayerTopInv.tcpTakes mem).LayerInst.emit ready now out = ok (next, out')) :
    ∃ es, TcpSinceRel mem laws config key cookieKey deviceMtu start log next (log ++ es)
        (events ++ [.down (.unit hd.requested out'.val)]) ∧
      Stamped (TcpTop.tcpForm config key cookieKey deviceMtu) log now (log ++ es) ∧ TcpTop.SynsPass mem start log es := by
  obtain ⟨es, mid, atPrepare, onPrepare, writes⟩ := TcpTop.prepare_emits live.1 prepare
  obtain ⟨next, out', es', again, -, last, atEmit, onEmit, passes⟩ := writes out len
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans emit)
  have stood {P} (keeps : KeepsLog _ (TcpLayerTopJoin.tcpHostApiWithSettleOn mem (fun _ => none) deviceMtu)
      (TcpTop.tcpForm config key cookieKey deviceMtu) TcpLayerTopJoin.tcpReadingWithSettle
      (TcpTop.TcpRel mem laws config key cookieKey deviceMtu) P) (began : P start log events) :
      P next (log ++ (es ++ es')) (events ++ [.down (.unit hd.requested out'.val)]) :=
    List.append_assoc .. ▸ keeps.emit es' _ live.1 prepare len mid (keeps.later es mid (keeps.prepare live.1 began prepare))
      emit last fun _ no => nomatch List.mem_singleton.mp no
  have stamped := ((Stamped.refl log now).grow atPrepare onPrepare).grow atEmit onEmit
  rw [List.append_assoc] at last stamped
  exact ⟨es ++ es', ⟨live.passes last (stood (TcpTop.dials_stand_keeps id) live.2.2.2) (by simp [StackAccept.PlainItem]),
    stood (TcpTop.text_stood_keeps id) .refl, stood (TcpTop.listeners_stand_keeps id) (.refl live.1.1)⟩, stamped, passes⟩

end StackGlue.Poll
