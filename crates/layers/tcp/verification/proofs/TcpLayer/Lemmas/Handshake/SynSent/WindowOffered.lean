import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok

/-! # SYN-SENT: the receive window after the peer's SYN is the window of our own

No ACK of ours has gone, so the one window offered is that of our SYN: the receive buffer, at most 65535 octets
(RFC 7323 section 2.2). The right edge stays within it, whatever text the segment brings. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)

namespace TcpLayerTopHandshakeSynSentWindow

variable {deviceMtu : Aeneas.Std.U32} {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `window_offered` after a SYN processed in SYN-SENT. -/
theorem syn_window_offered {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}
    {irs next : Nat} (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (state : c.state = .SynSent)
    (fresh : NoProc inc.proto) (process : x.d.action = .process) (syn : x.seg.isSyn = true)
    (log : inc'.proto = inc.proto ++ [.received x]) {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tol : Nat}
    (valid : ValidTraceUntimed cfgOf secret net tol inc'.agreed (inc.proto ++ [.received x])) (at_ : x.seg.header.seq = .ofNat irs) (after : next = irs + 1)
    (sync : Fld.rcv_sync.holds deviceMtu lwB lwE l' nm' row inc') (up : next ≤ row.recv.next.val)
    (edge : row.recv.edge.val ≤ next + min c.recv_buffer.size.val 65535) :
    Fld.window_offered.holds deviceMtu lwB lwE l' nm' row inc' := by
  intro synced live
  obtain ⟨rs, is, now, -⟩ := sync synced live
  show WindowOffered inc'.agreed inc'.proto _
  rw [log] at is ⊢
  have none_ := TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc fresh
  refine .first (next := next) none_ (onlySynsSent_of_fresh (SendStream.allOk_snoc valid.2.2.2.2.2.2.2.2.2.2).1 none_)
    (TcpLayerTopHandshakeSynSentAgreedOk.peerSyn_snoc_syn fresh process syn)
    (by rw [at_, after, UInt32.ofNat_add]; rfl) (fun rs' is' => ?_) up (by omega) fun s member => ?_
  · rw [is] at is'
    exact Option.some.inj is' ▸ now
  · rw [(hm.syn_sent_syns state s member).2.2.2.2.1]
    exact edge

end TcpLayerTopHandshakeSynSentWindow
