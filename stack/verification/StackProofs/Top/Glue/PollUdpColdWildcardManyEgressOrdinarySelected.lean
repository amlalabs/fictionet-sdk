import StackProofs.Top.Glue.PollUdpColdWildcardManyState
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySendable

/-! # The ordinary send native `Udp.prepare` chose, next to queued cold wildcards

The chosen row has no wildcard at index 0, so its first entry stands for the
row's first ordinary send. Other wildcards may be anywhere else. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardOrdinarySelected

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOs (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The datagram of an ordinary send. -/
abbrev udpDatagramOf (packet : Udp.Host.PendingSend) : Udp.Datagram :=
  ⟨packet.request.srcPort, packet.request.dstPort, packet.request.data⟩

/-- The facts RFC 768 and RFC 1122 read for an ordinary send of the run `q`. -/
abbrev udpSendFactsAt (c₀ : Cfg) (q : RunWithConfig) (packet : Udp.Host.PendingSend) :
    Udp.Host.SendFacts :=
  sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap packet.request

/-- The first entry of row `s.chosen` is the ordinary send `packet`, from `src`.
`header` asks IP for the send `out`, and so do the datagram's octets with the
checksum over `addrs`. -/
structure ColdWildcardOrdinarySelected (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (s : UdpState) (q : RunWithConfig) (tagged earlier later : List (Usize × Udp.Host.PendingSend))
    (packet : Udp.Host.PendingSend) (src : Udp.Host.Address) (addrs : Udp.IpAddrs)
    (out : Udp.Host.IpSend)
    (header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop where
  split : tagged = earlier ++ (s.chosen, packet) :: later
  first : pendingAtRow s.chosen earlier = []
  source : packet.requestAndSource = (packet.request, some src)
  live : packet.ended = false
  notFailed : packet.resolution.isFailed = false
  allowed : RetainedSendAllowed (udpSendFactsAt c₀ q packet) packet.taken (.sent out (some src))
  len : header.len.val = 8 + packet.request.data.length
  sameIp : SameIp header.requested.source header.requested.destination addrs
  request : downRel (.request header.requested) (.send out)
  unit : ∀ raw : List U8, octs raw = Udp.layout (udpDatagramOf packet)
      (Udp.transmittedChecksum (Udp.computedChecksum addrs (Udp.layout (udpDatagramOf packet) 0))) →
    downRel (.unit header.requested raw) (.send out)
  entry : ∃ sock m rest met, ∃ pay : Slice U8,
    (uRowsOs mem).row s.rows s.chosen = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay ∧
    HeadResolution sock.wait_v6 packet.resolution ∧
    RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m packet

theorem ColdWildcardManyTableState.ordinary_selected {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState} {l : List RetainedUdpEvent}
    {h : List UdpPullHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked refusal wcLog)
    (ready : RetainedReady mem s n header) (ordinary : coldWildcardAt tracked s.chosen 0 = false) :
    refusal = none ∧ ∃ earlier packet later src addrs out,
      ColdWildcardOrdinarySelected mem c₀ s q tagged earlier later packet src addrs out header := by
  have b := st.body
  obtain ⟨noError, i, sock, met, pay, m, rest, source, initializing, hChosen, lt, hRow, view, hFits, hAdd,
    hRequest, _, hCase⟩ := ready.ready
  subst hChosen
  have noRefusal : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have := b.report.1; rw [noError] at this; cases this
  subst noRefusal
  have noErrors : q.res.udp.errors = [] := by
    have := b.report; rw [ColdWildcardManyReport, noError] at this; exact this
  have hLen : sock.tx.len ≠ 0#usize := fun h0 => by
    have := view.len; rw [h0] at this; simp at this
  have head := b.heads _ sock lt hRow hLen
  rw [ite_eq_right (by simp [ordinary])] at head
  obtain ⟨packet, hHead, status⟩ := head
  obtain ⟨earlier, behind, split, noEarlier, _⟩ := pendingAtRow_head_position hHead
  obtain ⟨es, met1, pay1, tx⟩ := (b.fifo _ sock lt hRow).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
  have sends := tx.ordinary
  rw [coldWildcardOrdinaryFrom_cons, ite_eq_right (by simp [ordinary])] at sends
  have sent : RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
      pay.val m packet := by
    cases hP : pendingAtRow s.chosen tagged with
    | nil => rw [hP] at hHead; cases hHead
    | cons p ps =>
      rw [hP] at hHead sends
      obtain rfl := Option.some.inj hHead
      cases sends with | cons first _ => exact first
  have inside : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  obtain ⟨live, addrs, sp, out_⟩ := udp_prepared_sendable b.config b.bootstrapMode b.boot ready rfl hRow view
    hFits hAdd hRequest hCase sent inside
  have committed : committedReq packet.request packet.taken.source =
      { packet.request with source := some (toAddress m.local) } := by rw [sent.reported]; rfl
  obtain ⟨out, allowed, request, unit⟩ := out_.sends _ rfl
  obtain ⟨hSource, hDestination⟩ := send_of_addresses hRequest
  have queued : packet ∈ q.res.pending := by
    rw [← b.queueMap, split, List.map_append, List.map_cons]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨rfl, earlier, packet, behind, toAddress m.local, addrs, out,
    { split := split
      first := noEarlier
      source := congrArg (fun a => (packet.request, a)) sent.reported
      live := live
      notFailed := st.slotSound noErrors packet queued
      allowed := ?_
      len := by simpa [committed] using out_.len
      sameIp := by rw [hSource, hDestination]; exact out_.same_ip
      request := request
      unit := fun raw h => unit raw (by simpa [committed] using h)
      entry := ⟨sock, m, rest, met, pay, hRow, view, status, sent⟩ }⟩
  unfold RetainedSendAllowed
  rw [live, show committedReq packet.taken.req packet.taken.source = _ from committed]
  rw [committed] at allowed
  exact allowed

end ColdWildcardOrdinarySelected

#print axioms ColdWildcardManyTableState.ordinary_selected

end StackGlue.Poll
