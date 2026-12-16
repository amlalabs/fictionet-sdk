import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySend

/-! # The UDP side of one ordinary send, from the two native calls

One record for what native `prepare` then `emit` did with an ordinary send
while cold wildcards are queued: the send, its source, the octets, the place of
every wildcard, and the table before and after. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardOrdinarySent

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The parts of the ordinary run one send reads. -/
structure ColdWildcardOrdinaryValues where
  /-- The run and its queued sends before the step. -/
  run : RunWithConfig
  tagged : List (Usize × Udp.Host.PendingSend)
  /-- The queued sends before and after the one that left. -/
  earlier : List (Usize × Udp.Host.PendingSend)
  packet : Udp.Host.PendingSend
  later : List (Usize × Udp.Host.PendingSend)
  /-- Its source, the addresses its checksum covers, and the IP send made. -/
  src : Udp.Host.Address
  addrs : Udp.IpAddrs
  sent : Udp.Host.IpSend

/-- The event the send adds to the ordinary run. -/
abbrev ColdWildcardOrdinaryValues.event (w : ColdWildcardOrdinaryValues) (c₀ : Cfg) : RetainedUdpEvent :=
  .retainedSend (udpSendFactsAt c₀ w.run w.packet) w.packet.request w.src w.sent

/-- Native `prepare` on `u` answered `unit` and left `prepared`; native `emit`
then wrote `wire` and left `next`. The send was the ordinary `w.packet`. -/
structure ColdWildcardOrdinarySent (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (u prepared next : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (tracked : List ColdWildcardTracked)
    (wcLog : List ColdWildcardEvent)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (wire : Slice U8)
    (w : ColdWildcardOrdinaryValues) : Prop where
  start : ColdWildcardManyTableState mem c₀ facts₀ n u l h w.run w.tagged tracked none wcLog
  kept : ∀ t ∈ tracked, t.Kept mem u.rows prepared.rows
  selected : ColdWildcardOrdinarySelected mem c₀ prepared w.run w.tagged w.earlier w.later w.packet
    w.src w.addrs w.sent unit
  /-- The source committed for the send is the one named in the request to IP. -/
  source : w.src = toAddress unit.requested.source
  destination : w.packet.request.destination = toAddress unit.requested.destination
  /-- The octets, with the RFC 768 checksum, and the native rows. -/
  emitted : UdpHeadEmitted mem prepared next (udpDatagramOf w.packet) w.addrs wire
  down : downRel (.unit unit.requested wire.val) (.send w.sent)
  /-- Every wildcard of that row was behind the send. -/
  behind : ∀ t ∈ tracked, t.occ.slot = prepared.chosen → 0 < t.pos
  /-- Only that send left. Wildcards of its row moved up one place. -/
  finish : ColdWildcardManyTableState mem c₀ facts₀ n next (l ++ [w.event c₀])
    (h ++ [.down (.unit unit.requested wire.val)])
    (udpRunSent w.run (w.earlier ++ w.later)) (w.earlier ++ w.later)
    (tracked.map fun t => t.settled.behindHead prepared.chosen) none wcLog

/-- An address is fixed by its octets: four for IPv4, sixteen for IPv6. -/
private theorem address_of_octets {x : Udp.Host.Address} {a : fictionet_core.addresses.Address}
    (same_ : x.octets = addrOcts a) : x = toAddress a := by
  cases x <;> cases a <;> simp only [Udp.Host.Address.octets, addrOcts] at same_ <;> subst same_ <;>
    first | rfl | (rename_i size; simp at size)

theorem coldWildcard_ordinary_sent_of_runs {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u prepared next : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now later : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {body wire : Slice U8}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n u l h tracked refusal wcLog)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (ranPrepare : udpPrepare mem u now = ok (some unit, prepared))
    (ordinary : coldWildcardAt tracked prepared.chosen 0 = false)
    (size : body.length = unit.len.val) (ranEmit : udpEmit mem prepared later body = ok (next, wire)) :
    refusal = none ∧
      ∃ w, ColdWildcardOrdinarySent mem c₀ facts₀ n u prepared next l h tracked wcLog unit wire w := by
  obtain ⟨none_, kept, q, tagged, earlier, packet, later', src, addrs, sent, start, selected, emitted, down,
    finish⟩ := coldWildcardMany_send_ordinary_of_runs storage rel sendFacts ranPrepare ordinary size ranEmit
  obtain ⟨src', ⟨_, sourceOctets, destinationOctets⟩, _, _, _, _, _, _, _, _, reported, _⟩ := selected.allowed
  obtain rfl := reported src rfl
  have unitSend : UnitSend unit.requested wire.val sent := down
  have sameDestination : (committedReq packet.taken.req packet.taken.source).destination =
      packet.request.destination := by
    unfold committedReq; split <;> rfl
  rw [sameDestination] at destinationOctets
  refine ⟨none_, ⟨q, tagged, earlier, packet, later', src, addrs, sent⟩,
    { start, kept, selected, emitted, down, finish
      source := address_of_octets (sourceOctets.symm.trans unitSend.source)
      destination := address_of_octets (destinationOctets.symm.trans unitSend.destination)
      behind := fun t member slot => Nat.pos_of_ne_zero fun first => ?_ }⟩
  rw [coldWildcardAt_iff.mpr ⟨t, member, slot, first⟩] at ordinary
  cases ordinary

end ColdWildcardOrdinarySent

#print axioms coldWildcard_ordinary_sent_of_runs

end StackGlue.Poll
