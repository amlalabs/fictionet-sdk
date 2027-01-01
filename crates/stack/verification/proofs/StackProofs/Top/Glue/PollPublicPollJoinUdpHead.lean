import StackProofs.Top.Glue.PollPublicPollJoinUdpCarried
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory

/-! # The datagram a `prepare` that answered took

`UdpCarried.head` reads, at the state `prepare` left, what the chosen row sends next:
a datagram outside the run with the exact SEND of it, or an ordinary packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Asks

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

theorem PublicSourceEntry.Asked.asks {e : PublicSourceEntry} {c : Cfg} {u : UdpState}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} (asked : e.Asked c u unit)
    {mem : memory.Memory UM U P Rows Addr} {n : Usize} (ready : RetainedReady mem u n unit) :
    e.occ.Asks (e.sendSource u) unit.requested := by
  obtain ⟨_, payload, receiver⟩ := ready.request
  have len := payload.trans asked.len
  cases e <;> exact ⟨asked.source, asked.destination, asked.protocol, asked.tos, asked.hop, asked.df, asked.options, len, receiver,
    asked.initializing⟩

theorem PublicSourceEntry.select_selects (e : PublicSourceEntry) (u : UdpState) :
    (e.selectEvent (e.sendSource u)).selects = some (e.occ, e.sendSource u) := by rcases e with _ | _ | _ <;> rfl

theorem PublicSourceEntry.emit_wrote (e : PublicSourceEntry) (u : UdpState) (wire : List U8) :
    (e.emitEvent (e.sendSource u) wire).wrote = some (e.occ, e.sendSource u, wire) := by rcases e with _ | _ | _ <;> rfl

end Asks

section Head

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
variable {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {next : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
variable {owing : Option Nat} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}

/-- The chosen head, at the state `u` with the history `next`. -/
structure UdpHeadAt (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (u : UdpState) (next : PublicSourceHistory) (accepted : List PublicUdpOrdinalEntry)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  inside : u.chosen.val < n.val
  free : u.send_error = none
  noRefusal : next.refusal = none
  aligned : PublicUdpOrdinalAlignment accepted next tagged
  ordered : next.entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos
  state : PublicSourceState mem c₀ facts₀ n u next.ordinary next.log.model q tagged next.entries none
  head : (∃ e ∈ next.entries, UdpSendsAt mem u e.slot e.pos ∧ u.chosen = e.slot ∧
      e.Asked (cfgWithLive c₀ q.live) u unit) ∨
    ∃ k earlier packet later src addrs sent,
      ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later next.entries k packet src addrs sent unit ∧
      packet.request.destination = toAddress unit.requested.destination

theorem UdpCarried.head {u : UdpState} (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing)
    (ready : RetainedReady mem u n unit) :
    owing = none ∧ ∃ q tagged, UdpHeadAt mem c₀ facts₀ n u next accepted unit q tagged := by
  have free := ready.ready.1
  obtain ⟨inside, k, sends⟩ := ready.sends
  obtain ⟨q, tagged, st, aligned⟩ := carried.state
  obtain ⟨clear, _⟩ := st.body.free free
  have none_ : owing = none := by
    have := carried.owes.slot
    rw [free] at this
    cases owing with
    | none => rfl
    | some _ => cases this
  rw [clear] at st
  refine ⟨none_, q, tagged, inside, free, clear, aligned, st.body.ordered, st, ?_⟩
  cases one : publicSourceAt next.entries u.chosen k with
  | true =>
    obtain ⟨e, queued, slot, rfl⟩ := publicSourceAt_iff.mp one
    rw [← slot] at sends
    have ⟨_, _, _, _, _, next⟩ := sends
    exact .inl ⟨e, queued, sends, slot.symm, st.body.entry_asked queued next ready slot.symm⟩
  | false =>
    obtain ⟨earlier, packet, later, src, addrs, sent, selected, _, destination⟩ := st.ordinary_selected ready sends one
    exact .inr ⟨k, earlier, packet, later, src, addrs, sent, selected, destination⟩

/-- The datagram of an entry is the one accepted. -/
theorem PublicSourceOccurrence.Sends.datagram_eq {e : PublicSourceEntry} {send : PublicUdpSend} (sends : e.occ.Sends send) :
    e.datagram = ⟨send.srcPort.val, send.to_.remote.port.val, octs send.data⟩ := by
  obtain ⟨srcPort, dstPort, payload, options⟩ := sends.datagram
  change (⟨e.occ.srcPort.val, e.occ.dstPort.val, octs (e.occ.payload.drop e.occ.options.len.val)⟩ : Udp.Datagram) = _
  rw [srcPort, dstPort, payload, options]
  rfl

theorem PublicSourceOccurrence.Sends.optionOctets_eq {e : PublicSourceEntry} {send : PublicUdpSend}
    (sends : e.occ.Sends send) : e.optionOctets = octs send.options ∧ e.options = send.count := by
  obtain ⟨_, _, payload, options⟩ := sends.datagram
  refine ⟨?_, options⟩
  change octs (e.occ.payload.take e.occ.options.len.val) = _
  rw [payload, options]
  rfl

/-- What was written for an accepted datagram: its options, and it behind them. -/
theorem emitted_shown {u u' : UdpState} {send : PublicUdpSend} {addrs : Udp.IpAddrs} {wire : Slice U8}
    (emitted : Emitted mem u u' (octs send.options) ⟨send.srcPort.val, send.to_.remote.port.val, octs send.data⟩ addrs wire) :
    wire.val.take send.count.len.val = send.options ∧
      Udp.Encodes { addrs, options := octs send.options }
        ⟨send.srcPort.val, send.to_.remote.port.val, octs send.data⟩ (octs (wire.val.drop send.count.len.val)) := by
  have length : (octs send.options).length = send.count.len.val := (send.fit.optionOctets (request := send.request) rfl).2
  refine ⟨octs_inj ?_, length ▸ emitted.encodes⟩
  rw [List.map_take, emitted.layout, List.take_left' length]

end Head

end StackGlue.Poll
