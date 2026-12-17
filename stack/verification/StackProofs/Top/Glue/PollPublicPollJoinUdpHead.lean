import StackProofs.Top.Glue.PollPublicPollJoinUdpCarried
import StackProofs.Top.Glue.PollPublicPollJoinUdpPrepareReturns
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory

/-! # The head a `prepare` that answered took, with its number

`UdpCarried.head` reads, at the state `prepare` left, the first entry of the chosen row:
a datagram outside the run with the exact SEND of it, or an ordinary packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The fields of the SEND that no entry chooses. -/
theorem RetainedReady.request {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {n : Usize}
    {s : Udp UM U P Rows Addr} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (ready : RetainedReady mem s n unit) : unit.len.val ≤ Udp.maxLength ∧
      unit.requested.payload.val = unit.len.val ∧ unit.requested.receiver_limit = none := by
  obtain ⟨_, _, _, _, _, m, _, source, initializing, _, _, _, _, fits, total, request, _⟩ := ready.ready
  have small : unit.len.val ≤ Udp.maxLength := by
    obtain ⟨_, size, small⟩ := fits_family_ok m.remote m.len s.size4_max s.size6_max
    have := small (Library.ok_inj (size.symm.trans fits))
    have add := UScalar.add_equiv HEADER m.len
    rw [total] at add
    have value := add.2.1
    rw [UdpLayerSend.header_val] at value
    omega
  have exact_ : ∀ i, fictionet_interface_datagrams.length unit.len = ok i → i.val = unit.len.val := by
    intro i run
    have bound := small
    unfold Udp.maxLength at bound
    unfold fictionet_interface_datagrams.length at run
    have top : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
      rw [UScalar.cast_val_eq]
      have max : core.num.U32.MAX.val = 4294967295 := rfl
      rw [max, Nat.mod_eq_of_lt (by scalar_tac)]
    have within : ¬ unit.len > UScalar.cast .Usize core.num.U32.MAX := by
      change ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < unit.len.val
      omega
    simp only [lift, Std.bind_ok, within, ↓reduceIte] at run
    rw [← Library.ok_inj run, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change unit.len.val < 2 ^ 32; omega)
  unfold send_of at request
  cases entry : m.entry with
  | Outbound _ _ _ _ _ | Datagram _ _ _ =>
    rw [entry] at request
    obtain ⟨i, length, request⟩ := Library.bind_ok_inv request
    rw [← Library.ok_inj request]; exact ⟨small, exact_ i length, rfl⟩

section Asks

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

theorem PublicSourceEntry.Asked.asks {e : PublicSourceEntry} {c : Cfg} {u : UdpState}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} (asked : e.Asked c u unit)
    {mem : memory.Memory UM U P Rows Addr} {n : Usize} (ready : RetainedReady mem u n unit) :
    e.occ.Asks (e.sendSource u) unit.requested := by
  obtain ⟨_, payload, receiver⟩ := ready.request
  have len := payload.trans asked.len
  cases e <;> exact ⟨asked.source, asked.destination, asked.protocol, asked.tos, asked.hop, asked.df, len, receiver,
    asked.initializing⟩

theorem PublicSourceEntry.select_selects (e : PublicSourceEntry) (u : UdpState) :
    (e.selectEvent (e.sendSource u)).selects = some (e.occ, e.sendSource u) := by rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> rfl

theorem PublicSourceEntry.emit_wrote (e : PublicSourceEntry) (u : UdpState) (wire : List U8) :
    (e.emitEvent (e.sendSource u) wire).wrote = some (e.occ, e.sendSource u, wire) := by rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> rfl

end Asks

theorem PublicSourceEntry.unsent_refused (e : PublicSourceEntry) (why : fictionet_interface_datagrams.SendRefusal) :
    (e.unsentEvent why).refusedBelow = some (e.occ, why) := by rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> rfl

section Head

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
variable {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {next : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
variable {owing : Option Nat} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}

/-- The chosen head, at the state `u` with the history `next`. -/
structure UdpHeadAt (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (u : UdpState) (next : PublicSourceHistory) (accepted : List PublicUdpOrdinalEntry)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  inside : u.chosen.val < n.val
  free : u.send_error = none
  noRefusal : next.refusal = none
  aligned : PublicUdpOrdinalAlignment accepted next tagged
  ordered : next.entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos
  state : PublicSourceState mem c₀ facts₀ n u next.ordinary next.log.model q tagged (next.entries.map (·.settled))
    next.lookups none
  head : (∃ e ∈ next.entries, e.pos = 0 ∧ u.chosen = e.slot ∧ e.Asked (cfgWithLive c₀ q.live) u unit) ∨
    publicSourceAt next.entries u.chosen 0 = false ∧ next.lookups u.chosen = .none ∧
      ∃ earlier packet later src addrs sent,
        ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later packet src addrs sent unit ∧
        packet.request.destination = toAddress unit.requested.destination

theorem UdpCarried.head {u : UdpState} (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing)
    (ready : RetainedReady mem u n unit) :
    owing = none ∧ ∃ q tagged, UdpHeadAt mem c₀ facts₀ n u next accepted unit q tagged := by
  have free := ready.ready.1
  have inside : u.chosen.val < n.val := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, lt, _⟩ := ready.ready; exact lt
  obtain ⟨q, tagged, st, aligned⟩ := carried.state
  obtain ⟨clear, _⟩ := st.body.free free
  have none_ : owing = none := by
    have := carried.owes.slot
    rw [free] at this
    cases owing with
    | none => rfl
    | some _ => cases this
  have settled := st.moved st.body.settled rfl rfl (fun _ _ h => h) st.checks
  rw [clear] at settled
  refine ⟨none_, q, tagged, inside, free, clear, aligned, st.body.ordered, settled, ?_⟩
  cases front : publicSourceAt next.entries u.chosen 0 with
  | true =>
    obtain ⟨e, queued, slot, head⟩ := publicSourceAt_iff.mp front
    exact .inl ⟨e, queued, head, slot.symm, settled.body.entry_asked queued head ready slot.symm⟩
  | false =>
    obtain ⟨earlier, packet, later, src, addrs, sent, selected, _, destination⟩ := settled.ordinary_selected ready
      (by rw [publicSourceAt_map fun e => ⟨e.settled_slot, e.settled_pos⟩]; exact front)
    exact .inr ⟨rfl, st.body.ordinary_idle front, earlier, packet, later, src, addrs, sent, selected, destination⟩

/-- No other number is at the place of the entry that left. -/
theorem keeps_behind {id : Nat} {slot : Usize} {next' : List PublicUdpOrdinalEntry}
    (alone : ∀ (j : Nat) (entry : PublicUdpOrdinalEntry) (e : PublicSourceEntry), accepted[j]? = some entry →
      entry.sourceEntry = some e → e.slot = slot → e.pos = 0 → j = id)
    (others : ∀ j : Nat, j ≠ id → next'[j]? = accepted[j]?.map (PublicUdpOrdinalEntry.sourceHeadLeft slot)) :
    ∀ (j : Nat) (a b : PublicUdpOrdinalEntry), j ≠ id → accepted[j]? = some a → next'[j]? = some b →
      PublicUdpOrdinalEntry.Stays a b := by
  intro j a b ne readA readB
  rw [others j ne, readA] at readB
  obtain rfl := Option.some.inj readB
  exact .headLeft fun e source here => ne (alone j a e readA source here.1 here.2)

/-- An entry in the ledger at the front of an ordinary row: there is none. -/
theorem no_source_head {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment accepted next tagged) {slot : Usize}
    (ordinary : publicSourceAt next.entries slot 0 = false) {id : Nat} :
    ∀ (j : Nat) (entry : PublicUdpOrdinalEntry) (e : PublicSourceEntry), accepted[j]? = some entry →
      entry.sourceEntry = some e → e.slot = slot → e.pos = 0 → j = id := by
  intro j entry e read source here head
  have member : e ∈ next.entries := by
    rw [← aligned.sources]; exact List.mem_filterMap.mpr ⟨entry, List.mem_of_getElem? read, source⟩
  rw [publicSourceAt_iff.mpr ⟨e, member, here, head⟩] at ordinary; cases ordinary

/-- The number of the ordinary packet first on row `slot`, and what was accepted with it. -/
theorem ordinary_holds (holds : UdpLedgerHolds accepted) {id : Nat} {entry : PublicUdpOrdinalEntry} {slot : Usize}
    {packet : Udp.Host.PendingSend} (read : accepted[id]? = some entry)
    (at_ : entry.ordinaryAt slot = some packet) : entry.queued.isSome = true ∧ slot = entry.accepted.slot ∧
      packet.request = entry.accepted.request := by
  have held := holds entry (List.mem_of_getElem? read)
  obtain ⟨sent, pos, queued, owed⟩ := entry
  cases queued with
  | none => cases at_
  | some place =>
    cases place with
    | source | bootstrap => cases at_
    | ordinary i k p =>
      unfold PublicUdpOrdinalEntry.ordinaryAt at at_
      change (if i = slot then some p else none) = some packet at at_
      split at at_
      · rename_i same_
        obtain rfl := Option.some.inj at_
        obtain ⟨row, request, _⟩ := held _ rfl
        exact ⟨rfl, same_ ▸ row, request⟩
      · cases at_

/-- The occurrence first on its row is the datagram accepted under its number. -/
theorem source_sends (holds : UdpLedgerHolds accepted) {id : Nat} {entry : PublicUdpOrdinalEntry}
    {e : PublicSourceEntry} (read : accepted[id]? = some entry) (at_ : entry.sourceEntry = some e) :
    e.occ.Sends entry.accepted := by
  have held := holds entry (List.mem_of_getElem? read)
  obtain ⟨place, queued, is⟩ := Option.bind_eq_some_iff.mp at_
  cases place with
  | source e' => obtain rfl := Option.some.inj is; exact held _ queued
  | _ => cases is

theorem source_holds (holds : UdpLedgerHolds accepted) {id : Nat} {entry : PublicUdpOrdinalEntry}
    {e : PublicSourceEntry} (read : accepted[id]? = some entry) (at_ : entry.sourceEntry = some e) :
    entry.queued.isSome = true ∧ e.datagram =
      ⟨entry.accepted.srcPort.val, entry.accepted.to_.remote.port.val, octs entry.accepted.data⟩ := by
  have held := holds entry (List.mem_of_getElem? read)
  obtain ⟨sent, pos, queued, owed⟩ := entry
  cases queued with
  | none => cases at_
  | some place =>
    cases place with
    | ordinary | bootstrap => cases at_
    | source e' =>
      obtain rfl := Option.some.inj at_
      have sends := held _ rfl
      refine ⟨rfl, ?_⟩
      obtain ⟨srcPort, dstPort, payload⟩ := PublicSourceOccurrence.Sends.datagram sends
      change (⟨e'.occ.srcPort.val, e'.occ.dstPort.val, octs e'.occ.payload⟩ : Udp.Datagram) = _
      rw [srcPort, dstPort, payload]

end Head

end StackGlue.Poll
