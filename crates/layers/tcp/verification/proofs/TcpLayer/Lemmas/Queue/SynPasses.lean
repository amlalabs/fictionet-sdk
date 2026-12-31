import TcpLayer.Top.Form.SynPasses
import TcpLayer.Lemmas.Handshake.Open.OwedPair
import TcpLayer.Lemmas.Queue.ChosenEntry
import TcpLayer.Lemmas.Queue.ReplySteps

/-! # A SYN passes only replies that the layers below put off

A reply is chosen behind those that were put off, and a connection's segment is offered when all in the queue wait
(`PairWaits`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopHandshakeOpen (pair_of_matches endsToPair_inj)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}

/-- The reply is before the one chosen, so the layers below put it off. -/
def WaitsBefore (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (reply : QueuedReply) : Prop :=
  ∃ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places ∧
    ∃ k < (TcpEffect.chosenOwed s).val, k < s.owed_len.val ∧
      ∃ item, ringAt places s.owed_start.val k = some item ∧ OwedItemMatches item reply

/-- While a connection's segment is offered, each reply in the queue between its two sockets was put off. -/
def PairWaits (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ ⦃at_ row places k item⦄, s.prepared = .Row at_ → SlotSome mem s at_ row → HasFourTuple row.state →
    mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places → k < s.owed_len.val →
    ringAt places s.owed_start.val k = some item → row.ends = item.ends → k < (TcpEffect.chosenOwed s).val

/-- The chosen reply leaves behind those that were put off. -/
theorem ChosenReply.passes {item : Owed} (chosen : ChosenReply (owedLaw laws) s item) (queue : HostQueueInv mem laws s log)
    {owed : OwedState} (state : owedState log = some owed) {entry : QueuedReply}
    (at_ : owed.replies[(TcpEffect.chosenOwed s).val]? = some entry) {t : Nat} :
    SynPasses (WaitsBefore mem s) log (replySent t entry) := by
  cases entry with
  | conn => trivial
  | reply =>
    intro _ before after state' split others earlier inside
    cases Option.some.inj (state.symm.trans state')
    obtain ⟨_, state', -, places, -⟩ := queue.owed_match
    cases Option.some.inj (state.symm.trans state')
    obtain ⟨k, within, rfl⟩ := List.mem_iff_getElem.mp inside
    have early : k < (TcpEffect.chosenOwed s).val := by
      by_contra late
      have within : (TcpEffect.chosenOwed s).val < before.length := by omega
      rw [split, List.getElem?_append_left within] at at_
      exact others _ (List.mem_of_getElem? at_) rfl
    obtain ⟨_, _, read, here, same⟩ := places k (early.trans chosen.below)
    rw [split, List.getElem?_append_left within, List.getElem?_eq_getElem within] at here
    cases here
    exact ⟨_, (owedLaw laws).as_ref _, k, early, early.trans chosen.below, _, read, same⟩

/-- A connection's segment leaves behind the replies between its two sockets. -/
theorem PairWaits.passes (waits : PairWaits mem s) {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {cs : Nat → List (Inc Msg)}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies) (queue : HostQueueInv mem laws s log) {at_ : Usize}
    {row : conn.Conn Bf Rn} (offered : s.prepared = .Row at_) (slot : SlotSome mem s at_ row) (four : HasFourTuple row.state)
    {pair : Lookup.Pair Address} (goes : endsToPair row.ends = pair) {nm : Nat} {opens : Option Opens} {tx : Tx}
    {more : SendMore} : SynPasses (WaitsBefore mem s) log (.host (.conn nm ⟨some pair, opens, .entry (.sent tx more)⟩)) := by
  rintro - _ _ ⟨⟩ state _ inside its
  obtain ⟨_, state', length, places, -⟩ := queue.owed_match
  cases Option.some.inj (state.symm.trans state')
  obtain ⟨k, here⟩ := List.mem_iff_getElem?.mp inside
  have below := length ▸ (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨_, _, read, here', same⟩ := places k below
  cases Option.some.inj (here.symm.trans here')
  have ends := pair_of_matches same fun a diffserv seg bs is => reply_ports reads state (is ▸ inside)
  exact ⟨_, (owedLaw laws).as_ref _, k,
    waits offered slot four ((owedLaw laws).as_ref _) below read (endsToPair_inj (goes.trans (its.symm.trans ends))),
        below, _, read, same⟩

end TcpLayerTopInv
