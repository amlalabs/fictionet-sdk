import TcpLayer.Top.Form.SynPasses
import TcpLayer.Lemmas.Handshake.Open.OwedPair
import TcpLayer.Lemmas.Queue.ChosenEntry
import TcpLayer.Lemmas.Queue.GoFirst
import TcpLayer.Lemmas.Queue.ReplySteps

/-! # A SYN passes only replies that the layers below put off

A reply is chosen behind those that were put off. What was owed between two sockets when their connection opened is marked
(`OpeningWaits`), and the connection's segment is offered when each marked reply was put off (`PairWaits`). -/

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

/-- Of what was owed when a connection opened, the replies between its two sockets are marked for as long as the peer has not
acknowledged the connection's SYN. -/
def OpeningWaits (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (log : List (CallsEv Msg)) : Prop :=
  ∀ ⦃i row⦄, SlotSome mem s i row → HasFourTuple row.state → ¬ TcpEffect.SynAnswered row → ∃ old,
    OwedAtOpening log (slotRecordId i row) (endsToPair row.ends) old ∧ GoFirst mem s row.ends old.length

/-- While a connection's segment is offered, not in TIME-WAIT, each marked reply between its two sockets was put off. -/
def PairWaits (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ ⦃at_ row places k item⦄, s.prepared = .Row at_ → SlotSome mem s at_ row → HasFourTuple row.state → row.state ≠ .TimeWait →
    mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places → k < s.owed_len.val →
    ringAt places s.owed_start.val k = some item → item.ends = row.ends → item.goes_first = true →
      k < (TcpEffect.chosenOwed s).val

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

/-- What was owed at the opening is in the queue. -/
theorem OwedAtOpening.within {nm : Nat} {pair : Lookup.Pair Address} {old : List QueuedReply}
    (opened : OwedAtOpening log nm pair old) (queue : HostQueueInv mem laws s log) : old.length ≤ s.owed_len.val := by
  obtain ⟨_, _, state, parts⟩ := opened.queued
  obtain ⟨_, state', size, -⟩ := queue.owed_match
  cases Option.some.inj (state.symm.trans state')
  rw [← size, parts, List.length_append]
  exact Nat.le_add_right _ _

/-- A connection's SYN leaves behind the replies between its two sockets that were owed when it opened. -/
theorem PairWaits.passes (waits : PairWaits mem s) (opening : OpeningWaits mem s log) {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    {cs : Nat → List (Inc Msg)} (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (queue : HostQueueInv mem laws s log) {at_ : Usize} {row : conn.Conn Bf Rn} (offered : s.prepared = .Row at_)
    (slot : SlotSome mem s at_ row) (four : HasFourTuple row.state) {pair : Lookup.Pair Address}
    (goes : endsToPair row.ends = pair) {opens : Option Opens} {tx : Tx} {more : SendMore}
    (begins : tx.seg.header.flags.syn = true → ¬ TcpEffect.SynAnswered row ∧ row.state ≠ .TimeWait) :
    SynPasses (WaitsBefore mem s) log (.host (.conn (slotRecordId at_ row) ⟨some pair, opens, .entry (.sent tx more)⟩)) := by
  subst goes
  intro syn
  obtain ⟨unanswered, open_⟩ := begins syn
  obtain ⟨old, opened, first⟩ := opening slot four unanswered
  refine ⟨_, old, rfl, opened, fun reply inside its => ?_⟩
  obtain ⟨_, _, state, parts⟩ := opened.queued
  obtain ⟨_, state', -, places, -⟩ := queue.owed_match
  cases Option.some.inj (state.symm.trans state')
  obtain ⟨k, early, rfl⟩ := List.mem_iff_getElem.mp inside
  have below := early.trans_le (opened.within queue)
  obtain ⟨_, _, read, here, same⟩ := places k below
  rw [parts, List.getElem?_append_left early, List.getElem?_eq_getElem early] at here
  cases here
  have ends := endsToPair_inj ((pair_of_matches same fun a diffserv seg bs is =>
    reply_ports reads state (parts ▸ List.mem_append_left _ (is ▸ inside))).symm.trans its)
  have places := (owedLaw laws).as_ref s.owed
  exact ⟨_, places, k, waits offered slot four open_ places below read ends (first places early read ends), below, _, read, same⟩

end TcpLayerTopInv
