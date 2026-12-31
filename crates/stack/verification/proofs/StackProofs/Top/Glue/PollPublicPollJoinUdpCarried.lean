import StackProofs.Top.Glue.PollPublicPollJoinUdpLeave

/-! # UDP at a history, with the ledger of accepted datagrams

`UdpCarried` is what holds between two calls, and `UdpGoesOn` one call after another. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Carried

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The UDP host `u` at the history `next`, with the ledger of accepted datagrams. -/
structure UdpCarried (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState) (next : PublicSourceHistory)
    (accepted : List PublicUdpOrdinalEntry) (ended : List (Nat × UdpOutcome)) (owing : Option Nat) : Prop where
  ledger : UdpLedger accepted ended owing
  owes : UdpOrdinaryOwing u accepted next.refusal owing
  told : UdpTooLongTold u accepted next.log ended owing
  logged : PublicSourceLookupsLogged next.entries next.log.lookups
  state : ∃ q tagged, PublicSourceState mem c₀ facts₀ n u next.ordinary next.log.model q tagged next.entries next.refusal ∧ PublicUdpOrdinalAlignment accepted next tagged

/-- From the history `next` UDP went on to the host `u`, `items` passed, from any log that ends there, and the
datagrams `ends` ended. -/
def UdpGoesOn (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (next : PublicSourceHistory) (accepted₀ : List PublicUdpOrdinalEntry)
    (ended : List (Nat × UdpOutcome)) (u : UdpState) (ends : List (Nat × UdpOutcome))
    (items : List PublicUdpHistoryItem) : Prop :=
  ∃ (after : PublicSourceHistory) (ordinary : List RetainedUdpEvent) (log : PublicUdpLog)
    (accepted : List PublicUdpOrdinalEntry) (owing : Option Nat),
    after.ordinary = next.ordinary ++ ordinary ∧ after.log = next.log ++ log ∧ log.sends = [] ∧
    (∀ {old l crossed}, old ++ l.sends = next.log.sends → PublicUdpCrossing old l crossed →
      PublicUdpCrossing old (l ++ log) (crossed ++ items)) ∧
    UdpEndsRead accepted ends items ∧ UdpCarried mem c₀ facts₀ n u after accepted (ended ++ ends) owing ∧
    UdpLedgerKept accepted₀ accepted ∧
    ∀ item ∈ log.model, ∀ {UE : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr), ¬ UdpUserEvent udp item

end Carried

theorem UdpCarried.sends {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {u : Udp UM U P Rows Addr} {next : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry}
    {ended : List (Nat × UdpOutcome)} {owing : Option Nat}
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) :
    accepted.map (·.accepted) = next.log.sends := let ⟨_, _, _, aligned⟩ := carried.state; aligned.sends

/-- The ends since the step began, read for the datagrams the log accepted. Where they
are queued now does not matter. -/
def UdpSentRead (next : PublicSourceHistory) (ends : List (Nat × UdpOutcome)) (h : List PublicUdpHistoryItem) : Prop :=
  ∃ accepted : List PublicUdpOrdinalEntry, accepted.map (·.accepted) = next.log.sends ∧ UdpEndsRead accepted ends h

variable {p : PublicProfile} {m : PublicModel p}

/-- The carrier of one step, and what passed before it. -/
theorem PublicUdpOn.carried {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    (on : PublicUdpOn m u h) : ∃ (next : PublicSourceHistory) (log : PublicUdpLog)
      (accepted : List PublicUdpOrdinalEntry) (ends : List (Nat × UdpOutcome)) (owing : Option Nat),
      UdpRunOn m next ∧ (next.log = m.udp.log ++ log ∧ log.sends = []) ∧
      PublicUdpCrossing m.udp.log.sends log h ∧ UdpSentRead next ends h ∧
      UdpLedgerKept m.accepted accepted ∧ (∀ item ∈ log.model, ¬ UdpUserEvent p.udp item) ∧
      UdpCarried p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts m.udpRows u next
        accepted (m.ended ++ ends) owing :=
  let ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  ⟨next, log, accepted, ends, owing, at_.run, ⟨at_.logged, at_.quiet⟩, at_.crossing, ⟨accepted, at_.aligned.sends, at_.read⟩,
    at_.ledgerKept, at_.noUdpCall,
    ⟨at_.ledger, at_.owing, at_.told, at_.lookups, q, tagged, at_.state, at_.aligned⟩⟩

theorem UdpCarried.on {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat}
    (carried : UdpCarried p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts m.udpRows u
      next accepted (m.ended ++ ends) owing) (run : UdpRunOn m next)
    (logged : next.log = m.udp.log ++ log ∧ log.sends = []) (crossing : PublicUdpCrossing m.udp.log.sends log h)
    (written : UdpSentRead next ends h) (ledgerKept : UdpLedgerKept m.accepted accepted)
    (noUdpCall : ∀ item ∈ log.model, ¬ UdpUserEvent p.udp item) :
    PublicUdpOn m u h :=
  let ⟨q, tagged, state, aligned⟩ := carried.state
  let ⟨_, sends, reads⟩ := written
  ⟨next, log, accepted, ends, owing, q, tagged,
    ⟨run, logged.1, logged.2, crossing, carried.ledger, carried.told, carried.owes,
      reads.kept (more := []) (by rw [aligned.sends, sends, List.append_nil]), carried.logged, state, aligned,
      ledgerKept, noUdpCall⟩⟩

theorem UdpGoesOn.on {u' : Udp p.UM p.U p.P p.Rows p.Addr} {h items : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted₀ : List PublicUdpOrdinalEntry}
    {ends ends' : List (Nat × UdpOutcome)}
    (step : UdpGoesOn p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts m.udpRows next
      accepted₀ (m.ended ++ ends) u' ends' items) (run : UdpRunOn m next)
    (logged : next.log = m.udp.log ++ log ∧ log.sends = []) (crossing : PublicUdpCrossing m.udp.log.sends log h)
    (written : UdpSentRead next ends h) (ledgerKept : UdpLedgerKept m.accepted accepted₀)
    (noUdpCall : ∀ item ∈ log.model, ¬ UdpUserEvent p.udp item) :
    PublicUdpOn m u' (h ++ items) := by
  obtain ⟨after, ordinary', log', accepted, owing, run', logged', quiet, crosses, written', carried,
    boot', noUdpCall'⟩ := step
  obtain ⟨_, sends, reads⟩ := written
  refine UdpCarried.on (ends := ends ++ ends') (List.append_assoc .. ▸ carried)
    (run.more run') ⟨by rw [logged', logged.1, List.append_assoc], by
      rw [PublicUdpLog.sends_append, logged.2, quiet]; rfl⟩
    (crosses (by rw [logged.1, PublicUdpLog.sends_append]) crossing)
    ⟨accepted, UdpCarried.sends carried, (reads.kept (more := log'.sends) (by
      rw [UdpCarried.sends carried, sends, logged', PublicUdpLog.sends_append])).append written'⟩
    (ledgerKept.trans boot') (by
      rw [PublicUdpLog.model_append]
      exact List.forall_mem_append.mpr ⟨noUdpCall, fun item here => noUdpCall' item here _⟩)

end StackGlue.Poll
