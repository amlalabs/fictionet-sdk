import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLiftChecks
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryEmbed

/-! # Which public source histories are old ones, and what they say

`PublicSourceHistory.Representable` is the exact domain of `Embeds`: only layer
items, only wildcards, and only the old events. Each such history is one old
history and no other (`representable_iff`, `Embeds.unique`). An accepted ordinary
public SEND is recorded by items no old history has, so it ends the domain
(`not_representable_of_ready_send`), as a named source or a held birth does.

On the domain the new relation is the old one and the rows' own checks, read from
native fields (`Embeds.at_native_iff`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicUdpHistoryItem.layerEvent_injective : Function.Injective PublicUdpHistoryItem.layerEvent := by
  intro a b same_
  have read := congrArg publicUdpLayerItems (congrArg (fun e => [e]) same_)
  rw [show [PublicUdpHistoryItem.layerEvent a] = [a].map PublicUdpHistoryItem.layerEvent from rfl,
    show [PublicUdpHistoryItem.layerEvent b] = [b].map PublicUdpHistoryItem.layerEvent from rfl,
    publicUdpLayerItems_layer, publicUdpLayerItems_layer] at read
  exact List.head_eq_of_cons_eq read

structure PublicSourceHistory.Representable (history : PublicSourceHistory) : Prop where
  model : ∀ item ∈ history.log.model, ∃ old, item = PublicUdpHistoryItem.layerEvent old
  sources : ∀ event ∈ history.log.sources, ∃ old, event = .wildcard old
  lookupLog : ∀ event ∈ history.log.lookups, ∃ old, event = .ofWildcard old
  entries : ∀ e ∈ history.entries, ∃ t, e = .wildcard t
  refusal : ∀ r, history.refusal = some r → ∃ occ, r.1 = .wildcard occ

theorem PublicSourceHistory.representable_iff (history : PublicSourceHistory) :
    history.Representable ↔ ∃ old : ColdWildcardResolvingHistory, history.Embeds old := by
  have listed : ∀ {α β : Type} {f : α → β} {bs : List β}, (∀ b ∈ bs, ∃ a, b = f a) →
      ∃ xs : List α, bs = xs.map f := by
    intro α β f bs all
    induction bs with
    | nil => exact ⟨[], rfl⟩
    | cons b rest ih =>
      obtain ⟨a, rfl⟩ := all b List.mem_cons_self
      obtain ⟨xs, rfl⟩ := ih fun b member => all b (List.mem_cons_of_mem _ member)
      exact ⟨a :: xs, rfl⟩
  constructor
  · intro r
    obtain ⟨pulls, model⟩ := listed r.model
    obtain ⟨wildcards, sources⟩ := listed r.sources
    obtain ⟨log, lookupLog⟩ := listed r.lookupLog
    obtain ⟨tracked, entries⟩ := listed r.entries
    obtain ⟨refusal, owed⟩ : ∃ refusal, history.refusal = publicSourceRefusalOf refusal := by
      cases eq : history.refusal with
      | none => exact ⟨none, rfl⟩
      | some pair =>
        obtain ⟨occ, wild⟩ := r.refusal pair eq
        exact ⟨some (occ, pair.2), by rw [publicSourceRefusalOf, Option.map_some, ← wild]⟩
    exact ⟨⟨⟨⟨history.ordinary, pulls, wildcards⟩, tracked, refusal⟩, history.lookups, log⟩, rfl, model, sources,
      lookupLog, entries, owed, rfl⟩
  · rintro ⟨old, e⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e.model]; exact fun _ m => let ⟨a, _, eq⟩ := List.mem_map.mp m; ⟨a, eq.symm⟩
    · rw [e.sources]; exact fun _ m => let ⟨a, _, eq⟩ := List.mem_map.mp m; ⟨a, eq.symm⟩
    · rw [e.lookupLog]; exact fun _ m => let ⟨a, _, eq⟩ := List.mem_map.mp m; ⟨a, eq.symm⟩
    · rw [e.entries]; exact fun _ m => let ⟨a, _, eq⟩ := List.mem_map.mp m; ⟨a, eq.symm⟩
    · intro r eq
      rw [e.refusal] at eq
      obtain ⟨pair, _, rfl⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨pair.1, rfl⟩

theorem PublicSourceHistory.Embeds.unique {history : PublicSourceHistory} {old old' : ColdWildcardResolvingHistory}
    (one : history.Embeds old) (other : history.Embeds old') : old' = old := by
  have lookupEvent : Function.Injective PublicSourceLookupEvent.ofWildcard := by
    intro a b eq; cases a <;> cases b <;> cases eq <;> rfl
  have refusalOf : Function.Injective publicSourceRefusalOf := by
    refine Option.map_injective fun a b eq => ?_
    obtain ⟨occ, why⟩ := a; obtain ⟨occ', why'⟩ := b; cases eq; rfl
  obtain ⟨⟨⟨_, _, _⟩, _, _⟩, _, _⟩ := old
  obtain ⟨⟨⟨_, _, _⟩, _, _⟩, _, _⟩ := old'
  have pulls := List.map_injective_iff.mpr PublicUdpHistoryItem.layerEvent_injective
    (one.model.symm.trans other.model)
  have wildcards := List.map_injective_iff.mpr (fun _ _ => PublicSourceEvent.wildcard.inj)
    (one.sources.symm.trans other.sources)
  have log := List.map_injective_iff.mpr lookupEvent (one.lookupLog.symm.trans other.lookupLog)
  have tracked := List.map_injective_iff.mpr (fun _ _ => PublicSourceEntry.wildcard.inj)
    (one.entries.symm.trans other.entries)
  have refusal := refusalOf (one.refusal.symm.trans other.refusal)
  have ordinary := one.ordinary.symm.trans other.ordinary
  have lookups := one.lookups.symm.trans other.lookups
  dsimp only at pulls wildcards log tracked refusal ordinary lookups
  subst pulls wildcards log tracked refusal ordinary lookups
  rfl

theorem PublicSourceHistory.not_representable_of_ready_send {history : PublicSourceHistory}
    {packet : Udp.Host.PendingSend} {item : PublicUdpHistoryItem} (here : item ∈ publicUdpReadySendItems packet)
    (logged : item ∈ history.log.model) : ¬ history.Representable := by
  intro r
  obtain ⟨old, rfl⟩ := r.model item logged
  have read := publicUdpLayerItems_layer [old]
  have none : publicUdpLayerItem (PublicUdpHistoryItem.layerEvent old) = none := by
    unfold publicUdpReadySendItems at here
    rcases List.mem_cons.mp here with eq | last
    · rw [eq]; rfl
    · rw [List.mem_singleton.mp last]; rfl
  simp [publicUdpLayerItems, none] at read

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- What the old relation leaves out of the table: the rows' own checks and permissions, that
no datagram from 0.0.0.0 is queued, and that behind a wrap of a send queue no octets are free. -/
def UdpWildcardTableNative {UM U P Rows Addr : Type} (mem : memory.Memory UM U P Rows Addr)
    (u : Udp UM U P Rows Addr) : Prop := UdpTableChecksNative mem u ∧ UdpSendQueuesSound mem u

/-- The stage with lookups. -/
theorem PublicSourceHistory.Embeds.at_native_iff {history : PublicSourceHistory} {set : Sockets}
    {old : ColdWildcardResolvingHistory}
    (same_ : history.Embeds old) :
    history.At udp c₀ facts₀ n set ↔
      old.At udp c₀ facts₀ n set ∧ UdpWildcardTableNative (udpMemOf udp) set.udp.udp ∧
        allTaken old.base.events.pulls = true := by
  rw [same_.at_iff]
  constructor
  · rintro ⟨count, logged, q, tagged, st, checks, sound, taken⟩
    exact ⟨⟨count, logged, q, tagged, st⟩,
      ⟨(udpTableChecks_native_iff st.body.config st.body.bootstrapMode).mp checks, sound⟩, taken⟩
  · rintro ⟨⟨count, logged, q, tagged, st⟩, ⟨checks, sound⟩, taken⟩
    exact ⟨count, logged, q, tagged, st, (udpTableChecks_native_iff st.body.config st.body.bootstrapMode).mpr checks,
      sound, taken⟩

/-- The same on `n` physical rows, however many are in use. -/
theorem PublicSourceHistory.Embeds.on_rows_native_iff {history : PublicSourceHistory} {set : Sockets}
    {old : ColdWildcardResolvingHistory}
    (same_ : history.Embeds old) :
    history.OnRows udp c₀ facts₀ n set ↔
      (ColdWildcardLookupsLogged old.base.tracked old.lookups old.log ∧
        ∃ q tagged, ColdWildcardManyResolvingState (udpMemOf udp) c₀ facts₀ n set.udp.udp
          old.base.events.ordinary old.base.events.pulls q tagged old.base.tracked old.lookups old.base.refusal) ∧
      UdpWildcardTableNative (udpMemOf udp) set.udp.udp ∧ allTaken old.base.events.pulls = true := by
  -- The relation on rows does not read the facade's count.
  have full := same_.at_native_iff (udp := udp) (c₀ := c₀) (facts₀ := facts₀) (n := n)
    (set := { set with udp := { set.udp with count := n } })
  exact ⟨fun rows => let ⟨⟨_, old⟩, checks⟩ := full.mp ⟨rfl, rows⟩; ⟨old, checks⟩,
    fun ⟨old, checks⟩ => (full.mpr ⟨⟨rfl, old⟩, checks⟩).2⟩

/-- The ordinary and owing stages, both ways. -/
theorem PublicSourceHistory.Embeds.at_ordinary_native_iff {history : PublicSourceHistory} {set : Sockets}
    {base : ColdWildcardEgressHistory}
    {log : List ColdWildcardLookupEvent} (same_ : history.Embeds ⟨base, fun _ => .none, log⟩) :
    history.At udp c₀ facts₀ n set ↔
      base.At udp c₀ facts₀ n set ∧ UdpWildcardTableNative (udpMemOf udp) set.udp.udp ∧
        allTaken base.events.pulls = true := by
  rw [same_.at_native_iff, coldWildcardResolving_at_none_iff]

/-- The ordinary and owing stages on `n` physical rows. -/
theorem PublicSourceHistory.Embeds.owing_native_iff {history : PublicSourceHistory} {set : Sockets}
    {base : ColdWildcardEgressHistory} {log : List ColdWildcardLookupEvent}
    (same_ : history.Embeds ⟨base, fun _ => .none, log⟩) :
    history.OnRows udp c₀ facts₀ n set ↔
      (∃ q tagged, ColdWildcardManyOwingState (udpMemOf udp) c₀ facts₀ n set.udp.udp base.events.ordinary
        base.events.pulls q tagged base.tracked base.refusal) ∧
      UdpWildcardTableNative (udpMemOf udp) set.udp.udp ∧ allTaken base.events.pulls = true := by
  rw [same_.on_rows_native_iff]
  simp only [coldWildcardManyResolving_none_iff]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun _ _ some_ => (by cases some_), h.1⟩, h.2⟩⟩

/-- With no report owed it is the relation the ordinary steps start from. -/
theorem PublicSourceHistory.Embeds.rel_native_iff {history : PublicSourceHistory} {set : Sockets}
    {base : ColdWildcardEgressHistory} {log : List ColdWildcardLookupEvent}
    (same_ : history.Embeds ⟨base, fun _ => .none, log⟩) (idle : set.udp.udp.send_error = none) :
    history.OnRows udp c₀ facts₀ n set ↔
      ColdWildcardManyRel (udpMemOf udp) c₀ facts₀ n set.udp.udp base.events.ordinary base.events.pulls
        base.tracked base.refusal base.events.wildcards ∧
      UdpWildcardTableNative (udpMemOf udp) set.udp.udp ∧ allTaken base.events.pulls = true := by
  rw [same_.owing_native_iff]
  exact and_congr_left fun _ => ⟨
    fun ⟨q, tagged, st⟩ => ⟨q, tagged, st.run, st.kept, st.body, st.slotSound idle⟩,
    fun ⟨q, tagged, st⟩ => ⟨q, tagged, st.run, st.kept, st.body, fun _ => st.slotSound⟩⟩

#print axioms PublicSourceHistory.representable_iff
#print axioms PublicSourceHistory.Embeds.unique
#print axioms PublicSourceHistory.not_representable_of_ready_send
#print axioms PublicSourceHistory.Embeds.at_native_iff
#print axioms PublicSourceHistory.Embeds.on_rows_native_iff
#print axioms PublicSourceHistory.Embeds.at_ordinary_native_iff
#print axioms PublicSourceHistory.Embeds.owing_native_iff
#print axioms PublicSourceHistory.Embeds.rel_native_iff

end StackGlue.Poll
