import TcpLayer.Lemmas.Data.Rfc.React.RecReadsSnocLastNonWireReact
import TcpLayer.Lemmas.Recoverable.Step

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc
open TcpLayerTopRecoverable (extendLast hostReads_snoc incOk_snoc_no_receive HandoffIssChange)

set_option autoImplicit false

namespace TcpLayerTopDataRfcReact

variable {Message : Type}

/-- Append an internal receive reaction on the existing record. -/
theorem hostReads_snoc_conn_nonWireReact {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsNonWireReactEntry e)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ e.time)
    (hlast_ok : (extendLast last (.entry e)).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last))
    (hno_listen : nextStart last.toConn ≠ .listen)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry e⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies := by
  intro ev cs'
  let tag : Tagged Message := ⟨none, none, .entry e⟩
  have reads := hreads.1 nm hmem
  obtain ⟨_, _, _, reopens, lastStart, _, _, _, _⟩ := reads
  have sameProto : (extendLast last (.entry e)).proto = last.proto := by
    change proj (entries (last.carried ++ (last.own ++ [.entry e]))) = last.proto
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isNonWireReact_event?_none he)]
    rfl
  have sameNext : nextStart (extendLast last (.entry e)).toConn = nextStart last.toConn := by
    change (extendLast last (.entry e)).toConn.proto = last.toConn.proto at sameProto
    simp only [nextStart, sameProto]
  have lastRead : (cs nm).getLast? = some last := by rw [hcs_nm, List.getLast?_concat]
  have hnext (endedAfter : ended (extendLast last (.entry e)).proto = true) :
      nextStart (extendLast last (.entry e)).toConn = .fresh := by
    rw [sameNext]
    rw [sameProto] at endedAfter
    exact (lastStart last lastRead endedAfter).resolve_right hno_listen
  have tagOk : TagOk last.pair tag := by
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [tag, TagOk, Fits, Ev.ends, Ev.addressed, Ev.openCall, OpensOk]
  have notOpen : tag.ev.isOpen = false := by
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have notOpenCall : tag.ev.openCall = none := by
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have noReceive : ∀ rx more, Entry.received rx more ∉ entries [tag.ev] := by
    intro rx more
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [tag, entries]
  have nextOk := incOk_snoc_no_receive hreads hmem hcs_nm tag noReceive complete hlast_ok
  refine hostReads_snoc hreads hmem hcs_nm tag htime rfl tagOk notOpen notOpenCall
    ?_ hnext ?_ complete ?_ (HandoffIssChange.of_eq ?_) nextOk ?_
  · intro _ _
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · intro p member
    simpa only [tag, extendLast, TcpLayerTopRecoverable.total,
      stateOf_append_last_snoc_nonWireReact_end init last e he] using member
  · intro t same
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases same
  · change (sndState last.agreed (extendLast last (.entry e)).proto).iss = (sndState last.agreed last.proto).iss
    rw [sameProto]
  · rw [hcs_nm] at reopens
    exact incReopens_snoc_last_react he reopens

#print axioms hostReads_snoc_conn_nonWireReact

end TcpLayerTopDataRfcReact
