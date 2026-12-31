import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.EndpointTraceUntimedSnocDataUser
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Lists
import TcpLayer.Lemmas.Recoverable.Step

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopRecoverable (extendLast hostReads_snoc incOk_snoc_no_receive HandoffIssChange)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfc

variable {Message : Type}

/-! ## `RecReads` and `HostReads` snoc preservation for data user calls -/

private theorem lastCall_snoc_none {α : Type} (tr : List (Entry Message))
    (f : UserCall → Option α) (e : Entry Message)
    (he : (match e with | .user _ c => f c | _ => none) = none) :
    lastCall (tr ++ [e]) f = lastCall tr f := by
  unfold lastCall
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
  cases e with
  | user t c => dsimp only at he ⊢; rw [he]
  | _ => rfl

theorem listens_snoc_dataUser (l : List (Ev Message)) (e : Entry Message)
    (he : IsDataUserEntry e) :
    listens (l ++ [.entry e]) = listens l := by
  unfold listens
  rw [entries_snoc_entry]
  rw [lastCall_snoc_none]
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

theorem stateOf_append_last_snoc_end (init : List (Inc Message)) (last : Inc Message)
    (e : Entry Message) (he : IsDataUserEntry e) (aw : Option (Lookup.Awaits Address)) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    stateOf (init ++ [{ last with own := last.own ++ [.entry e] }]) (n + 1) aw =
    stateOf (init ++ [last]) n aw := by
  intro n
  have h2 : current (init ++ [last]) n = some (last, last.carried ++ last.own) := by
    induction init with
    | nil => simp [n, current]
    | cons a t ih =>
      simp only [n, List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
      cases t with
      | nil =>
        simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
        unfold current
        have hge : ¬ (a.own.length + last.own.length < a.own.length) := by omega
        simp only [hge, ↓reduceIte, current]
        have hsub : a.own.length + last.own.length - a.own.length = last.own.length := by omega
        rw [hsub, List.take_length]
      | cons b t' =>
        simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
        unfold current
        have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length < a.own.length) := by omega
        simp only [hge, ↓reduceIte]
        have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length - a.own.length =
            (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length := by omega
        rw [hsub]
        exact ih
  have h1 := current_append_last_snoc_end init last (.entry e)
  unfold stateOf
  rw [h1, h2]
  have hproj : proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
      proj (entries (last.carried ++ last.own)) := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isDataUserEntry_event?_none he)]
  have hlis : listens (last.carried ++ (last.own ++ [.entry e])) =
      listens (last.carried ++ last.own) := by
    rw [← List.append_assoc]
    exact listens_snoc_dataUser (last.carried ++ last.own) e he
  have hao : activeOpen (last.carried ++ (last.own ++ [.entry e])) =
      activeOpen (last.carried ++ last.own) := by
    rw [← List.append_assoc]
    unfold activeOpen
    rw [entries_snoc_entry]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simp [lastCall, List.filterMap_append]
  simp only [hproj, hlis, hao]

/-- Appending `.conn nm ⟨none, none, .entry e⟩` (where `e` is an `IsDataUserEntry`,
`nm` already appears in `log`, and `cs nm = init ++ [last]`) preserves `HostReads`,
given the extended log read with the host observations of `last` before the call. -/
theorem hostReads_snoc_conn_dataUser {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsDataUserEntry e)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ e.time)
    (hnot_tl : ended last.proto = true → nextStart last.toConn ≠ .listen)
    (hlast_ok : (extendLast last (.entry e)).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry e⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies := by
  intro ev cs'
  let tag : Tagged Message := ⟨none, none, .entry e⟩
  obtain ⟨_, _, _, reopens, lastStart, _, _, _, _⟩ := hreads.1 nm hmem
  have sameProto : (extendLast last (.entry e)).proto = last.proto := by
    change proj (entries (last.carried ++ (last.own ++ [.entry e]))) = last.proto
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isDataUserEntry_event?_none he)]
    rfl
  have sameNext : nextStart (extendLast last (.entry e)).toConn = nextStart last.toConn := by
    change (extendLast last (.entry e)).toConn.proto = last.toConn.proto at sameProto
    simp only [nextStart, sameProto]
  have lastRead : (cs nm).getLast? = some last := by rw [hcs_nm, List.getLast?_concat]
  have hnext (endedAfter : ended (extendLast last (.entry e)).proto = true) :
      nextStart (extendLast last (.entry e)).toConn = .fresh := by
    rw [sameNext]
    rw [sameProto] at endedAfter
    exact (lastStart last lastRead endedAfter).resolve_right (hnot_tl endedAfter)
  have tagOk : TagOk last.pair tag := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simp [tag, TagOk, Fits, Ev.ends, Ev.addressed, Ev.openCall, OpensOk]
  have notOpen : tag.ev.isOpen = false := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have notOpenCall : tag.ev.openCall = none := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have noReceive : ∀ rx more, Entry.received rx more ∉ entries [tag.ev] := by
    intro rx more
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simp [tag, entries]
  have nextOk := incOk_snoc_no_receive hreads hmem hcs_nm tag noReceive complete hlast_ok
  refine hostReads_snoc hreads hmem hcs_nm tag htime rfl tagOk notOpen notOpenCall
    ?_ hnext ?_ complete ?_ (HandoffIssChange.of_eq ?_) nextOk ?_
  · intro _ _
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  · intro p member
    simpa only [tag, extendLast, TcpLayerTopRecoverable.total,
      stateOf_append_last_snoc_end init last e he] using member
  · intro t same
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases same
  · change (sndState last.agreed (extendLast last (.entry e)).proto).iss = (sndState last.agreed last.proto).iss
    rw [sameProto]
  · rw [hcs_nm] at reopens
    exact TcpLayerTopHandshakeArriveIcmpEnd.incReopens_append_quiet init last e
      (isDataUserEntry_event?_none he) reopens

#print axioms hostReads_snoc_conn_dataUser

end TcpLayerTopDataRfc
