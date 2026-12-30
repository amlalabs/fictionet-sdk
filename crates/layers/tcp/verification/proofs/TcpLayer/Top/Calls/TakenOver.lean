import TcpLayer.Lemmas.Late.SamePlace
import TcpLayer.Top.Calls.ListenerNumber
import TcpLayer.Top.Calls.RecordStarts
import TcpLayer.Top.Join.RecordSyn

/-! # The connection in TIME-WAIT that a listener's SYN ended

`TakenOver.on_record`: every reading of the host's whole record has the connection that `TakenOver` speaks of, where the event before
the SYN closed it. -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerLate TcpLayerTopInv
open TcpLayerReceiveGives (logTo startAt)
open TcpLayerTopHandshakeHostLog (totalOwn)

set_option autoImplicit false

namespace TcpTop

variable {config : TcpHostConfig} {key : Std.Array U8 32#usize} {deviceMtu : U32} {log : List (HostEv Msg)}
  {cs : Nat → List (Inc Msg)} {nm at_ : Nat} {syn : Rx} {pair : Lookup.Pair Address} {last : UInt32}

/-- An event of a record is one of a connection, and the record is in that connection there. -/
private theorem owned {zs : List (Inc Msg)} {n : Nat} {v : Ev Msg} (there : (zs.map fun z => z.own).flatten[n]? = some v) :
    ∃ (k j : Nat) (z : Inc Msg), zs[k]? = some z ∧ z.own[j]? = some v ∧ n = totalOwn (zs.take k) + j := by
  obtain ⟨before, z, after, j, rfl, is, own, -⟩ := TcpLayerTopJoin.split_at there
  exact ⟨before.length, j, z, by simp, own, by simpa [totalOwn] using is⟩

private theorem current_owned {zs : List (Inc Msg)} {k j : Nat} {z : Inc Msg} {v : Ev Msg} (at_ : zs[k]? = some z)
    (own : z.own[j]? = some v) : current zs (totalOwn (zs.take k) + j) = some (z, z.carried ++ z.own.take j) := by
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
  have there := PrivateHelpers.current_append_add (zs.take k) (zs.drop (k + 1)) z j (List.getElem?_eq_some_iff.mp own).1
  rwa [← is, List.getElem_cons_drop, List.take_append_drop, foldl_own_length_eq, Nat.zero_add, is] at there

/-- **The connection in TIME-WAIT that the SYN `syn` ended**, `z`, in every reading of the host's record. It was between the same ends,
the SYN may reopen it (`twSynMayReopen`), and `last` is the last number that it used. It is over on every part of the record that has the
SYN. -/
theorem TakenOver.on_record (taken : TakenOver config key none deviceMtu log nm at_ syn pair last)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig log cs none) :
    ∃ who k z old, nm ≠ tcpNameId who ∧ tcpNameId who ∈ names log ∧ (cs (tcpNameId who))[k]? = some z ∧ z.pair = pair ∧
      twSynMayReopen syn.d.timestampOffer z.agreed old syn.seg = true ∧ last = (sndState z.agreed old).nxt - 1 ∧
      ∀ upTo, upTo <+: log → at_ < upTo.length → old ++ [.closed syn.t .handOff] <+:
        proj (logTo (cs (tcpNameId who)) k z (subLog (tcpNameId who) upTo).length) := by
  obtain ⟨past, ds, _, _, over, begins, rfl, rfl, ⟨who, isName⟩, rfl, reads₀, clean, rfl⟩ := taken
  obtain ⟨more, rfl⟩ := begins
  have inside := (List.getElem?_eq_some_iff.mp over.atClose).1
  have atClose := (List.getElem?_append_left (l₂ := more) inside).trans over.atClose
  have named₀ := mem_names_of_conn_mem (List.mem_of_getElem? over.atClose)
  have named := mem_names_of_conn_mem (List.mem_of_getElem? atClose)
  have one := reads₀.1 _ named₀
  have two := reads.1 _ named
  rw [TcpLayerTopRecoverable.subLog_append] at two
  have event {l : List (HostEv Msg)} {zs : List (Inc Msg)} (there : l[over.index]? = some (.conn over.previousName over.close))
      (owns : (subLog over.previousName l).map Tagged.ev = (zs.map fun z => z.own).flatten) :
      (zs.map fun z => z.own).flatten[(subLog over.previousName (l.take over.index)).length]? = some over.close.ev := by
    rw [← owns, List.getElem?_map, in_record there]; rfl
  have closes : proj (entries [over.close.ev]) = [.closed over.syn.t .handOff] := by rw [over.closes, over.sameTime]; rfl
  obtain ⟨k, j, x, atX, own, count⟩ := owned (event over.atClose one.ownEvents)
  obtain ⟨z, j', atZ, own', place, before⟩ := same_place one two (clean _ named₀).1 (clean _ named₀).2 atX own closes
  obtain ⟨isX, isOld⟩ := Prod.mk.inj (Option.some.inj (over.previousCurrent.symm.trans (count ▸ current_owned atX own)))
  have small : over.index ≤ past.length := inside.le
  have count' : (subLog over.previousName ((past ++ more).take over.index)).length = totalOwn ((cs over.previousName).take k) + j' := by
    rw [List.take_append_of_le_length small, count]; exact place
  have after := (List.getElem?_append_left (l₂ := more) over.hasRecipient).trans over.atRecipient
  -- What the rules say of the hand-over, in this reading.
  obtain ⟨z', evs, now_, -, handed⟩ := reads.2.handOffsOk _ _ _ _ atClose over.closes
  obtain ⟨_, y, rx, m, other, atY, isY, between, -, eligible, -⟩ := handed (List.getElem?_eq_some_iff.mp after).1
  rw [count', current_owned atZ own'] at now_
  cases now_
  cases atY.symm.trans after
  cases isY.symm.trans over.receives
  refine ⟨who, k, z, _, fun is => over.different (isName.trans is.symm), isName ▸ named, isName ▸ atZ,
    Option.some.inj (between.symm.trans over.recipientPair), eligible, ?_, fun upTo begins within => ?_⟩
  · rw [isOld, isX, (sndState_core_eq x.agreed z.agreed before).2.2.1]
  have most := count_mono over.previousName (past ++ more) (show over.index + 1 ≤ upTo.length by omega)
  rw [count_succ atClose, count', ← List.prefix_iff_eq_take.mp begins] at most
  obtain ⟨insideZ, isZ⟩ := List.getElem?_eq_some_iff.mp own'
  have start : startAt (cs over.previousName) k = totalOwn ((cs over.previousName).take k) := congrArg List.length List.flatMap_def
  rw [← isName, logTo, ite_eq_left (by omega), start]
  obtain ⟨d, is⟩ := Nat.exists_eq_add_of_le (show j' + 1 ≤ (subLog over.previousName upTo).length - _ from Nat.le_sub_of_add_le' most)
  rw [is, List.take_add, List.take_add_one, own', Option.toList_some, ← List.append_assoc, ← List.append_assoc,
    entries_append _ (List.take d _), proj_append, entries_append _ [over.close.ev], proj_append, closes]
  exact List.prefix_append _ _

#print axioms TakenOver.on_record

end TcpTop
