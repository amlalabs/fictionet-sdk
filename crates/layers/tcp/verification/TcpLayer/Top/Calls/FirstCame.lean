import RfcFormTcpCalls.ArrivalEvents
import RfcFormTcpHeldActiveOpen
import RfcFormTcpHeldRebuilt
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Top.Calls.UnheardOver
import TcpLayer.Top.Join.RecordUnheard

/-! # The first segment that comes for an active OPEN comes in SYN-SENT

`first_came`: the log that the OPEN began holds the segment, behind what the record had before it, and once a SYN went the
connection is in SYN-SENT there. So the rules of RFC 9293 3.10.7.3 say what the segment does (`RecvOk`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- With its SYN sent and no segment of the peer in the log, a connection is in SYN-SENT. -/
theorem synSent_of_unheard {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (unheard : ∀ r, .received r ∉ p) {tx : Tx}
    (sent : .sent tx ∈ p) (syn : tx.seg.header.flags.syn = true) :
    phase a p = .synSent ∧ (sndState a p).iss = some tx.seg.header.seq := by
  have inside : tx ∈ txs p := List.mem_filterMap.mpr ⟨_, sent, rfl⟩
  have none_ : peerSyn p = none := by
    have : rxs p = [] := List.filterMap_eq_nil_iff.mpr fun e member => by
      cases e <;> first | rfl | exact (unheard _ member).elim
    unfold peerSyn; rw [this]; rfl
  have some_ : ourSyns p ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tx, inside, rfl⟩, syn⟩)
  exact ⟨by simp [phase, established, none_, some_], SendStream.syn_seq_iss p events tx inside syn⟩

/-- **The first segment on the record of an active OPEN** is one that its first log received, with nothing before it. -/
theorem first_ran (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    (notRebuilt : ∀ x ∈ subLog nm log, ∀ e, x.ev ≠ .rebuilt e) {n : Nat} {x : Tagged Message} {r : Rx} {m : RecvMore}
    (place : (subLog nm log)[n]? = some x) (came : x.ev = .entry (.received r m))
    (unheard : ∀ x ∈ (subLog nm log).take n, ∀ r m, x.ev ≠ .entry (.received r m)) :
    ∃ c net q, (cs nm)[0]? = some c ∧ c.carried = [] ∧ network c.pair = some net ∧
      TagOk c.pair x ∧ c.proto = protoOf ((subLog nm log).take n) ++ .received r :: q ∧
      (∀ pe ∈ withPrefix (protoOf ((subLog nm log).take n)), EventOk net (cfgOf secret) c.agreed pe) ∧
      RecvOk net (cfgOf secret) c.agreed (protoOf ((subLog nm log).take n)) r ∧
      ∀ r', .received r' ∉ protoOf ((subLog nm log).take n) := by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  obtain ⟨c, first, carried, inside, _, whole⟩ := first_received reads openFirst clean opened place came unheard
  have next : c.own[n]? = some (.entry (.received r m)) := by
    rw [← List.getElem?_append_left inside, whole, List.getElem?_map, place, ← came]; rfl
  have member := List.mem_of_getElem? first
  have mine : c.log = c.own := by rw [Conn.log, carried, List.nil_append]
  have before : c.own.take n = ((subLog nm log).take n).map Tagged.ev := by
    rw [List.map_take, ← whole, List.take_append_of_le_length inside.le]
  have proto : c.proto = protoOf ((subLog nm log).take n) ++ .received r :: proj (entries (c.own.drop (n + 1))) := by
    rw [Conn.proto, mine, protoOf, ← before]
    conv_lhs => rw [← List.take_append_drop n c.own, List.drop_eq_getElem?_toList_append, next]
    rw [TcpLayerTopJoin.entries_append, proj, List.filterMap_append]; rfl
  obtain ⟨net, over, -, trace⟩ := record.2.2.2.2.2.2.2.2 c member
  have events := trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  rw [show proj (entries c.log) = _ from proto] at events
  have none_ : ∀ r', .received r' ∉ protoOf ((subLog nm log).take n) := fun r' came => by
    obtain ⟨en, inEntries, is⟩ := List.mem_filterMap.mp came
    cases en with
    | received _ m' =>
      have logged := entry_mem (by simp) (fun rebuilt => by
        obtain ⟨w, inRecord, is⟩ := List.mem_map.mp rebuilt
        exact notRebuilt w (List.mem_of_mem_take inRecord) _ is) inEntries
      obtain ⟨w, inRecord, is⟩ := List.mem_map.mp logged
      exact unheard w inRecord _ m' is
    | wire w =>
      cases is
      refine trace.1 (.wire (.received r')) ?_
      rw [mine, ← List.take_append_drop n c.own, TcpLayerTopJoin.entries_append, before]
      exact List.mem_append_left _ inEntries
    | user _ call => cases call <;> cases is
    | _ => cases is
  have early := fun pe there => events pe (SendStream.withPrefix_append_mem there)
  obtain ⟨d, at_, tag⟩ := record.tagAt place
  obtain rfl : d = c := by
    cases logs : cs nm with
    | nil => rw [logs] at first; cases first
    | cons => rw [logs] at first at_; cases first; exact (Option.some.inj ((ite_eq_left inside).symm.trans at_)).symm
  exact ⟨_, net, _, first, carried, over, tag, proto, early, (events _ (mem_withPrefix_split _ _ _)).recv_ok, none_⟩

/-- Once the SYN went, the connection waited for its answer in SYN-SENT. -/
theorem first_came (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    (notRebuilt : ∀ x ∈ subLog nm log, ∀ e, x.ev ≠ .rebuilt e) {n : Nat} {x : Tagged Message} {r : Rx} {m : RecvMore}
    (place : (subLog nm log)[n]? = some x) (came : x.ev = .entry (.received r m))
    (unheard : ∀ x ∈ (subLog nm log).take n, ∀ r m, x.ev ≠ .entry (.received r m))
    {y : Tagged Message} {tx : Tx} {more : SendMore} (went : y ∈ (subLog nm log).take n)
    (sent : y.ev = .entry (.sent tx more)) (syn : tx.seg.header.flags.syn = true) :
    ∃ c net q, (cs nm)[0]? = some c ∧ c.carried = [] ∧ network c.pair = some net ∧
      TagOk c.pair x ∧ c.proto = protoOf ((subLog nm log).take n) ++ .received r :: q ∧
      (∀ pe ∈ withPrefix (protoOf ((subLog nm log).take n)), EventOk net (cfgOf secret) c.agreed pe) ∧
      RecvOk net (cfgOf secret) c.agreed (protoOf ((subLog nm log).take n)) r ∧
      phase c.agreed (protoOf ((subLog nm log).take n)) = .synSent ∧
      (sndState c.agreed (protoOf ((subLog nm log).take n))).iss = some tx.seg.header.seq := by
  obtain ⟨c, net, q, first, carried, over, tag, proto, events, recv, none_⟩ :=
    first_ran reads openFirst clean opened notRebuilt place came unheard
  exact ⟨c, net, q, first, carried, over, tag, proto, events, recv, synSent_of_unheard events none_
    (List.mem_filterMap.mpr ⟨.sent tx more, mem_entries (.inl rfl) (List.mem_map.mpr ⟨y, went, sent⟩), rfl⟩) syn⟩

/-- When it is a SYN that was processed, it came for the active OPEN. -/
theorem first_active (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    (notRebuilt : ∀ x ∈ subLog nm log, ∀ e, x.ev ≠ .rebuilt e) {n : Nat} {x : Tagged Message} {r : Rx} {m : RecvMore}
    (place : (subLog nm log)[n]? = some x) (came : x.ev = .entry (.received r m))
    (unheard : ∀ x ∈ (subLog nm log).take n, ∀ r m, x.ev ≠ .entry (.received r m)) (syn : r.seg.isSyn = true)
    (processed : r.d.action = .process) : r.d.activeOpen = true := by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  obtain ⟨c, _, q, first, -, -, -, proto, -, -, none_⟩ := first_ran reads openFirst clean opened notRebuilt place came unheard
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  have passiveFirst := passiveFirst_of_hostRules reads.2 nm
  obtain rfl := open_index_zero record openFirst passiveFirst at_ rfl
  refine start_rx_active_of_active record openFirst passiveFirst at_ rfl first
    (by rw [(first_of_recReads record first).1]; rfl) _ r q proto ?_ syn processed
  rw [peerSyn, rxs, List.filterMap_eq_nil_iff.mpr fun e member => by
    cases e <;> first | rfl | exact (none_ _ member).elim]
  rfl

end TcpTop
